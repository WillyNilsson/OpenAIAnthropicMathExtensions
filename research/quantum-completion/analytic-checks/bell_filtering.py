#!/usr/bin/env python3
"""Finite stress tests of the strengthened mean-to-product filtering schedules.

Each starting block consists of m identical signs, all plus with probability p
and all minus otherwise. Its mean is correct and its within-block correlations
are maximal. The diagnostic computes count distributions after filtering,
the independent clipped binomial reserve, and final permutation averaging.
It also omits each ingredient separately as negative controls.

Dependencies: Python 3 and NumPy. Computation is in double precision; it is not
a rational probability certificate or a proof of the all-length theorem.
The Fourier-budget expression is the analytic bound, not a numerically
evaluated Walsh norm. Full sign-law TV equals count-law TV after symmetrization.
"""

from __future__ import annotations

import argparse
from functools import lru_cache
import json
from math import ceil, floor, lgamma, log, pi, sqrt
from pathlib import Path
import time

import numpy as np


@lru_cache(maxsize=None)
def binomial(n: int, p: float) -> np.ndarray:
    j = np.arange(n+1, dtype=float)
    value = np.fromiter((lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1)
                         for k in range(n+1)), dtype=float, count=n+1)
    value += j*log(p)+(n-j)*log(1-p)
    value -= value.max()
    result = np.exp(value)
    return result/result.sum()


def convolution(a: np.ndarray, b: np.ndarray) -> tuple[np.ndarray, float]:
    size = len(a)+len(b)-1
    fft_size = 1 << (size-1).bit_length()
    raw = np.fft.irfft(np.fft.rfft(a, fft_size)*np.fft.rfft(b, fft_size), fft_size)[:size]
    cleaned = np.maximum(raw, 0)
    cleaned /= cleaned.sum()
    correction = float(np.abs(cleaned-raw).sum())
    assert correction < 1e-10
    return cleaned, correction


def case(N: int, m: int, p: float, schedule: str) -> dict:
    if schedule == "logarithmic":
        reserve_min = q = ceil(sqrt(N)*log(N)**2)
        r = ceil(log(N))
        center_window = sqrt(N)*log(N)
        retained_window = sqrt(N)/log(N)
    elif schedule == "polynomial":
        eta = 1/8
        reserve_min = q = ceil(N**(1/2+eta))
        r = ceil(1/eta+1/2)
        center_window = N**(1/2+eta/2)
        retained_window = N**(1/2-eta/2)
    else:
        raise ValueError(schedule)
    k = (N-reserve_min)//m
    assert k > 0
    n = k*m
    reserve = N-n
    j0 = m*min(k, floor((k+1)*p))
    base = np.zeros(n+1)
    base[::m] = binomial(k, p)
    assert abs(j0-n*p) <= center_window
    offset = np.arange(n+1)-j0
    # |q^{-1} sum_{h=0}^{q-1} exp(i pi h d/N)|, continuously at d=0.
    amplitude = np.abs(np.sinc(q*offset/(2*N))/np.sinc(offset/(2*N)))
    assert amplitude.max() <= 1+1e-14
    filtered = base*np.minimum(amplitude, 1)**(2*r)
    normalizer = float(filtered.sum())
    assert normalizer >= 1/(2*N+2)-1e-14
    filtered /= normalizer
    target = binomial(N, p)
    target_counts = np.arange(N+1)
    reserve_counts = np.clip(target_counts-j0, 0, reserve)
    reserve_law = np.bincount(reserve_counts, weights=target, minlength=reserve+1)
    clip = float(target[(target_counts < j0)|(target_counts > j0+reserve)].sum())
    result, correction = convolution(filtered, reserve_law)
    tv = float(np.abs(result-target).sum()/2)
    tail = float(filtered[np.abs(offset) > retained_window].sum())
    coupling_bound = clip+tail+retained_window*float(target.max())
    assert tv <= coupling_bound+correction+1e-10
    no_filter, no_filter_correction = convolution(base, reserve_law)
    fixed_reserve = min(reserve, max(0, round(reserve*p)))
    no_reserve = np.pad(filtered, (fixed_reserve, reserve-fixed_reserve))
    lattice_target_mass = float(target[(target_counts-fixed_reserve) % m == 0].sum())
    without_reserve_tv = float(np.abs(no_reserve-target).sum()/2)
    assert without_reserve_tv >= 1-lattice_target_mass-1e-10
    ln_block_budget = (m-1)*log(2)+log(1+abs(2*p-1))
    added_log_budget_bound = reserve*log(2)+pi*r*(q-1)*n/(2*N)-log(normalizer)
    return {
        "N": N, "block_length": m, "plus_probability": p, "schedule": schedule,
        "independent_blocks": k, "reserve_length": reserve,
        "filter_q": q, "filter_r": r, "center": j0,
        "center_error": abs(j0-n*p), "filter_normalizer": normalizer,
        "retained_window": retained_window, "actual_filtered_tail": tail,
        "clipping_probability": clip, "total_variation": tv,
        "coupling_upper_bound": coupling_bound,
        "without_filter_total_variation": float(np.abs(no_filter-target).sum()/2),
        "without_random_reserve_total_variation": without_reserve_tv,
        "without_random_reserve_lattice_lower_bound": 1-lattice_target_mass,
        "base_log_fourier_budget_per_site": ln_block_budget/m,
        "analytic_added_log_budget_upper_bound": added_log_budget_bound,
        "fft_cleanup_l1": max(correction, no_filter_correction),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_suffix(".json"))
    args = parser.parse_args()
    start = time.monotonic()
    rows = [case(N, m, p, schedule)
            for schedule, lengths in [("polynomial", [4096, 16384, 65536]),
                                      ("logarithmic", [65536, 262144])]
            for N in lengths for m in [1, 7, 32] for p in [0.2, 0.5, 0.8]]
    result = {
        "scope": "Floating-point count-law stress tests, with maximal block correlations and two negative controls; not a universal proof or exact certificate.",
        "cases": rows,
        "max_fft_cleanup_l1": max(row["fft_cleanup_l1"] for row in rows),
        "seconds": round(time.monotonic()-start, 3),
    }
    args.output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"output": str(args.output), "cases": len(rows),
                      "max_fft_cleanup_l1": result["max_fft_cleanup_l1"],
                      "seconds": result["seconds"]}))


if __name__ == "__main__":
    main()
