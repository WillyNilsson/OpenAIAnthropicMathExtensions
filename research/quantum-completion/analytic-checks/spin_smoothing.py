#!/usr/bin/env python3
"""Exact Schur-sector stress tests for the PPT inverse and smoothing arguments.

No numerical optimizer, sampling or exponential-size matrix is used.  A
unitarily invariant, permutation-invariant N-qubit operator has scalar
polynomial sum_l eigenvalue_l * f_l * s_(N-l,l)(x,y), where
f_l = binom(N,l)-binom(N,l-1).  If c_l is its coefficient of x^(N-l)y^l,
then eigenvalue_l=(c_l-c_(l-1))/f_l.  This tests ALL its physical sectors.

The smoothing input is the positive operator with polynomial (4 det X)^k,
N=2k. Its scalar maximum on density matrices is one but its norm is
4^k/Catalan(k). We average the actual replacement channels
Lambda_omega(X)=(1-delta)X+delta Tr(X)omega against the rotationally
invariant Bloch-ball density proportional to (1-|v|^2/R^2)^L_+.
L=12 gives more than the eight continuous derivatives needed for the
fixed-order d=2 estimate; the paper states the convenient stronger C-infinity
assumption. The compact polynomial density is an explicit finite-regularity
test of the same proof, not an assertion that it is C-infinity.

The second family p_epsilon(X)=(1-epsilon)Tr(X^2)+epsilon(Tr X)^2
has a positive scalar diagonal but an indefinite physical coefficient when
epsilon<1/2. Strictness is necessary: epsilon=0 has a negative sector at
every positive power. For positive epsilon we certify consecutive positive
powers by exact integers, and hence eventual physical positivity by products.

Run with Python standard library only. Results are finite diagnostics and
special-family certificates, not a proof of the manuscript's general lemmas.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as Q
from math import comb
import json
from pathlib import Path
import time


def choose(n: int, k: int) -> int:
    return comb(n, k) if 0 <= k <= n else 0


def schur_eigenvalues(coefficients: list[Q], n: int) -> list[Q]:
    """From coefficients of x^(N-l)y^l, including all l <= floor(N/2)."""
    previous = Q(0)
    values = []
    for l, coefficient in enumerate(coefficients[:n//2+1]):
        multiplicity = choose(n, l)-choose(n, l-1)
        values.append((coefficient-previous)/multiplicity)
        previous = coefficient
    return values


def radial_to_homogeneous(radial: list[Q], n: int) -> list[Q]:
    """(x+y)^N F((x-y)/(x+y)); exact Krawtchouk recurrence."""
    coefficients = [Q(0) for _ in range(n//2+1)]
    for t, value in enumerate(radial):
        if not value:
            continue
        previous, current = 0, 1
        for l in range(n//2+1):
            coefficients[l] += value*current
            numerator = (n-4*t)*current-(n-l+1)*previous
            if l < n//2:
                assert numerator % (l+1) == 0
                previous, current = current, numerator//(l+1)
    return coefficients


def smoothed_radial(k: int, delta: Q, radius: Q, order: int) -> list[Q]:
    """Coefficients in r^(2t) of E[1-|a r e_z+delta v|^2]^k.

    Radial moments: E[(delta |v|)^(2h)] =
    (delta R)^(2h) (3/2)_h/(L+5/2)_h. Angular integration first reduces
    the exact calculation to a quadratic, rather than cubic, sum in k.
    """
    moments = [Q(1)]
    for h in range(k):
        moments.append(moments[-1]*(delta*radius)**2*Q(2*h+3, 2*h+2*order+5))
    a = 1-delta
    return [a**(2*t)*sum(
        ((-1)**(t+h)*choose(k+1, t+h+1)*choose(2*t+2*h+2, 2*t+1)*moments[h]
         for h in range(k-t+1)), Q(0))/Q(2*(k+1)) for t in range(k+1)]


def smoothing_case(k: int, delta: Q, radius: Q = Q(3, 4), order: int = 12) -> dict:
    radial = smoothed_radial(k, delta, radius, order)
    values = schur_eigenvalues(radial_to_homogeneous(radial, 2*k), 2*k)
    assert min(values) >= 0, "An actual average of CP pullbacks cannot have a negative sector"
    value_at_center = radial[0]
    assert value_at_center > 0
    norm = max(values)
    original_norm = Q(4**k, choose(2*k, k)-choose(2*k, k-1))
    if delta == 0:
        assert values[-1] == original_norm and all(v == 0 for v in values[:-1])
    if k == 1:
        moment = radius**2*Q(3, 2*order+5)
        assert values == [1-delta**2*moment-(1-delta)**2,
                          1-delta**2*moment+3*(1-delta)**2]
    # At rho=I/2, each Schur block has dimension f_l (N-2l+1).
    traced = sum((values[l]*(choose(2*k, l)-choose(2*k, l-1))*(2*k-2*l+1)
                  for l in range(k+1)), Q(0))/4**k
    assert traced == value_at_center
    return {
        "N": 2*k, "delta": str(delta), "bump_radius": str(radius), "bump_order": order,
        "original_norm_over_scalar_max": float(original_norm),
        "smoothed_center_value": float(value_at_center),
        "smoothed_operator_norm": float(norm),
        "smoothed_norm_over_center_value": float(norm/value_at_center),
        "success_after_operator_normalization": float(value_at_center/norm),
        "maximizing_sector_l": values.index(norm),
        "all_sectors_nonnegative_exactly": True,
        "trace_identity_exact": True,
    }


def positivity_family(epsilon: Q, max_power: int = 1024) -> dict:
    numerator, denominator = epsilon.numerator, epsilon.denominator
    # Clearing denominators leaves the symmetric polynomial b+2a z+b z^2.
    base = [denominator, 2*numerator, denominator]
    coefficients = [1]
    positive = []
    first_consecutive = None
    for power in range(1, max_power+1):
        current = [0]*(len(coefficients)+2)
        for j, value in enumerate(coefficients):
            for h, factor in enumerate(base):
                current[j+h] += value*factor
        coefficients = current
        # Multiplicities are positive; sector signs are these exact differences.
        good = all(coefficients[l] >= (coefficients[l-1] if l else 0)
                   for l in range(power+1))
        positive.append(good)
        if good and power > 1 and positive[-2] and first_consecutive is None:
            first_consecutive = power-1
        if epsilon == 0:
            assert coefficients[1] == 0 and coefficients[0] > 0 and not good
    last_bad = max((i+1 for i, good in enumerate(positive) if not good), default=0)
    closing_start = last_bad+1
    closing_interval = None
    if 2*closing_start-1 <= max_power:
        assert all(positive[closing_start-1:2*closing_start-1])
        closing_interval = [closing_start, 2*closing_start-1]
    result = {
        "epsilon": str(epsilon), "checked_powers": max_power,
        "first_psd_power_in_scan": next((i+1 for i, good in enumerate(positive) if good), None),
        "last_non_psd_power_in_scan": last_bad or None,
        "first_consecutive_psd_powers": ([first_consecutive, first_consecutive+1]
                                               if first_consecutive else None),
        "finite_closing_interval": closing_interval,
        # If all powers s,...,2s-1 are PSD, induction using products with p^s
        # proves that EVERY power >=s is PSD. This is a finite closure certificate.
        "all_powers_psd_from": (closing_start if closing_interval else
                                first_consecutive*(first_consecutive-1)
                                if first_consecutive else None),
    }
    if epsilon > 0:
        # The l=1 coefficient difference is 2*epsilon*k-1, so k >= 1/(2 epsilon).
        x = 1/(2*epsilon)
        result["necessary_power_from_first_nontrivial_sector"] = (x.numerator+x.denominator-1)//x.denominator
        assert first_consecutive is not None, "No consecutive positive powers found in this finite scan"
    else:
        result["exact_obstruction"] = "The l=1 sector has eigenvalue -1/(2k-1) at every k >= 1."
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_suffix(".json"))
    args = parser.parse_args()
    start = time.monotonic()
    rows = [smoothing_case(k, delta) for delta in [Q(0), Q(1, 4), Q(1, 2), Q(3, 4)]
            for k in [1, 2, 4, 8, 16, 32, 64, 128]]
    families = [positivity_family(q) for q in [Q(0), Q(1, 100), Q(1, 20), Q(1, 4), Q(1, 2)]]
    result = {
        "scope": "Exact rational spectra in explicit qubit families; not a universal proof of inverse approximation or probability boosting.",
        "smoothing_cases": rows,
        "positive_power_cases": families,
        "seconds": round(time.monotonic()-start, 3),
    }
    args.output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"output": str(args.output), "smoothing_cases": len(rows),
                      "power_families": len(families), "seconds": result["seconds"]}))


if __name__ == "__main__":
    main()
