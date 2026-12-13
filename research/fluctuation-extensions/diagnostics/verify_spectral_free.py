#!/usr/bin/env python3
"""Offline diagnostics for SPECTRAL_FREE_EXTENSION.md; not a proof.

Uses only Python's standard library. Writes machine-readable results to stdout.
"""
from __future__ import annotations

import decimal
import json
import math
import random


def h(u: float) -> float:
    return math.expm1(-u) + u


def kappa(r: float) -> float:
    return r * r / h(r) if r else 2.0


def normalize(xs: list[float]) -> list[float]:
    total = math.fsum(xs)
    return [x / total for x in xs]


def scalar_checks() -> dict:
    rng = random.Random(20261213)
    counts = {"laws": 0, "moment_bounds": 0, "cutoff_bounds": 0,
              "pointwise_bounds": 0, "exponential_bounds": 0}
    worst_moment_ratio = 0.0
    worst_cutoff_ratio = 0.0
    for n in (2, 4, 8, 16, 64):
        for _ in range(500):
            p = normalize([math.exp(rng.uniform(-60, 0)) for _ in range(n)])
            q = normalize([math.exp(rng.uniform(-60, 0)) for _ in range(n)])
            z = rng.choice((1.0, rng.uniform(.05, 1)))
            u = [math.log(a / (z * b)) for a, b in zip(p, q)]
            info = math.fsum(a * x for a, x in zip(p, u))
            d = math.fsum(a * h(x) for a, x in zip(p, u))
            q2 = math.fsum(a * x * x for a, x in zip(p, u))
            assert abs(d - (info + z - 1)) <= 2e-11 * max(1, abs(info))
            counts["laws"] += 1
            for power in (2.1, 3.0, 4.0, 10.0):
                mp = math.fsum(a * max(x, 0) ** power for a, x in zip(p, u))
                bound = 2*d + mp**(1/(power-1)) * d**((power-2)/(power-1))
                assert q2 <= bound * (1 + 2e-12) + 2e-12
                worst_moment_ratio = max(worst_moment_ratio, q2 / bound)
                counts["moment_bounds"] += 1
            for r in (.01, .1, 1., 5., 20., 100.):
                tail = math.fsum(a * x*x for a, x in zip(p, u) if x > r)
                bound = kappa(r) * d + tail
                assert q2 <= bound * (1 + 2e-12) + 2e-12
                worst_cutoff_ratio = max(worst_cutoff_ratio, q2 / bound)
                counts["cutoff_bounds"] += 1
            for a in (.1, .5, 1., 2.):
                m = math.fsum(w * math.exp(a * max(x, 0)) for w, x in zip(p, u))
                s = a / 2
                bound = 2*d + d/s * math.log1p(m/(math.e*(a-s)*d))
                assert q2 <= bound * (1 + 2e-12) + 2e-12
                counts["exponential_bounds"] += 1
    for i in range(-5000, 5001):
        u = i/10
        assert u*u <= (2+max(u, 0))*h(u) * (1 + 1e-12) + 1e-12
        counts["pointwise_bounds"] += 1
    return {**counts, "max_Q_over_moment_bound": worst_moment_ratio,
            "max_Q_over_cutoff_bound": worst_cutoff_ratio}


def copied_table(decimal_digits: int, exponent: str) -> dict:
    D = decimal.Decimal
    with decimal.localcontext() as ctx:
        ctx.prec = 100
        n = D(10) ** decimal_digits
        L = (n+1).ln()
        r = D(exponent)
        eps = (-r*L.ln()).exp()
        weights = [(1-eps)**2*(1+eps), (1-eps)*eps+eps**3/n,
                   2*eps**2-eps**3*(1+1/n)]
        values = [(1+eps).ln(), ((1-eps)*n/eps+eps).ln(), eps.ln()]
        info = sum(w*u for w, u in zip(weights, values))
        q2 = sum(w*u*u for w, u in zip(weights, values))
        moment = sum(w*(r*u.ln()).exp() for w, u in zip(weights, values) if u > 0)
        leading = ((moment.ln()/(r-1)).exp() * ((r-2)/(r-1)*info.ln()).exp()
                   if r > 2 else None)
        # Retain exact finite multiplicities; evaluate normalization in Decimal.
        assert abs(sum(weights)-1) < D('1e-95')
        assert info > 0 and q2 > 0
        return {"N": f"10^{decimal_digits}", "power": float(r),
                "I": float(info), "Q": float(q2), "V": float(q2-info*info),
                "positive_moment": float(moment), "Q_over_I": float(q2/info),
                "Q_over_sharp_leading_term": float(q2/leading) if leading else None,
                "energy_upper_bound_for_Ej_log_power": 2.0}


def binary_table(eps: float) -> dict:
    probs = [1-eps-2*eps*eps, eps*eps, eps*eps, eps]
    q0, q1 = 1-eps-eps*eps, eps+eps*eps
    refs = [q0*q0, q0*q1, q0*q1, q1*q1]
    u = [math.log(p/q) for p, q in zip(probs, refs)]
    info = math.fsum(p*x for p, x in zip(probs, u))
    q2 = math.fsum(p*x*x for p, x in zip(probs, u))
    return {"epsilon": eps, "energy": 2*q1, "I": info, "Q": q2,
            "Q_over_I": q2/info,
            "Q_over_I_log_inverse_epsilon": q2/info/math.log(1/eps)}


if __name__ == "__main__":
    result = {
        "status": "pass",
        "scalar": scalar_checks(),
        "sharp_power_family": [copied_table(k, p) for p in ("3", "4")
                               for k in (3, 10, 100, 1000)],
        "energy_counterexamples": [copied_table(k, r) for r in ("1.5", "2")
                                   for k in (3, 10, 100, 1000)],
        "binary_linear_obstruction": [binary_table(10.0**(-k))
                                      for k in (2, 4, 8, 12)],
        "scope": "Independent numerical diagnostics of complete written scalar proofs and explicit faithful examples; not a proof or a priority claim.",
    }
    print(json.dumps(result, indent=2, allow_nan=False))
