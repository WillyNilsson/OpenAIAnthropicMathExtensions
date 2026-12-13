#!/usr/bin/env python3
"""Offline exact graph/polynomial checks and floating-point bound diagnostics.

This verifies certificates and formulas. It does not formalize the physical
LOCC reduction or the cited asymptotic SLOCC theorem.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import asinh, comb, exp, log, log1p, sqrt
from pathlib import Path
import json

VERTICES = tuple("ABCrspq")
EDGES = [
    ("A", "r", 2), ("A", "s", 2), ("B", "s", 2),
    ("B", "q", 2), ("C", "p", 2), ("C", "r", 2),
    ("p", "q", 2), ("p", "s", 1), ("q", "r", 1),
    ("r", "s", 1),
]
PATHS = {
    "B": ["AsB", "AsB", "ArqB", "ArCpqB"],
    "C": ["ArC", "ArC", "AspC", "AsBqpC"],
    "r": ["Ar", "Ar", "Asr", "AsBqr"],
    "s": ["As", "As", "Ars", "ArCps"],
    "p": ["ArCp", "ArCp", "Asp", "AsBqp"],
    "q": ["AsBq", "AsBq", "Arq", "ArCpq"],
}


def edge(u, v):
    return tuple(sorted((u, v)))


def graph_checks():
    capacities = {edge(u, v): c for u, v, c in EDGES}
    for destination, paths in PATHS.items():
        used = Counter()
        assert len(paths) == 4
        for path in paths:
            assert path[0] == "A" and path[-1] == destination
            assert len(set(path)) == len(path)
            used.update(edge(u, v) for u, v in zip(path, path[1:]))
        for e, multiplicity in used.items():
            assert multiplicity <= capacities[e], (destination, e)
    cuts = []
    for bits in product((False, True), repeat=6):
        subset = {"A"} | {v for v, bit in zip(VERTICES[1:], bits) if bit}
        if len(subset) == 7:
            continue
        weight = sum(c for u, v, c in EDGES if (u in subset) != (v in subset))
        cuts.append((weight, sorted(subset)))
    assert len(cuts) == 63 and min(c[0] for c in cuts) == 4

    # All partitions into two or three recipient-containing groups. Label A as
    # zero. For two groups either B or C can join A; both cannot join A.
    recipient_cuts = {}
    for r in (2, 3):
        candidates = []
        for terminal_labels in product(range(r), repeat=2):
            labels_abc = (0,) + terminal_labels
            if set(labels_abc) != set(range(r)):
                continue
            for helper_labels in product(range(r), repeat=4):
                labels = dict(zip(VERTICES, labels_abc + helper_labels))
                candidates.append(sum(c for u, v, c in EDGES if labels[u] != labels[v]))
        recipient_cuts[r] = min(candidates)
    assert recipient_cuts == {2: 4, 3: 8}
    return {
        "number_of_bell_pairs": sum(c for _, _, c in EDGES),
        "cuts_up_to_complement_checked": len(cuts),
        "global_mincut": 4,
        "minimum_cuts_containing_A": [s for c, s in cuts if c == 4],
        "edge_disjoint_path_certificates": PATHS,
        "recipient_partition_minimum_crossing_weights": recipient_cuts,
    }


def odd_sinh_integer(t):
    """sinh((2t+1) asinh(1)), an integer by its second-order recurrence."""
    if t == 0:
        return 1
    a, b = 1, 7
    for _ in range(1, t):
        a, b = b, 6 * b - a
    return b


def exact_coefficients(t):
    q = 2 * t + 1
    coefficients = [Fraction(0) for _ in range(t + 1)]
    for j in range(t + 1):
        for k in range(t - j + 1):
            coefficients[j + k] += Fraction(
                (-1) ** (j + k) * comb(q, 2 * j + 1) * comb(t - j, k), q
            )
    return coefficients


def polynomial_checks():
    for t in range(41):
        c = exact_coefficients(t)
        q = 2 * t + 1
        assert c[0] == 1
        assert all((-1) ** j * value > 0 for j, value in enumerate(c))
        assert sum(abs(value) for value in c) == Fraction(odd_sinh_integer(t), q)
        assert sum(abs(value) for value in c[1:]) == Fraction(odd_sinh_integer(t), q) - 1
    return {"degrees_checked_exactly": [0, 40], "coefficient_identity": "passed"}


def refined_bound(delta, t, xi=1.0):
    q = 2 * t + 1
    u = q * asinh(1)
    log_sinh = u - log(2) + log1p(-exp(-2 * u))
    log_g = log_sinh - log(q)
    log_c = log_g + log1p(-exp(-log_g))
    log_second = -delta * log(2) / 2 + log_c
    if log_second > 700:
        return float("inf")
    a = 1 / q + exp(log_second)
    return 16 / 3 ** 0.75 * xi * sqrt(a)


def threshold_checks():
    # For delta<=137, a_t(delta)>=a_t(137). For t<=24, a>=1/49.
    # For t>=27, the second term alone is >= its t=27 value, because
    # sinh(q asinh 1)/q increases with q. Only t=25 and t=26 remain.
    sqrt2_lower = Fraction(1414213562373095, 10**15)
    sqrt3_upper = Fraction(1732050807568878, 10**15)
    assert sqrt2_lower**2 < 2 and sqrt3_upper**2 > 3
    threshold_upper = 3 * sqrt3_upper / 256
    assert Fraction(1, 49) > threshold_upper
    for t in (25, 26):
        c = Fraction(odd_sinh_integer(t), 2*t+1) - 1
        lower = Fraction(1, 2*t+1) + c * sqrt2_lower / 2**69
        assert lower > threshold_upper
    c27 = Fraction(odd_sinh_integer(27), 55) - 1
    assert c27 * sqrt2_lower / 2**69 > threshold_upper
    # Delta=138, t=25 gives exact rational a. The bound is below one iff
    # (256 a)^2 < 27.
    a138 = Fraction(1, 51) + (Fraction(odd_sinh_integer(25), 51) - 1) / 2**69
    assert (256 * a138)**2 < 27
    return {"first_nontrivial_integer_delta": 138, "degree": 25,
            "verification": "exact rational bounds, covering every polynomial degree"}


def main():
    rows = []
    for b in (100, 138, 582, 600, 1000, 10000):
        best, degree = min((refined_bound(b, t), t) for t in range(1, b // 4 + 5))
        rows.append({"copies": b, "previous_bound": (sqrt(3)+2)**2/sqrt(2*(b//6)+1),
                     "refined_bound": best, "degree": degree})
    out = {
        "scope": "Exact graph and scalar certificates; physical lemmas and SLOCC theorem are written external inputs.",
        "graph": graph_checks(),
        "polynomial": polynomial_checks(),
        "threshold": threshold_checks(),
        "fidelity_table_unclipped": rows,
        "asymptotic_refined_coefficient": 16/3**0.75*sqrt(2*asinh(1)/log(2)),
        "all_seven_recipient_exact_success_bound": "p <= min(1, 2^(17n - 6ell))",
        "reliable_three_recipient_capacity_interval": [23/6, 4],
        "nonzero_success_asymptotic_rate": 4,
    }
    destination = Path(__file__).resolve().parents[1] / "results" / "seven_site.json"
    destination.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
