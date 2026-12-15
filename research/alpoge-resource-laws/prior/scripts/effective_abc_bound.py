#!/usr/bin/env python3
"""Extract exact symbolic Fermat-Catalan bounds without evaluating towers.

Classical abc => Fermat-Catalan implication: Darmon and Granville (1995).
Input abc constants: Alpoge-Anonymous-Claude, AbcInequalityRationals.Statement.
The complementary continuous result uses the separate auxiliary theorem
w439130.w319647 in project-11/P/M51623.lean.

This is original downstream code. It does not redistribute upstream source.
"""

from __future__ import annotations
import argparse
from fractions import Fraction
import json


def floor_log2_fraction(a: Fraction) -> int:
    """The exact floor of log_2(a), using integer bit lengths only."""
    if a <= 0:
        raise ValueError("A positive rational is required")
    k = a.numerator.bit_length() - a.denominator.bit_length()
    if k >= 0:
        return k - (a.numerator < (a.denominator << k))
    return k - ((a.numerator << (-k)) < a.denominator)


def normalized_binary_fraction(a: Fraction, k: int) -> Fraction:
    return a / (1 << k) if k >= 0 else a * (1 << (-k))


def bound_order_key(n: int, exponent: Fraction) -> tuple[int, Fraction]:
    """Exactly order [2^(2^(2^(12n+90)))]^exponent.

    Its double base-two logarithm is 2^(12n+90) + log_2(exponent).
    Split the second summand into integer and fractional parts. The integer
    part is small to represent, and the fractional part is ordered by a
    rational in [1,2). No huge tower is ever constructed.
    """
    k = floor_log2_fraction(exponent)
    return (1 << (12 * n + 90)) + k, normalized_binary_fraction(exponent, k)


def extract_bound(p: int, q: int, r: int) -> dict:
    if min(p, q, r) < 2:
        raise ValueError("All three exponents must be at least two")
    sigma = Fraction(1, p) + Fraction(1, q) + Fraction(1, r)
    if sigma >= 1:
        raise ValueError("The signature is not hyperbolic: reciprocal sum must be below one")
    if sigma > Fraction(41, 42):
        raise AssertionError("This would contradict the independently Lean-checked reciprocal gap")
    ratio = sigma / (1 - sigma)
    n_min = ratio.numerator // ratio.denominator
    candidates = []
    for n in range(n_min, 42):
        gap = 1 - sigma * (1 + Fraction(1, n + 1))
        if gap <= 0:
            raise AssertionError("Admissibility calculation failed")
        exponent = 1 / gap
        candidates.append((bound_order_key(n, exponent), n, exponent))
    _, n_best, exponent_best = min(candidates)
    continuous_top = 78 + 12 / (1 - sigma)
    return {
        "signature": [p, q, r],
        "reciprocal_sum": str(sigma),
        "smallest_admissible_n": n_min,
        "best_direct_n": n_best,
        "best_direct_epsilon": str(Fraction(1, n_best + 1)),
        "best_direct_tower_top": 12 * n_best + 90,
        "best_direct_exponent": str(exponent_best),
        "best_direct_bound": f"T_3({12 * n_best + 90})^({exponent_best})",
        "auxiliary_continuous_tower_top": str(continuous_top),
        "auxiliary_continuous_bound": f"2^(2^(2^({continuous_top})))",
        "search_certificate": (
            "All viable n<=41 compared exactly using double logarithms. "
            "For n>=42 the bound is at least T_3(594), exceeding the viable "
            "uniform bound T_3(582)^1764; thus omitted n cannot improve it."
        ),
        "meaning": "Upper bound on C=z^r for primitive positive solutions x^p+y^q=z^r",
        "status": "Conditional downstream extraction from the indicated upstream theorem",
        "practical_exhaustive_search": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("signature", type=int, nargs="*", help="Three integer exponents p q r")
    args = parser.parse_args()
    if len(args.signature) not in (0, 3):
        parser.error("Provide either no exponents or exactly three")
    signatures = [tuple(args.signature)] if args.signature else [
        (2, 3, 7), (2, 3, 8), (2, 4, 5), (3, 3, 4), (5, 5, 5), (100, 101, 102)
    ]
    print(json.dumps([extract_bound(*signature) for signature in signatures], indent=2))


if __name__ == "__main__":
    main()
