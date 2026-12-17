"""Decide unbounded common tail divisibility for a monic integral recurrence.

Read {"initial": [...], "coefficients": [...]} from standard input.
Both lists are oldest first. This tests one upper-bound method.
"""
from fractions import Fraction
from math import gcd
import json
import sys


def terms(initial, coefficients, length):
    r = len(coefficients)
    values = initial.copy()
    for i in range(length - r):
        values.append(sum(c * values[i+j] for j, c in enumerate(coefficients)))
    return values[:length]


def minimal(initial, coefficients):
    """Find the first dependent column among shifts restricted to rows 0,...,r-1."""
    r = len(coefficients)
    u = terms(initial, coefficients, 2*r)
    basis = []
    for j in range(r + 1):
        col = list(map(Fraction, u[j:j+r]))
        relation = [Fraction(int(i == j)) for i in range(r + 1)]
        for k, vec, poly in basis:
            factor = col[k]
            if factor:
                col = [x - factor*y for x, y in zip(col, vec)]
                relation = [x - factor*y for x, y in zip(relation, poly)]
        pivot = next((i for i, x in enumerate(col) if x), None)
        if pivot is None:
            # Leading coefficient is one. Gauss's lemma gives integral entries.
            if relation[j] != 1 or any(x.denominator != 1 for x in relation):
                raise ArithmeticError("unexpected nonintegral minimal polynomial")
            return [-int(x) for x in relation[:j]]
        scale = col[pivot]
        basis.append((pivot, [x/scale for x in col], [x/scale for x in relation]))
    raise ArithmeticError("the supplied recurrence must give a dependence")


def analyze(initial, coefficients):
    if (type(initial) is not list or type(coefficients) is not list
            or not initial or len(initial) != len(coefficients)
            or any(type(x) is not int for x in initial + coefficients)):
        raise ValueError("use two equally long nonempty lists of integers")
    c = minimal(initial, coefficients)
    g = gcd(*c)
    covered = g != 1
    result = {
        "minimal_coefficients": c,
        "unbounded_common_tail_divisors": covered,
    }
    if covered:
        # g = 0 includes every finite support sequence, also the zero sequence.
        result.update(divisor_base=g or 2, block_size=len(c),
                      conclusion="fixed queries computable, truth and compiler at most two jumps")
    else:
        result.update(conclusion="no degree conclusion from common tail divisors")
    return result


if __name__ == "__main__":
    try:
        data = json.load(sys.stdin)
        print(json.dumps(analyze(data["initial"], data["coefficients"]), indent=2))
    except (ValueError, KeyError, TypeError) as error:
        sys.exit(f"Invalid recurrence input ({error})")
