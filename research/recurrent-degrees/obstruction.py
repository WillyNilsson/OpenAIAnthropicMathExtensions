"""Generate two adjacent recurrence sequences with the same minimal equation.

The first range consists of the positive even numbers. Membership of x in
the original nonnegative range is membership of 8*x+5 in the second range.
Read initial values and coefficients in oldest-first order, as in content.py.
"""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from content import minimal, terms


def construct(initial, coefficients):
    if (type(initial) is not list or type(coefficients) is not list
            or not initial or len(initial) != len(coefficients)
            or any(type(x) is not int for x in initial + coefficients)):
        raise ValueError("use two equally long nonempty lists of integers")
    # P(X^4) * (X^4 - 1)^2. The leading coefficient of P is one.
    polynomial = [0] * (4*len(initial)+9)
    for i, a in enumerate([-x for x in coefficients]+[1]):
        polynomial[4*i] += a
        polynomial[4*i+4] -= 2*a
        polynomial[4*i+8] += a
    common = [-x for x in polynomial[:-1]]
    first, second = [], []
    for n, y in enumerate(terms(initial, coefficients, len(initial)+2)):
        a, b = 2*n+2, 8*y+4
        first.extend([a, b, a, b])
        second.extend([a, b+1, a, b-1])
    c = minimal(first, common)
    if c != minimal(second, common):
        raise ArithmeticError("the minimal equations differ")
    return dict(coefficients=common, hidden_initial=first, revealed_initial=second,
                minimal_coefficients=c)


if __name__ == "__main__":
    try:
        data = json.load(sys.stdin)
        print(json.dumps(construct(data["initial"], data["coefficients"])))
    except (ValueError, KeyError, TypeError) as error:
        sys.exit(f"Invalid recurrence input ({error})")
