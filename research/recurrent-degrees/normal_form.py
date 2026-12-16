"""Finite tests for arbitrary-order equations with integer characteristic roots.

Input lists are oldest first, as in content.py. Each branch has its own
canonical representative. The union can lose information about a branch.
"""
from math import isqrt
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from content import terms
from factors import divide, split


def integer_roots(c):
    """Split (-1)^r P(T)P(-T) in T², then check every signed factor in P."""
    p = [-a for a in c] + [1]
    r = len(c)
    squares = [0]*(r+1)
    for i, a in enumerate(p):
        for j in range(i % 2, r+1, 2):
            squares[(i+j)//2] += (-1)**(r+j)*a*p[j]
    roots = split(squares)
    if roots is None:
        return None
    signed = []
    for square in roots:
        a = isqrt(square)
        if a*a != square:
            return None
        for b in (a, -a):
            q, rem = divide(p, b)
            if rem == 0:
                signed.append(b)
                p = q
                break
        else:
            return None
    return signed


def diff(u, a):
    return [y-a*x for x, y in zip(u, u[1:])]


def lead(roots, u):
    for a in roots:
        u = diff(u, a)
    return u[0]


def branch(roots, values):
    """Extensions.Trim.trim and test on one nonnegative split list."""
    u = values
    active = []
    for i, a in enumerate(roots):
        if lead(roots[i+1:], u):
            active.append(a)
            u = diff(u, a)
    if not active:
        return dict(active=[], lead=None, infinite=False)
    b = active[-1]
    high = lead(active[:-1], values)
    tall = b >= 2 or (b == 1 and active.count(1) >= 2)
    result = dict(active=active, lead=high, infinite=tall and high > 0)
    if result["infinite"]:
        result["canonical_initial"] = [0]*(len(active)-1)+[1]
    return result


def classify(initial, coefficients):
    if (type(initial) is not list or type(coefficients) is not list
            or not initial or len(initial) != len(coefficients)
            or any(type(x) is not int for x in initial + coefficients)):
        raise ValueError("use two equally long nonempty lists of integers")
    roots = integer_roots(coefficients)
    if roots is None:
        raise ValueError("outside the theorem, the supplied polynomial does not split over Z")
    u = terms(initial, coefficients, 2*len(roots))
    squares = [a*a for a in roots]
    even, odd = (branch(squares, u[i::2]) for i in (0, 1))
    result = dict(roots=roots, even=even, odd=odd, infinite=even["infinite"] or odd["infinite"])
    if min(roots) >= 0:
        result["whole"] = branch(roots, initial)
        if result["whole"]["infinite"] != result["infinite"]:
            raise ArithmeticError("inconsistent range tests")
    if not result["infinite"]:
        result["conclusion"] = "finite range, computable theory and compiler"
    elif "whole" in result:
        result["conclusion"] = "equivalent to the canonical solution for the whole active list"
    else:
        result["conclusion"] = "infinite range, branch reductions alone do not classify its degree"
    return result


if __name__ == "__main__":
    try:
        data = json.load(sys.stdin)
        print(json.dumps(classify(data["initial"], data["coefficients"]), indent=2))
    except (ValueError, KeyError, TypeError) as error:
        sys.exit(f"Invalid recurrence input ({error})")
