"""Evaluate the written classification in Synchronization.md, Section 7.

Read {"initial": [u0,u1], "coefficients": [c0,c1]} with u(n+2) =
c0*u(n) + c1*u(n+1). The predicate observes only nonnegative values.
The output distinguishes the written degree from the Lean coverage.
"""
from fractions import Fraction
from math import isqrt
import json
import sys


def dependent(a, b):
    """Euclid on exponents. A failed exact division excludes a common base."""
    if min(a, b) < 2:
        raise ValueError("bases must be at least two")
    while a != b:
        a, b = sorted((a, b))
        b, rem = divmod(b, a)
        if rem:
            return False
    return True


def classify(initial, coefficients):
    if any(type(v) is not list or len(v) != 2 or any(type(i) is not int for i in v)
           for v in (initial, coefficients)):
        raise ValueError("expected two initial integers and two integer coefficients")
    x, y = initial
    c, d = coefficients
    disc = d*d + 4*c
    if disc < 0 or isqrt(disc)**2 != disc:
        raise ValueError("outside the theorem, characteristic roots are not integers")
    h = isqrt(disc)
    r, s = sorted(((d-h)//2, (d+h)//2), key=abs)
    # SignedRoots.Test selects the canonical reduction. It is not by
    # itself a hardness test when the two remaining bases are dependent.
    test = (abs(r) >= 2 and r+s != 0 and y != r*x and y != s*x and
            (s < 0 or y > r*x))
    result = dict(roots=[r, s], written_degree="computable", reduction_test=test)
    if not test:
        result.update(lean="SignedRoots.all_split proves computability")
    else:
        roots = [r, s] if min(r, s) >= 0 else [r*r, s*s]
        result.update(reference_bases=roots)
        if r == s:
            result.update(lean="SignedRoots.active gives equivalence to the weighted power. "
                               "The two-jump theorem uses the separate decision project")
        elif ((dependent(2, roots[0]) and dependent(3, roots[1])) or
              (dependent(3, roots[0]) and dependent(2, roots[1]))):
            result.update(lean="SignedRoots.lower gives halting hardness. "
                               "Synchronized.signed assumes Geometry for the upper bound")
        else:
            result.update(lean="SignedRoots.active gives equivalence to the synchronized sum")
    if not r:
        result.update(case="zero root")
    elif abs(s) <= 1:
        result.update(case="affine on parity classes")
    elif r == s:
        slope = Fraction(y, r) - x
        result.update(case="repeated root", affine_weight=[str(x), str(slope)])
        if slope and (r < 0 or slope > 0):
            result.update(written_degree="0''", surviving_parity=(
                None if r > 0 else int(slope < 0)))
    elif abs(r) == abs(s):
        result.update(case="opposite roots")
    elif abs(r) == 1:
        result.update(case="constant shift on parity classes")
    else:
        a, b = Fraction(s*x-y, s-r), Fraction(y-r*x, s-r)
        result.update(amplitudes=[str(a), str(b)])
        if not a or not b:
            result.update(case="one or zero active roots")
        elif s > 0 and b < 0:
            result.update(case="eventually negative")
        else:
            common = dependent(abs(r), abs(s))
            result.update(case="dependent" if common else "independent",
                          written_degree="computable" if common else "0'",
                          surviving_parity=None if s > 0 else int(b < 0))
        if r > 0 and s > 0:
            result.update(mixed=r*x < y and y != s*x)
    return result


if __name__ == "__main__":
    try:
        data = json.load(sys.stdin)
        print(json.dumps(classify(data["initial"], data["coefficients"]), indent=2))
    except (ValueError, KeyError, TypeError) as error:
        sys.exit(f"Invalid recurrence input ({error})")
