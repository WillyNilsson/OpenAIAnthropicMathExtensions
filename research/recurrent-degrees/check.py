"""Finite regression tests for content.py and the two unlabelled examples."""
from itertools import product, permutations
from math import gcd, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from content import analyze, terms


def det(u, r):
    # Independent small Hankel rank check by the permutation formula.
    return sum((-1)**sum(p[i] > p[j] for i in range(r) for j in range(i+1, r))
               * prod(u[i+p[i]] for i in range(r)) for p in permutations(range(r)))


def check(initial, c):
    out = analyze(initial, c)
    a = out["minimal_coefficients"]
    r = len(a)
    u = terms(initial, c, 32)
    assert r <= len(c) and det(u, r)
    assert all(u[i+r] == sum(a[j]*u[i+j] for j in range(r)) for i in range(32-r))
    if out["unbounded_common_tail_divisors"]:
        b = out["divisor_base"]
        assert b >= 2 and r == out["block_size"]
        for m in range(6):
            assert all(x % b**m == 0 for x in u[m*r:])
    else:
        # For a primitive minimal polynomial the Hankel determinant
        # bounds common divisors of all complete windows.
        d = det(u, r)
        for i in range(len(u)-r+1):
            g = gcd(*u[i:i+r])
            assert g and d % g == 0
    return a


def run():
    assert check([1, 2], [-2, 3]) == [2]  # 2^n in a nonminimal presentation
    assert check([0, 0], [1, 1]) == []
    assert check([0, 9], [0, 0]) == [0, 0]
    assert check([1, -3], [-6, 2]) == [-6, 2]
    assert check([0, 2], [-4, 4]) == [-4, 4]
    assert check([1, 2], [0, 1]) == [0, 1]  # transient followed by a constant
    count = 0
    for r in range(1, 4):
        for initial in product(range(-1, 2), repeat=r):
            for c in product(range(-2, 3), repeat=r):
                check(list(initial), list(c))
                count += 1
    for start, coefs in [([], []), ([1], []), ([1], [True]), ([2.0], [2])]:
        try:
            analyze(start, coefs)
        except ValueError:
            continue
        raise AssertionError("invalid input accepted")

    pooled = [-6, 0, 5, 0]
    assert check([1, 1, 2, 3], pooled) == pooled
    u = terms([1, 1, 2, 3], pooled, 100)
    assert u == [(2 + i%2)**(i//2) for i in range(100)]
    for x in range(10000):
        for b in (2, 3):
            assert (b*x in u) == (x in u[b-2::2])
    for b in range(2, 9):
        a = [-b*b, 0, 2*b*b+2*b, 0, -(b*b+4*b+1), 0, 2*b+2, 0]
        v = [i if i%2 else i*b**(i//2) for i in range(100)]
        assert check(v[:8], a) == a
        assert terms(v[:8], a, 100) == v
        assert not analyze(v[:8], a)["unbounded_common_tail_divisors"]
    print(f"PASS: {count} small presentations, boundary cases, pooled powers and 7 masks")


if __name__ == "__main__":
    run()
