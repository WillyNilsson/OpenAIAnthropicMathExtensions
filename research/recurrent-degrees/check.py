"""Finite regression tests for the recurrence criteria and unlabelled examples."""
from itertools import combinations_with_replacement, product, permutations
from math import factorial, gcd, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from content import analyze, minimal, terms
import normal_form
import rays
from obstruction import construct
from factors import certificate, classify, split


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


def coefficients(roots):
    p = [1]
    for b in roots:
        p = [a-b*x for a, x in zip([0]+p, p+[0])]
    return [-a for a in p[:-1]]


def factor_tests():
    # Classification §6. A single factor X-1 misses the affine summand.
    assert terms([0, 3, 10], [4, -8, 5], 4)[3] == 26
    assert check([0, 3, 10, 27], [-4, 12, -13, 6]) == [-4, 12, -13, 6]
    assert check([0, 1, 4], [1, -3, 3]) == [1, -3, 3]
    cases = [
        ([1, 1, 1], lambda i: (i-3)**2-50, "Factors.triple"),
        ([1, 1, 1, 1, 5], lambda i: i**3+5**i, "Factors.triple"),
        ([1, 1, 2, 2], lambda i: i*2**i+i, "Factors.indexed_weighted"),
        ([1, 1, 7, 7], lambda i: i*7**i-i, "Factors.indexed_weighted"),
        ([1, 1, 2, 3], lambda i: i+2**i+3**i, "Factors.indexed"),
        ([2, 3], lambda i: 2**i+3**i, "OneJump.growing_lower"),
        ([2, 2, 4], lambda i: i*2**i+4**i, "Factors.weighted_bounds"),
        ([2, 2, 3], lambda i: i*2**i+3**i, "Factors.weighted"),
        ([0, 0, 1, 1, 1], lambda i: i**2 if i >= 2 else 1000, "Factors.triple"),
    ]
    for roots, f, theorem in cases:
        c = coefficients(roots)
        initial = [f(i) for i in range(len(c))]
        out = classify(initial, c)
        assert out["minimal_coefficients"] == c and out["theorem"] == "Extensions."+theorem
        cert = out["growth_certificate"]
        k = cert["start"]
        assert all(f(i) < f(i+1) for i in range(k, k+80))
        n = cert["record_from"]
        assert f(n) >= 0 and all(f(j) < f(n) for j in range(n))
        for i in [0, 1, len(c), len(c)+17, n]:
            expected = {"n": i, "n^2": i*i}
            for b in set(roots) - {0, 1}:
                expected[f"{b}^n"] = b**i
                expected[f"n*{b}^n"] = i*b**i
            for name, row in out["shift_readings"].items():
                assert sum(w*f(i+j) for j, w in enumerate(row["weights"])) == row["scale"]*expected[name]
        assert not certificate(initial, c, [*cert["rates"][:-1], 91], k)
    # A nonminimal triple root, a decreasing square, a delayed increase
    # outside the witness search, an oscillating sequence and finite support.
    for initial, c in [([1, 2, 3], [1, -3, 3]), ([0, -1, -4], [1, -3, 3]),
                       ([40000, 39601, 39204], [1, -3, 3]),
                       ([1, -2], [4, 0]), ([4, 5], [0, 0])]:
        assert "theorem" not in classify(initial, c)
    assert split([-2, 0, 1]) is None and split([1, 0, 1]) is None
    for roots in product([0, 1, 2, 5, 101], repeat=4):
        assert split([-c for c in coefficients(roots)]+[1]) == sorted(roots)
    assert split([10**60, -2*10**30, 1]) == [10**30, 10**30]


def observations():
    # A concrete finite word from the second highest binary digit of
    # successive marked ternary powers. Two unmarked powers occur inside.
    marks = []
    for m in range(49, 54):
        y = 3**m
        for r in range(6):
            x = 2**(71+r)
            if any(z+x <= y < z+2*x for z in [2**s for s in range(77, 85)]):
                marks.append((m, r))
    assert marks == [(49, 5), (50, 5), (53, 4)]
    for a, d, c in product([1, 2, 5], [0, 1, 7], [0, 3]):
        even = [2*(a*2**i+d*i+c) for i in range(50)]
        odd = [3**i for i in range(50)]
        u = [x for pair in zip(even, odd) for x in pair]
        assert terms(u[:8], [-6, 0, 17, 0, -17, 0, 7, 0], 100) == u
        assert sorted(x for x in u if x % 2 == 0) == even
        if d:
            for i, (p, q) in enumerate(zip(even, even[1:])):
                w = ((q-p)//2-d)//a
                assert w == 2**i and p == 2*(w*a+i*d+c)
                assert q == p+2*(w*a+d)
        else:
            for x in range(200):
                assert (2*(x*a+c) in u) == (x > 0 and x & (x-1) == 0)


def ray_tests():
    cases = [
        [[2, 1, 1, 0], [3, 1, 1, 0]],
        [[2, 1, 1, 0], [2, 3, 1, 0], [3, 1, 1, 0]],
        [[3, 8, 2, 1], [3, 8, 2, 1], [2, 12, 3, 1], [2, 7, 1, 1]],
        [[2, 4, 4, 2], [3, 2, 3, 4], [2, 5, 2, 0], [3, 3, 1, 0]],
        [[3, 81, 3, 5000]], [[2, 7, 2, 9], [2, 7, 1, 9]],
    ]
    for rows in cases:
        out = rays.analyze(rows)
        expected = [a*p**(r*n)+c for n in range(90) for p, a, r, c in rows]
        assert terms(out['initial'], out['coefficients'], len(expected)) == expected
        # Generate the entire range up to the largest test argument.
        for test in out['tests']:
            p, a, r, c, m = [test[k] for k in ('base', 'a', 'r', 'c', 'M')]
            limit = 1000*a*p**(r*(m+len(rows)+1))+c
            pool = set()
            for b, d, t, e in rows:
                value = d
                while value+e <= limit:
                    pool.add(value+e)
                    value *= b**t
            for x in range(1001):
                assert rays.accepts(pool.__contains__, test, x) == (x in {p**i for i in range(11)})
    for rows in [[], [[0, 1, 1, 0]], [[2, 0, 1, 1]], [[3, 4, 0, 0]], [[2, 1, 1, -1]],
                 [[3, True, 1, 0]], [[2, 3]]]:
        try:
            rays.analyze(rows)
        except ValueError:
            continue
        raise AssertionError("invalid branch input accepted")


def periodic_tests():
    rows = [[2, 1, 1, 0], [3, 1, 1, 0]]
    assert rays.masked(rows, 2, [0])['surviving_bases'] == [3]
    assert rays.masked(rows, 2, [1])['surviving_bases'] == [2]
    assert rays.masked(rows, 1, [0])['surviving_bases'] == []
    assert rays.masked(rows, 6, [0, 1])['surviving_bases'] == [2, 3]
    for data in [rows, [[3, 5, 2, 8], [2, 4, 1, 7], [3, 1, 3, 2]]]:
        for m in range(1, 8):
            for mask in product([False, True], repeat=m):
                report = rays.masked(data, m, [i for i, bit in enumerate(mask) if bit])
                original = {a*p**(r*n)+c for p, a, r, c in data for n in range(50)}
                recovered = set(report['prefix'])
                for p, a, r, c in report['uncovered']:
                    for n in range(50):
                        y = a*p**(r*n)+c
                        assert not mask[y % m]
                        recovered.add(y)
                assert {x for x in original if x < 10**12 and not mask[x % m]} == {
                    x for x in recovered if x < 10**12}
                assert report['surviving_bases'] == sorted({p for p, a, r, c in data
                    if any(not mask[(a*p**(r*n)+c) % m] for n in range(m, 2*m))})


def obstruction_tests():
    cases = [([0, 1, 4], [1, -3, 3]), ([1, 1, 2, 3], [-6, 0, 5, 0]),
             ([0, 2], [-4, 4]), ([0, 1], [-1, 0]), ([-1, -3], [0, 1])]
    cases.extend(([a], [b]) for a in range(-2, 3) for b in range(-2, 3))
    for initial, c in cases:
        out = construct(initial, c)
        vals = terms(initial, c, 60)
        samples = []
        for t, key in enumerate(["hidden_initial", "revealed_initial"]):
            seq = terms(out[key], out["coefficients"], 4*len(vals))
            m = out["minimal_coefficients"]
            assert terms(seq[:len(m)], m, len(seq)) == seq
            assert seq[0::4] == seq[2::4] == [2*n+2 for n in range(len(vals))]
            assert seq[1::4] == [8*x+4+t for x in vals]
            assert seq[3::4] == [8*x+4-t for x in vals]
            samples.append(seq)
        first, second = samples
        assert all(abs(a-b) <= 1 for a, b in zip(first, second))
        assert all(v % 2 == 0 and v != 0 for v in first)
        assert all((8*x+5 in second) == (x in vals) for x in range(100))
    assert len(cases) == 30


def split_tests():
    from fractions import Fraction
    from itertools import combinations_with_replacement
    from split_order_two import classify as solve, dependent

    for r, s in product(range(2, 41), repeat=2):
        # If both are powers of the same integer, exponents <= 5 suffice here.
        assert dependent(r, s) == bool({r**k for k in range(1, 6)} &
                                        {s**k for k in range(1, 6)})
    for initial, c in [([1], [1, 2]), ([0, 0], [1, 1]), ([1, 1], [-1, 0]),
                       ([0, True], [-6, 5]), ([2, 3], [0, 2.0])]:
        try:
            solve(initial, c)
        except ValueError:
            continue
        raise AssertionError("invalid or nonsplit recurrence accepted")
    for x, y, d in [(2, 5, "0'"), (1, 3, "computable"), (0, -1, "computable"),
                    (-1, 0, "0'"), (1, 2, "computable")]:
        assert solve([x, y], [-6, 5])["written_degree"] == d
    assert solve([2, 7], [-12, 7])["mixed"]  # 3 and 4
    assert "hardness" in solve([2, 17], [-72, 17])["lean"]  # 8 and 9
    assert solve([2, 18], [-72, 18])["written_degree"] == "0'"  # 6 and 12
    assert solve([2, 20], [-64, 20])["written_degree"] == "computable"  # 4 and 16
    assert solve([0, -2], [-4, -4])["surviving_parity"] == 0
    assert solve([0, 2], [-4, -4])["surviving_parity"] == 1
    assert solve([0, -2], [-4, 4])["written_degree"] == "computable"
    assert solve([0, 2], [-4, 4])["written_degree"] == "0''"
    assert solve([-1, 2], [-6, 5])["written_degree"] == "0'"
    count = 0
    for r, s in combinations_with_replacement(range(-6, 7), 2):
        co = [-r*s, r+s]
        for x, y in product(range(-3, 4), repeat=2):
            out = solve([x, y], co)
            a, b = out["roots"]
            assert sorted((a, b)) == [r, s]
            # Compare the direct Lean predicate with the independent
            # closed-form branches used for the written degree.
            has_reference = (out["case"] in {"independent", "dependent"} or
                             out["written_degree"] == "0''")
            assert out["reduction_test"] == has_reference
            if has_reference:
                ref = [a, b] if min(a, b) > 0 else [a*a, b*b]
                assert out["reference_bases"] == ref
                if a != b:
                    assert dependent(*ref) == (out["case"] == "dependent")
            seq = terms([x, y], co, 20)
            if "amplitudes" in out:
                m, k = map(Fraction, out["amplitudes"])
                assert all(t == m*a**i + k*b**i for i, t in enumerate(seq))
                if "mixed" in out:
                    assert out["mixed"] == (k > 0 and m != 0)
                    if out["mixed"]:
                        for i, (t, u) in enumerate(zip(seq, seq[1:])):
                            assert (b*t-u) / (m*(b-a)) + (u-a*t) / (k*(b-a)) == a**i+b**i
            if "affine_weight" in out:
                m, k = map(Fraction, out["affine_weight"])
                assert all(t == (m+k*i)*a**i for i, t in enumerate(seq))
            if out.get("surviving_parity") is not None:
                # Take a late sample to get past cancellations at close rates.
                sample = terms([x, y], co, 202)
                assert [i % 2 for i in [200, 201] if sample[i] >= 0] == [out["surviving_parity"]]
            count += 1
    assert count == 4459


def normal_form_tests():
    def compare(result, values, coefs):
        active = result["active"]
        assert coefficients(active) == minimal(values, coefs)
        if active:
            # Evaluate the product polynomial directly instead of differencing.
            w = coefficients(active[:-1])
            top = values[len(w)]-sum(a*b for a, b in zip(w, values))
            assert top and result["lead"] == top
        else:
            assert result["lead"] is None
        # A finite sanity check for this small sample only.
        last = terms(values, coefs, 100)
        assert result["infinite"] == (last[-1] > max(0, last[-2]))
        if result["infinite"]:
            assert result["canonical_initial"] == [0]*(len(active)-1)+[1]

    count = 0
    for r in range(1, 5):
        for roots in combinations_with_replacement(range(-2, 3), r):
            c = coefficients(roots)
            stride = coefficients([a*a for a in roots])
            for initial in product((-1, 0, 1), repeat=r):
                u = terms(list(initial), c, 2*r)
                out = normal_form.classify(u[:r], c)
                assert sorted(out["roots"]) == list(roots)
                compare(out["even"], u[::2], stride)
                compare(out["odd"], u[1::2], stride)
                assert out["infinite"] == (out["even"]["infinite"] or out["odd"]["infinite"])
                if min(roots) >= 0:
                    compare(out["whole"], u[:r], c)
                    assert out["whole"]["infinite"] == out["infinite"]
                count += 1
    # The same two branch reports, but different degrees for their union.
    for t in range(6):
        u = [2, 2+t, 4, 4+t, 6, 10+t]
        c = [1, 0, -3, 0, 3, 0]
        out = normal_form.classify(u, c)
        assert minimal(u, c) == c
        assert out["even"]["active"] == [1, 1] and out["even"]["lead"] == 2
        assert out["odd"]["active"] == [1, 1, 1] and out["odd"]["lead"] == 4
        assert "whole" not in out
        pool = set(terms(u, c, 300))
        assert all((x in pool) == (x % 2 == 0 or any(x == 2*i*i+2+t for i in range(10)))
                   for x in range(1, 200))
    for u, c in [([1, 2], [1, 1]), ([1, 0], [2, 0]), ([1, 2], [-1, 0]), ([False], [1])]:
        try:
            normal_form.classify(u, c)
        except ValueError:
            continue
        raise AssertionError("invalid or nonsplit recurrence accepted")
    print(f"PASS: {count} signed normal forms and 6 residue masks")


def ultimate_tests():
    # Evaluate E^D mod p^8 by squaring in Z[X]/(characteristic polynomial).
    # D is the stride in Ultimate.stepSize. Never enumerate its entire interval.
    count = 0
    for r in (1, 2, 3):
        for c in product(range(-1, 2), repeat=r):
            p = 2
            modulus = p**8
            stride = factorial((p**2)**r)

            def multiply(a, b):
                v = [0]*(len(a)+len(b)-1)
                for i, x in enumerate(a):
                    for j, y in enumerate(b):
                        v[i+j] += x*y
                while len(v) > r:
                    y = v.pop()
                    for i, x in enumerate(c):
                        v[len(v)-r+i] += y*x
                return [x % modulus for x in v]

            operator = [1]+[0]*(r-1)
            for bit in bin(stride)[2:]:
                operator = multiply(operator, operator)
                if bit == "1":
                    operator = multiply(operator, [0, 1])
            operator[0] -= 1
            lifted = [1]+[0]*(r-1)
            for k in range(1, 5):
                lifted = multiply(lifted, operator)
                # Multiply by E^r to discard the transient.
                residual = multiply(lifted, [0]*r+[1])
                assert all(x % p**(2*k) == 0 for x in residual)
            # Check both transformations directly on signed data.
            for v in product((-1, 0, 1), repeat=r):
                u = terms(list(v), c, 32)
                boosted = [-2**i*x for i, x in enumerate(u)]
                shifted = [7-x for x in u]
                d = [2**(r-i)*x for i, x in enumerate(c)]
                affine = [x-y for x, y in zip([0]+list(c), list(c)+[-1])]
                assert terms(boosted[:r], d, len(u)) == boosted
                assert terms(shifted[:r+1], affine, len(u)) == shifted
                count += 1
    print(f"PASS: 39 stride operators and {count} recurrence transformations in both directions")


def run():
    ultimate_tests()
    normal_form_tests()
    split_tests()
    obstruction_tests()
    periodic_tests()
    ray_tests()
    factor_tests()
    observations()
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
    print(f"PASS: {count} small presentations, boundary cases, pooled powers, 7 masks, 18 indexed families, 6 ray unions, 508 periodic masks, 30 obstruction pairs, 4459 split equations, word and factor tests")


if __name__ == "__main__":
    run()
