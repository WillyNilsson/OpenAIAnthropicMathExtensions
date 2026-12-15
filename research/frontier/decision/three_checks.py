"""Finite adversarial checks for the three-column compiler, standard library.

Run in the directory containing three.py and front.py.
The checks exercise exact endpoints and bound the queries independently.
They do not certify every infinity marker or any infinite theorem.
"""
from itertools import product
from random import Random
import json

from three import threshold_table
from front import solver


def _reading(B, n):
    return n * B**n


def _signature(rows, values, q):
    totals = [sum(a*b for a, b in zip(row, values)) for row in rows]
    return tuple(((v > 0) - (v < 0), v % q) for v in totals)


def _filtered(table, signs):
    return {key: cap for key, cap in table.items()
            if tuple(sign for sign, _ in key) == signs}


def check_finite_caps():
    # A_h=(B+1)A_m with A_m>0 forces m=B, h=B+1. Requiring A_m>A_n
    # leaves n=0,...,B-1. Thus every cutoff can be checked directly.
    count = 0
    for B, q in product((2, 3, 5, 11), (1, 2, 4, 6)):
        rows = [(1, -B-1, 0), (0, 1, 0), (0, 1, -1), (0, 0, 1)]
        table = threshold_table(B, rows, q, 3)
        seen = {}
        for n in range(B):
            vals = [_reading(B, j) for j in (B+1, B, n)]
            key = _signature(rows, vals, q)
            seen[key] = n
        finite = _filtered(table, (0, 1, 1, 0))
        finite.update(_filtered(table, (0, 1, 1, 1)))
        if finite != seen:
            raise AssertionError((B, q, finite, seen))
        count += 1
    return count


def check_moving_roots():
    # Force h=m+1 and m>n>0. The final row then says c*n=B**(g+1)
    # with g=m-n. For B=2,q=7 the pair period is 21 and powers of two
    # modulo 21 have period 6. Their common period is 42, not 21.
    count = 0
    for B, q, c in ((2, 7, 1), (2, 7, 8), (2, 3, 3), (3, 2, 9),
                    (3, 4, 2), (6, 6, 12), (6, 1, 5), (10, 3, 8)):
        rows = [(1, -B, 0), (-1, 2*B, 0), (0, 1, -1), (0, 0, 1), (1, -B, -c)]
        table = threshold_table(B, rows, q, 3)
        got = _filtered(table, (1, 1, 1, 1, 0))
        expected = {}
        for g in range(1, 150):
            n, r = divmod(B**(g+1), c)
            if r:
                continue
            indices = (n+g+1, n+g, n)
            residues = [i*pow(B, i, q) % q for i in indices]
            key = tuple((sign, mod) for sign, (_, mod) in
                        zip((1, 1, 1, 1, 0), _signature(rows, residues, q)))
            if g > 70:
                expected[key] = None
            else:
                expected[key] = n
        if got != expected:
            raise AssertionError((B, q, c, got, expected))
        count += 1
    return count


def check_close_roots():
    # With h=m+1 the last two strict tests give the narrow open interval
    # B**(g+1)/(c+1) < n < B**(g+1)/c. Its width eventually exceeds a
    # full residue period. Generate many witnesses without the table code.
    count = 0
    for B, q, c in ((2, 3, 17), (3, 4, 10), (6, 5, 31)):
        rows = [(1, -B, 0), (-1, 2*B, 0), (0, 1, -1), (0, 0, 1),
                (1, -B, -c), (-1, B, c+1)]
        got = _filtered(threshold_table(B, rows, q, 3), (1,)*len(rows))
        expected = {}
        for g in range(21, 60):
            low = B**(g+1)//(c+1)
            for n in range(low+1, low+40):
                if not c*n < B**(g+1) < (c+1)*n:
                    raise AssertionError((B, c, n, g))
                vals = [i*pow(B, i, q) % q for i in (n+g+1, n+g, n)]
                key = tuple((1, mod) for _, mod in _signature(rows, vals, q))
                expected[key] = None
        if got != expected:
            raise AssertionError((B, q, c))
        count += 1
    return count


def check_mixed():
    # First row bounds all four unknowns, so this direct finite comparison
    # decides every tested input independently of any large-index argument.
    rng = Random(23165)
    count = 0
    for B in (2, 3, 5, 9):
        for j in range(5):
            M = [[1, 1, 1, 1], [rng.randint(-5, 5) for _ in range(4)]]
            if j == 0:
                M[1] = [1, -B, -1, 0]
            if j == 1:
                M[1] = [1, -2*B, B*B, 0]
            if j == 2:
                M[1][3] = 2
            dec = solver(M, [2, 0, 1], B)
            bound = 16
            domain = [_reading(B, i) for i in range(6) if _reading(B, i) <= bound]
            image = set()
            for x in product(domain, domain, domain, range(bound+1)):
                if sum(x) <= bound:
                    image.add((sum(x), sum(a*y for a, y in zip(M[1], x))))
            positive = rng.sample(sorted(image), 8)
            probes = [(rng.randint(-1, bound), rng.randint(-40, 40)) for _ in range(20)]
            for b in positive + probes:
                if dec(b) != (b in image):
                    raise AssertionError((B, M, b))
                count += 1
    return count


def check_grid():
    rng = Random(8361)
    total = 0
    for B, q in product((2, 3, 5), (1, 2, 3, 4)):
        rows = [tuple(rng.randint(-6, 6) for _ in range(3)) for _ in range(3)]
        rows.append((0, 0, 0))
        table = threshold_table(B, rows, q, 3)
        indices = list(range(24)) + [60, 61, 93, 94]
        values = {n: _reading(B, n) for n in indices}
        for triple in product(indices, repeat=3):
            key = _signature(rows, [values[i] for i in triple], q)
            cap = table[key]
            if cap is not None and min(triple) > cap:
                raise AssertionError((B, rows, triple))
            total += 1
    return total


def check_front():
    # The first three rows force h=m+1, m>n and n=B**(m-n+1) for t>0.
    # Choosing the gap arbitrarily large handles every lower target t.
    B = 16
    matrix = [[1, -B, -1, 0, 0, 0], [-1, 2*B, 0, -1, 0, 0],
              [0, 1, -1, 0, -1, 0], [0, 0, 1, 0, 0, -1]]
    endpoint = solver(matrix, [0, 1, 2], B)
    count = 0
    for target in (1, 2, 17, 2**30, 2**1000):
        if not endpoint([0, 1, 1, target]):
            raise AssertionError(("endpoint", target))
        count += 1

    # These require more than one ordinary projection, signed coefficients,
    # nontrivial residues, and both orientations of one-sided target bounds.
    even = solver([[6, -10]], [])
    coins = solver([[-1, -1, -1, -2, -3]], [0, 1, 2])
    prefix = solver([[1, -3, 0], [0, 1, -1]], [0, 1])
    zero = solver([[]], [])
    deep = solver([[0]*1200 + [1]], [1200])
    for t in range(-18, 19):
        got = (even([t]), coins([t]), prefix([0, t]), zero([t]), deep([t]))
        want = (t % 2 == 0, t <= 0 and t != -1, t <= 8, t == 0, t in (0, 2, 8))
        if got != want:
            raise AssertionError((t, got, want))
        count += len(got)
    return count


def run():
    return dict(finite_cutoff_tables=check_finite_caps(),
                moving_root_tables=check_moving_roots(),
                narrow_interval_tables=check_close_roots(),
                signed_triples=check_grid(),
                mixed_queries=check_mixed(),
                special_queries=check_front())


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True))
