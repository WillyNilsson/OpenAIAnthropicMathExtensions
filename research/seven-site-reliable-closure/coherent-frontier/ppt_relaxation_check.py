#!/usr/bin/env python3
"""Exact certificates for the simultaneous-PPT seven-site relaxation.

No numerical eigenvalues are used. The all-n argument is in
PPT_RELAXATION.md; this checks its finite graph and matrix identities.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path


VERTICES = ("A", "B", "C", "r", "s", "p", "q")
EDGES = (
    ("A", "r", 2), ("A", "s", 2), ("B", "s", 2),
    ("B", "q", 2), ("C", "p", 2), ("C", "r", 2),
    ("p", "q", 2), ("p", "s", 1), ("q", "r", 1),
    ("r", "s", 1),
)


def cuts():
    # Fix A outside the cut to choose one representative per complement.
    rows = []
    for mask in range(1, 1 << 6):
        side = {VERTICES[j + 1] for j in range(6) if mask >> j & 1}
        crossing = sum(w for x, y, w in EDGES if (x in side) != (y in side))
        terminal_subset = tuple(i for i, t in enumerate("ABC") if t in side)
        rows.append((tuple(sorted(side)), crossing, terminal_subset))
    assert len(rows) == 63
    assert min(c for _, c, t in rows if t) == 4
    assert min(c for _, c, t in rows if not t) == 5
    assert sum(bool(t) for _, _, t in rows) == 48
    return rows


def parameters(n, k=None):
    c, h = 2 ** (4 * n), 2 ** (5 * n)
    k = c // 4 if k is None else k
    a, b = Q(1, h + 1), Q(1, k * (c - 1))
    mass = k * a + 3 * k * (k - 1) * b
    assert 0 < mass <= 1
    return c, h, k, a, b, mass


def encode(v, base):
    out = 0
    for x in v:
        out = base * out + x
    return out


def decode(x, length, base):
    out = [0] * length
    for j in reversed(range(length)):
        out[j] = x % base
        x //= base
    assert x == 0
    return out


def partial_transpose(matrix, length, base, indices):
    result = {}
    for (row, col), value in matrix.items():
        r, s = decode(row, length, base), decode(col, length, base)
        for i in indices:
            r[i], s[i] = s[i], r[i]
        key = (encode(r, base), encode(s, base))
        assert key not in result
        result[key] = value
    return result


def scaled_sum(x, a, y, b):
    z = defaultdict(Q)
    for key, value in x.items():
        z[key] += a * value
    for key, value in y.items():
        z[key] += b * value
    return {key: value for key, value in z.items() if value}


def output_matrices(n, k):
    _, _, _, a, b, mass = parameters(n, k)
    # Distribute the residual uniformly on the all-equal diagonal.
    sigma = {}
    for v in product(range(k), repeat=3):
        if len(set(v)) == 1:
            sigma[(encode(v, k), encode(v, k))] = a + (1 - mass) / k
        elif len(set(v)) == 2:
            sigma[(encode(v, k), encode(v, k))] = b
    phi = {
        (encode((i, i, i), k), encode((j, j, j), k)): Q(1, k)
        for i in range(k) for j in range(k)
    }
    assert sum(v for (i, j), v in sigma.items() if i == j) == 1
    assert sum(v for (i, j), v in phi.items() if i == j) == 1
    return phi, sigma


def verify_psd_blocks(matrix, dimension):
    """Check every exact block: singleton, 2x2, or constant rank-one update."""
    adjacency = {i: set() for i in range(dimension)}
    for (i, j), value in matrix.items():
        assert value == matrix.get((j, i), Q(0))
        if i != j and value:
            adjacency[i].add(j)
            adjacency[j].add(i)
    unseen = set(adjacency)
    sizes = Counter()
    while unseen:
        seed = min(unseen)
        stack, component = [seed], set()
        while stack:
            i = stack.pop()
            if i in component:
                continue
            component.add(i)
            stack.extend(adjacency[i] - component)
        unseen -= component
        ids = sorted(component)
        size = len(ids)
        sizes[size] += 1
        if size == 1:
            assert matrix.get((seed, seed), 0) >= 0
        elif size == 2:
            i, j = ids
            a, b = matrix.get((i, i), 0), matrix.get((j, j), 0)
            z = matrix.get((i, j), 0)
            assert a >= 0 and b >= 0 and a * b - z * z >= 0
        else:
            diagonal = matrix.get((ids[0], ids[0]), 0)
            off = matrix.get((ids[0], ids[1]), 0)
            for i in ids:
                for j in ids:
                    assert matrix.get((i, j), 0) == (diagonal if i == j else off)
            assert diagonal - off >= 0
            assert diagonal + (size - 1) * off >= 0
    return dict(sorted(sizes.items()))


def multiply(a, b):
    right_rows = defaultdict(list)
    for (i, j), value in b.items():
        right_rows[i].append((j, value))
    out = defaultdict(Q)
    for (i, j), av in a.items():
        for k, bv in right_rows[j]:
            out[(i, k)] += av * bv
    return {key: value for key, value in out.items() if value}


def small_input_certificate():
    # Three unit Bell pairs on a four-node star, six actual input qubits.
    labels = [(a, b, c, a, b, c) for a, b, c in product(range(2), repeat=3)]
    support = [encode(v, 2) for v in labels]
    projector = {(i, j): Q(1, 8) for i in support for j in support}
    assert multiply(projector, projector) == projector
    nodes = ("A", "B", "C", "h")
    bits = {"A": [0], "B": [1], "C": [2], "h": [3, 4, 5]}
    edges = (("A", "h"), ("B", "h"), ("C", "h"))
    results = []
    for mask in range(1, 8):
        side = {nodes[j + 1] for j in range(3) if mask >> j & 1}
        selected = [i for node in side for i in bits[node]]
        m = partial_transpose(projector, 6, 2, selected)
        d = 2 ** sum((a in side) != (b in side) for a, b in edges)
        square = multiply(m, m)
        cube = multiply(square, m)
        assert cube == {key: value / (d * d) for key, value in m.items()}
        assert sum(v for (i, j), v in m.items() if i == j) == 1
        assert sum(v for (i, j), v in square.items() if i == j) == 1
        results.append({"side": sorted(side), "schmidt_dimension": d,
                        "exact_cubic_spectral_identity": True})
    return results


def run():
    rows = cuts()
    scalar = []
    for n in list(range(1, 25)) + [120]:
        c, h, k, a, b, mass = parameters(n)
        assert mass < Q(7, 8)
        assert k * (c + 1) >= h + 1
        checks = 0
        for _, crossing, terminals in rows:
            d = 2 ** (n * crossing)
            if terminals:
                assert (d + 1) * a >= Q(1, k)
                assert (d - 1) * b >= Q(1, k)
                checks += 2
            else:
                assert (d + 1) * a >= 1
                checks += 1
        scalar.append({"copies": n, "exact_ghz_bits": 4 * n - 2,
                       "cut_psd_inequalities": checks,
                       "noise_mass_approximation": float(mass),
                       "all_checks_exact": True})

    actual_blocks = []
    for k in (2, 3, 4, 5):
        phi, sigma = output_matrices(1, k)
        for side, crossing, terminals in rows:
            d = 2 ** crossing
            pt = partial_transpose(phi, 3, k, terminals)
            assert partial_transpose(sigma, 3, k, terminals) == sigma
            # These are the numerator blocks in the Choi eigenbasis.
            plus = scaled_sum(sigma, d - 1, pt, 1)
            minus = scaled_sum(sigma, d + 1, pt, -1)
            verify_psd_blocks(plus, k ** 3)
            verify_psd_blocks(minus, k ** 3)
        actual_blocks.append({"target_dimension": k, "cuts_checked": len(rows),
                              "exact_positive_choi_blocks": 2 * len(rows)})

    return {
        "status": "pass",
        "arithmetic": "Python integers and fractions.Fraction; no numerical eigenvalues",
        "scope": "finite certificates for the written simultaneous-PPT proof; no LOCC construction",
        "cut_counts": {"terminal_splitting": 48, "helper_only": 15},
        "minimum_cut_bits": {"terminal_splitting": 4, "helper_only": 5},
        "minimum_terminal_cut_sides": [list(s) for s, c, t in rows if t and c == 4],
        "minimum_helper_cut_sides": [list(s) for s, c, t in rows if not t and c == 5],
        "scalar_block_certificates": scalar,
        "actual_output_matrix_certificates": actual_blocks,
        "actual_small_input_matrix_certificates": small_input_certificate(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = run()
    data = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(data)
    print(data, end="")


if __name__ == "__main__":
    main()
