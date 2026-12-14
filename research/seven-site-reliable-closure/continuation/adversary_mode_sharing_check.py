#!/usr/bin/env python3
"""Exact certificates for coherent mode sharing; standard library only.

This verifies actual monomial GHZ embeddings, not an entropy-cone model.
All structural checks and purities use integers or fractions.  Floating-point
logs are used only for the human-readable entropy summaries.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import json
import math
from pathlib import Path


def spectrum_rows(spectrum):
    return [
        {"eigenvalue": str(value), "multiplicity": count}
        for value, count in sorted(spectrum.items(), reverse=True)
    ]


def entropy(spectrum, alpha=1):
    if alpha == 1:
        return -sum(count * float(value) * math.log2(float(value))
                    for value, count in spectrum.items())
    if math.isinf(alpha):
        return -math.log2(float(max(spectrum)))
    moment = sum(count * float(value) ** alpha
                 for value, count in spectrum.items())
    return math.log2(moment) / (1 - alpha)


def certificate(h, d, k):
    assert h >= 2 and d >= 2 and 0 <= k <= h
    D, K = h * d, (h * d) ** 2
    # The first k values of w use the Latin mode; the other values split.
    terms, blocks = [], defaultdict(list)
    for a in range(h):
        for x in range(d):
            r = a * d + x
            for b in range(h):
                for y in range(d):
                    s = b * d + y
                    w = (a + b) % h
                    u = (x + y) % d
                    f = w * d + (u if w < k else x)
                    g = w * d + (u if w < k else y)
                    term = (r, s, s, f, g, r)
                    terms.append(term)
                    blocks[(a, b)].append(term)
    assert len(terms) == K and len(set(terms)) == K
    for ports in [(0, 1), (2, 3), (4, 5)]:
        assert len({tuple(t[p] for p in ports) for t in terms}) == K

    # Every crossed block is a complete d-by-d all-ones matrix or a
    # permutation of the d^2-by-d^2 identity. Different blocks have disjoint
    # row and column supports. After division by sqrt(K)=D, their exact
    # squared singular values are respectively 1/h^2 and 1/(h^2 d^2).
    seen_rows, seen_cols = set(), set()
    spec_L, block_kinds = Counter(), Counter()
    for (a, b), block in blocks.items():
        edges = {
            ((t[0], t[3], t[5]), (t[1], t[2], t[4])) for t in block
        }
        rows = {r for r, c in edges}
        cols = {c for r, c in edges}
        assert not (rows & seen_rows) and not (cols & seen_cols)
        seen_rows |= rows
        seen_cols |= cols
        if (a + b) % h < k:
            assert len(rows) == len(cols) == len(edges) == d * d
            assert all(v == 1 for v in Counter(r for r, c in edges).values())
            assert all(v == 1 for v in Counter(c for r, c in edges).values())
            spec_L[Fraction(1, h * h * d * d)] += d * d
            block_kinds["latin"] += 1
        else:
            assert len(rows) == len(cols) == d
            assert edges == {(r, c) for r in rows for c in cols}
            spec_L[Fraction(1, h * h)] += 1
            block_kinds["split"] += 1
    expected_L = Counter()
    if k < h:
        expected_L[Fraction(1, h * h)] = h * (h - k)
    if k:
        expected_L[Fraction(1, h * h * d * d)] = h * k * d * d
    assert spec_L == expected_L

    # W, U and V are diagonal: equality of complementary coordinates
    # already forces equality of the label. Count their diagonal entries.
    spectra = {}
    for name, ports in {"W": (3, 4), "U": (0, 5), "V": (1, 2)}.items():
        rest = tuple(p for p in range(6) if p not in ports)
        complementary_labels = [tuple(t[p] for p in rest) for t in terms]
        assert len(set(complementary_labels)) == K
        counts = Counter(tuple(t[p] for p in ports) for t in terms)
        spectra[name] = Counter(Fraction(n, K) for n in counts.values())
    expected_W = Counter()
    if k < h:
        expected_W[Fraction(1, h * d * d)] = (h - k) * d * d
    if k:
        expected_W[Fraction(1, h * d)] = k * d
    assert spectra["W"] == expected_W
    assert spectra["U"] == spectra["V"] == Counter({Fraction(1, D): D})
    spec_W = spectra["W"]
    assert sum(v * n for v, n in spec_L.items()) == 1
    assert sum(v * n for v, n in spec_W.items()) == 1

    # Shannon equality is exact at the level of log h / log d coefficients.
    lam = Fraction(k, h)
    coeff_L = (Fraction(2), 2 * lam)
    coeff_W = (Fraction(1), 2 - lam)
    assert tuple(coeff_L[j] + 2 * coeff_W[j] for j in [0, 1]) == (4, 4)

    p_L = sum(n * v * v for v, n in spec_L.items())
    p_W = sum(n * v * v for v, n in spec_W.items())
    ratio = D**4 * p_L * p_W**2
    if 0 < k < h:
        assert len(spec_L) == len(spec_W) == 2
        assert ratio > 1
    else:
        assert ratio == 1
    return {
        "h": h, "d": d, "k": k, "D": D, "K": K,
        "all_three_codeword_families_orthonormal": True,
        "exact_crossed_block_counts": dict(block_kinds),
        "spectrum_L": spectrum_rows(spec_L),
        "spectrum_W": spectrum_rows(spec_W),
        "spectrum_U_and_V": spectrum_rows(spectra["U"]),
        "shannon_log_h_log_d_coefficients_L": [str(v) for v in coeff_L],
        "shannon_log_h_log_d_coefficients_W": [str(v) for v in coeff_W],
        "shannon_equality_certified": True,
        "purity_L": str(p_L), "purity_W": str(p_W),
        "D4_times_purity_L_times_purity_W_squared": str(ratio),
        "same_order_renyi_slacks_bits": {
            str(a): entropy(spec_L, a) + 2 * entropy(spec_W, a) - 4 * math.log2(D)
            for a in [1, 1.01, 1.1, 1.5, 2, 3, math.inf]
        },
        "mixed_order_reciprocal_slacks_bits": {
            str(a): entropy(spec_L, 1 / a) + 2 * entropy(spec_W, a) - 4 * math.log2(D)
            for a in [1, 1.1, 1.5, 2]
        },
    }


def overlap_certificate(D1, D2):
    assert D1 >= 1 and D2 >= 1 and D1 % D2 == 0
    D, K, Jsize = D1 * D2, (D1 * D2) ** 2, D1 // D2
    full, selected = [], []
    blocks = defaultdict(list)
    for r1 in range(D1):
        for r2 in range(D2):
            r = r1 * D2 + r2
            for s1 in range(D1):
                for s2 in range(D2):
                    s = s1 * D2 + s2
                    w1 = (r1 + s1) % D1
                    term = (r, s, s, w1 * D2 + r2, w1 * D2 + s2, r)
                    full.append(term)
                    if w1 < Jsize:
                        selected.append(term)
                        blocks[(r1, w1)].append(term)
    assert len(full) == K
    for ports in [(0, 1), (2, 3), (4, 5)]:
        assert len({tuple(t[p] for p in ports) for t in full}) == K
    N = len(selected)
    assert N * D2 == K

    # Each selected crossed block is a D2-by-D2 all-ones matrix. Hence
    # rho_L is flat on exactly chi=D1*|J| blocks, without diagonalization.
    seen_rows, seen_cols = set(), set()
    for block in blocks.values():
        edges = {((t[0], t[3], t[5]), (t[1], t[2], t[4])) for t in block}
        rows = {r for r, c in edges}
        cols = {c for r, c in edges}
        assert len(rows) == len(cols) == D2
        assert edges == {(r, c) for r in rows for c in cols}
        assert not (rows & seen_rows) and not (cols & seen_cols)
        seen_rows |= rows
        seen_cols |= cols
    chi = len(blocks)
    assert chi == D1 * D1 // D2
    assert Fraction(D2 * D2, N) == Fraction(1, chi)

    # A includes the full label, so W is diagonal and its rank can be
    # certified by counting support points and their equal multiplicity.
    counts_W = Counter((t[3], t[4]) for t in selected)
    assert len(counts_W) == D
    assert set(counts_W.values()) == {D1}
    assert Fraction(D1, N) == Fraction(1, D)
    for ports in [(0, 5), (1, 2)]:
        rest = tuple(p for p in range(6) if p not in ports)
        assert len({tuple(t[p] for p in rest) for t in selected}) == N
        counts = Counter(tuple(t[p] for p in ports) for t in selected)
        assert len(counts) == D
        assert set(counts.values()) == {D1}
    overlap_squared = Fraction(N, K)
    r = Fraction(chi, D * D)
    assert overlap_squared ** 3 == r
    return {
        "D1": D1, "D2": D2, "D": D, "K": K,
        "selected_label_count": N,
        "phi_rank_W": D,
        "phi_rank_U": D,
        "phi_rank_V": D,
        "phi_rank_L": chi,
        "phi_L_nonzero_eigenvalue": str(Fraction(1, chi)),
        "phi_W_nonzero_eigenvalue": str(Fraction(1, D)),
        "squared_overlap": str(overlap_squared),
        "chi_over_D_squared": str(r),
        "squared_overlap_cubed_equals_chi_over_D_squared": True,
        "exact_helper_overlap_bound_attained": True,
        "helper_network_realizability_asserted": False,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path(__file__).with_suffix(".json"))
    args = parser.parse_args()
    cases = [(2, 2, 0), (2, 2, 1), (2, 2, 2),
             (2, 3, 1), (3, 2, 1), (3, 2, 2),
             (2, 8, 1), (4, 4, 1), (4, 4, 2), (4, 4, 3)]
    rows = [certificate(*case) for case in cases]
    first_witness = rows[1]
    assert first_witness["purity_L"] == "5/32"
    assert first_witness["purity_W"] == "3/16"
    assert first_witness["D4_times_purity_L_times_purity_W_squared"] == "45/32"
    overlap_rows = [overlap_certificate(D1, D2)
                    for D1, D2 in [(2, 2), (4, 2), (4, 4), (8, 2), (32, 2)]]
    output = {
        "arithmetic": "integer and fractions.Fraction; floats only in entropy summaries",
        "status": "all exact structural and purity checks passed",
        "case_count": len(rows),
        "cases": rows,
        "sharp_helper_overlap_case_count": len(overlap_rows),
        "sharp_helper_overlap_cases": overlap_rows,
    }
    args.output.write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({"status": output["status"], "cases": len(rows),
                      "sharp_overlap_cases": len(overlap_rows),
                      "D4_purity_ratio": "45/32", "output": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()
