#!/usr/bin/env python3
"""Independent finite checks for the operator ordering in Lemma 80.

This does not import the manuscript's diagnostics, and does not claim that
finite matrix checks prove the asymptotic lemma.  Exact integer group-algebra
coefficients are separated from floating-point noncommutative side traces.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np


OUT = Path(__file__).resolve().parent
SOURCE = Path('/workspace/scratch/72283e91a400/venue-prep/observation-ac6d56b/research/observation-thresholds/observation.tex')


def compose(a, b):
    return tuple(a[b[i]] for i in range(len(a)))


def inverse(a):
    return tuple(a.index(i) for i in range(len(a)))


def length(a):
    seen = set()
    cycles = 0
    for i in range(len(a)):
        if i not in seen:
            cycles += 1
            while i not in seen:
                seen.add(i)
                i = a[i]
    return len(a) - cycles


def mul(a, b):
    out = {}
    for x, cx in a.items():
        for y, cy in b.items():
            xy = compose(x, y)
            out[xy] = out.get(xy, 0) + cx * cy
    return {p: c for p, c in out.items() if c}


def add_to(a, b, scale=1):
    for p, c in b.items():
        a[p] = a.get(p, 0) + scale * c


def inverse_coefficients(r):
    perms = list(itertools.permutations(range(r)))
    w = [{p: 1 for p in perms if length(p) == k} for k in range(r)]
    inv = [{tuple(range(r)): 1}]
    for d in range(1, r):
        coefficient = {}
        for k in range(1, min(d, r - 1) + 1):
            add_to(coefficient, mul(w[k], inv[d-k]), -1)
        inv.append({p: c for p, c in coefficient.items() if c})
    return perms, w, inv


def permutation_matrix(p, d):
    r = len(p)
    n = d ** r
    u = np.zeros((n, n), dtype=complex)
    for j in range(n):
        digits = np.unravel_index(j, [d] * r)
        moved = [0] * r
        for i in range(r):
            moved[p[i]] = digits[i]
        u[np.ravel_multi_index(tuple(moved), [d] * r), j] = 1
    return u


def kron_power(a, r):
    out = np.ones((1, 1), dtype=complex)
    for _ in range(r):
        out = np.kron(out, a)
    return out


def trace_f(a, r):
    rows = list(range(2*r))
    cols = list(range(2*r, 4*r))
    for f in range(1, 2*r, 2):
        cols[f] = rows[f]
    remaining = rows[::2] + cols[::2]
    return np.einsum(a.reshape([2] * (4*r)), rows + cols, remaining).reshape(2**r, 2**r)


def lift_e(t, r):
    a = np.kron(t, np.eye(2**r))
    row_order = [x for i in range(r) for x in (i, r+i)]
    return a.reshape([2] * (4*r)).transpose(row_order + [2*r+x for x in row_order]).reshape(4**r, 4**r)


def choi_state(seed):
    rng = np.random.default_rng(seed)
    phi = np.array([1, 0, 0, 1], dtype=complex) / np.sqrt(2)
    out = np.zeros((4, 4), dtype=complex)
    for weight in [0.43, 0.27, 0.19, 0.11]:
        z = rng.normal(size=(2, 2)) + 1j*rng.normal(size=(2, 2))
        q, _ = np.linalg.qr(z)
        psi = np.kron(np.eye(2), q) @ phi
        out += weight * np.outer(psi, psi.conj())
    return out


def as_complex(z):
    return {'real': float(z.real), 'imag': float(z.imag)}


def main():
    exact = []
    for r in range(2, 6):
        perms, w, inv = inverse_coefficients(r)
        gamma = tuple(list(range(1, r)) + [0])
        result = {}
        for d in range(r):
            add_to(result, mul(inv[d], w[r-1-d]))
        assert all(c == 0 for c in result.values())
        singleton = sum(c for d in range(r) for beta, c in inv[d].items()
                        if length(inverse(compose(gamma, beta))) == r-1-d)
        adjoint = sum(c for d in range(r) for beta, c in inv[d].items()
                      if length(inverse(compose(beta, inverse(gamma)))) == r-1-d)
        assert singleton == adjoint == 0
        exact.append({'r': r, 'permutations': math.factorial(r),
                      'coefficient_degree': r-1, 'inverse_product_nonzero_coefficients': 0,
                      'singleton_integer_coefficient': singleton,
                      'adjoint_singleton_integer_coefficient': adjoint})

    R, R2 = choi_state(80), choi_state(81)
    assert np.linalg.norm(trace_f(R, 1)-np.eye(2)/2) < 1e-12
    assert np.linalg.eigvalsh(R).min() > 0
    cases = []
    for r in [2, 3]:
        perms, w, inv = inverse_coefficients(r)
        gamma = tuple(list(range(1, r)) + [0])
        matrices = {p: permutation_matrix(p, 4) for p in perms}
        U = matrices[gamma]
        Rr = kron_power(R, r)
        T = trace_f(U @ Rr, r) * (2**r)
        T2 = trace_f(U @ kron_power(R2, r), r) * (2**r)
        A = lift_e(T, r)
        v = np.trace(T.conj().T @ T) / (2**r)
        scalar = np.trace(A @ matrices[inverse(gamma)] @ Rr)
        scalar_star = np.trace(A.conj().T @ U @ Rr)
        values = {}
        values_star = {}
        for beta in perms:
            pi = compose(gamma, beta)
            side = A @ matrices[beta] @ matrices[inverse(pi)]
            values[beta] = np.trace(side @ Rr)
            pi_star = compose(beta, inverse(gamma))
            side_star = matrices[beta] @ A.conj().T @ matrices[inverse(pi_star)]
            values_star[beta] = np.trace(side_star @ Rr)
        error = max(abs(z-scalar) for z in values.values())
        error_star = max(abs(z-scalar_star) for z in values_star.values())
        cancellation = sum(c*values[beta] for d in range(r) for beta,c in inv[d].items()
                           if length(inverse(compose(gamma,beta))) == r-1-d)
        cancellation_star = sum(c*values_star[beta] for d in range(r) for beta,c in inv[d].items()
                                if length(inverse(compose(beta,inverse(gamma)))) == r-1-d)
        forward_pair = np.trace(A.conj().T @ A @ Rr)
        reverse_pair = np.trace(A @ A.conj().T @ Rr)
        assert max(error, error_star, abs(cancellation), abs(cancellation_star),
                   abs(scalar-v), abs(forward_pair-v), abs(reverse_pair-v)) < 1e-10
        side_commutator = np.linalg.norm(A @ Rr-Rr @ A)
        permutation_commutator = max(np.linalg.norm(A @ matrices[p]-matrices[p] @ A) for p in perms)
        cross_commutator = np.linalg.norm(T @ T2-T2 @ T)
        assert side_commutator > 1e-6
        if r == 3:
            assert permutation_commutator > 1e-6
        cases.append({'r': r, 'side_dimension_E': 2, 'purifying_dimension_F': 2,
                      'flat_side_marginal_error': float(np.linalg.norm(trace_f(R,1)-np.eye(2)/2)),
                      'source_R_smallest_eigenvalue': float(np.linalg.eigvalsh(R).min()),
                      'norm_commutator_score_R_tensor': float(side_commutator),
                      'max_norm_commutator_score_side_permutation': float(permutation_commutator),
                      'norm_commutator_two_source_scores': float(cross_commutator),
                      'singleton_word_independence_max_error': float(error),
                      'adjoint_word_independence_max_error': float(error_star),
                      'singleton_cancellation': as_complex(cancellation),
                      'adjoint_singleton_cancellation': as_complex(cancellation_star),
                      'variance_v': as_complex(v),
                      'mean_factor_error': float(abs(scalar-v)),
                      'forward_pair_covariance_error': float(abs(forward_pair-v)),
                      'reverse_pair_covariance_error': float(abs(reverse_pair-v))})

    result = {'source_commit': 'ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3',
              'source_tex_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
              'evidence_category': 'Independent exact finite group algebra and floating-point matrix diagnostics; mathematical derivation is in audit.md.',
              'exact_integer_checks': exact, 'noncommutative_matrix_checks': cases,
              'all_checks_passed': True,
              'limitations': ['Finite tests are not proof of the asymptotic lemma.',
                              'No manuscript code imported; no Lean verification claimed.']}
    (OUT/'independent-checks.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
