#!/usr/bin/env python3
"""Independent finite checks for the tensor-core proof, not an asymptotic proof.

The original repeatcheck.py tests one-site contractions. This checks two-site
blocks, including nonadjacent sites, by constructing the actual insertion maps.
It also builds the universal covariance from permutation matrices and checks
the pointwise matrix inequalities on genuinely complex inputs.
"""
import itertools
import json
import math
import sys
from pathlib import Path

import numpy as np

if sys.flags.optimize:
    raise SystemExit("Run with assertions enabled")


def tensor_power(a, n):
    out = np.ones((1, 1), dtype=complex)
    for _ in range(n):
        out = np.kron(out, a)
    return out


def psd_power(a, p):
    w, u = np.linalg.eigh((a + a.conj().T) / 2)
    if p < 0 and w.min() <= 0:
        raise ValueError("An inverse power requires positive definiteness")
    return (u * np.maximum(w, 0) ** p) @ u.conj().T


def density(rng, d):
    z = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    a = z @ z.conj().T
    return a / np.trace(a)


def covariance(d, k):
    dim = d**k
    tuples = list(itertools.product(range(d), repeat=k))
    index = {x: j for j, x in enumerate(tuples)}
    total = np.zeros((dim, dim))
    for p in itertools.permutations(range(k)):
        seen = set()
        cycles = 0
        for i in range(k):
            if i not in seen:
                cycles += 1
                j = i
                while j not in seen:
                    seen.add(j)
                    j = p[j]
        for col, x in enumerate(tuples):
            row = index[tuple(x[p[j]] for j in range(k))]
            total[row, col] += d**cycles
    c = math.comb(k + d*d - 1, d*d - 1)
    return total / (math.factorial(k) * c), c


def insertion(t, n, sites):
    """Map z to z_sites tensor t_complement, then group rows and ancillas."""
    d, r = t.shape
    k = len(sites)
    other = [j for j in range(n) if j not in sites]
    out = np.zeros((d**n, r**n, d**k * r**k), dtype=complex)
    for a in itertools.product(range(d), repeat=n):
        pa = np.ravel_multi_index(a, (d,) * n)
        za = np.ravel_multi_index(tuple(a[j] for j in sites), (d,) * k)
        for e in itertools.product(range(r), repeat=n):
            pe = np.ravel_multi_index(e, (r,) * n)
            ze = np.ravel_multi_index(tuple(e[j] for j in sites), (r,) * k)
            weight = np.prod([t[a[j], e[j]] for j in other])
            out[pa, pe, za * r**k + ze] = weight
    return out


def block_permutation(x, d, n, sites, others):
    order = list(sites) + list(others)
    axes = order + [n + j for j in order]
    z = x.reshape((d,) * (2*n)).transpose(axes)
    k = len(sites)
    return z.reshape(d**k, d**(n-k), d**k, d**(n-k))


def main():
    rng = np.random.default_rng(2026121401)
    summary = {"scope": "finite numerical audit only; does not certify Ramsey or limits"}
    smallest_slack = float("inf")
    largest_commutator = 0.0
    covariance_cases = 0
    for d, ks in [(2, range(1, 5)), (3, range(1, 4))]:
        for k in ks:
            D, C = covariance(d, k)
            assert abs(np.trace(D) - 1) < 1e-12
            assert np.linalg.norm(D - D.T) < 1e-12
            assert np.linalg.eigvalsh(D).min() > 0
            J = psd_power(D, -0.5)
            assert abs(np.trace(J @ D @ J @ D) - 1) < 1e-11
            for _ in range(24):
                sigma = density(rng, d)
                sk = tensor_power(sigma, k)
                sqrt_sk = tensor_power(psd_power(sigma, 0.5), k)
                slack1 = np.linalg.eigvalsh(C*D-sk).min()
                reverse = sqrt_sk-sk@J/math.sqrt(C)
                slack2 = np.linalg.eigvalsh((reverse+reverse.conj().T)/2).min()
                smallest_slack = min(smallest_slack, slack1, slack2)
                largest_commutator = max(largest_commutator, float(np.linalg.norm(D@sk-sk@D)))
                assert slack1 > -1e-11 and slack2 > -1e-11
                tau = density(rng, d)
                tk = tensor_power(tau, k)
                vv = J.ravel()
                value = np.vdot(vv, np.kron(sk, tk)@vv).real
                assert value <= C*C + 1e-10
                covariance_cases += 1
    summary["covariance"] = {"cases": covariance_cases,
        "smallest_observed_eigenvalue_slack": smallest_slack,
        "largest_commutator_norm": largest_commutator}

    max_error = 0.0
    contraction_cases = 0
    for d in (2, 3):
        for r in (1, 2):
            n, k = 4, 2
            D, _ = covariance(d, k)
            J = psd_power(D, -0.5)
            Jprime = np.kron(J, np.eye(r**k))
            for S in ((0, 1), (0, 2), (0, 3)):
                S2 = tuple(j for j in range(n) if j not in S)
                for _ in range(3):
                    t = rng.normal(size=(d, r)) + 1j*rng.normal(size=(d, r))
                    t /= np.linalg.norm(t)
                    O = t@t.conj().T
                    Ok = tensor_power(O, k)
                    G = rng.normal(size=(d**n, d**n)) + 1j*rng.normal(size=(d**n, d**n))
                    G /= np.linalg.norm(G)
                    X = G.conj().T@G
                    ES = insertion(t, n, S)
                    ES2 = insertion(t, n, S2)
                    VS = np.einsum('ab,bcq->acq', G, ES).reshape(d**n*r**n, -1)
                    VS2 = np.einsum('ab,bcq->acq', G, ES2).reshape(d**n*r**n, -1)
                    grouped = block_permutation(X, d, n, S, S2)
                    Z = np.einsum('da,abcd->bc', J, grouped)
                    crossed = np.trace(Ok@Z)
                    actual = np.trace(Jprime@VS.conj().T@VS2)
                    Zdiag = np.einsum('ca,abcd->bd', J, grouped)
                    diagonal = r**k*np.trace(Ok@Zdiag)
                    actualdiag = np.trace(Jprime@VS.conj().T@VS)
                    err = max(abs(actual-crossed), abs(actualdiag-diagonal))
                    max_error = max(max_error, float(err))
                    assert err < 2e-11
                    # Check the contraction norm by a marginal of vec(X).
                    W = grouped.transpose(0, 3, 1, 2).reshape(d**(2*k), -1)
                    rho = W@W.conj().T
                    norm_test = np.vdot(J.ravel(), rho@J.ravel()).real
                    assert abs(norm_test - np.linalg.norm(Z)**2) < 2e-11
                    contraction_cases += 1
    summary["two_site_gram"] = {"cases": contraction_cases, "max_absolute_error": max_error,
        "site_pairs": [[0, 1], [0, 2], [0, 3]], "local_dimensions": [2, 3], "ancilla_dimensions": [1, 2]}
    print(json.dumps(summary, indent=2))



if __name__ == '__main__':
    main()
