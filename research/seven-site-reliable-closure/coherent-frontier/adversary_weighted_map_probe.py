#!/usr/bin/env python3
"""Bounded numerical probe of an optional weighted-map upper-bound candidate.

No numerical nonviolation is a proof.  The candidate is stronger than the
desired resolvent estimate and is separate from the exact no-go certificate.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import numpy as np

L = (0, 3, 5)
W = (3, 4)


def flatten(psi, keep):
    rest = tuple(j for j in range(6) if j not in keep)
    order = keep + rest
    return psi.transpose(order).reshape(psi.shape[0]**len(keep), -1), order


def unflatten(mat, D, order):
    return mat.reshape((D,)*6).transpose(np.argsort(order))


def haar(n, rng):
    q, r = np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))
    z = np.diag(r)
    return q * (z / np.abs(z)).conj()


def latin(D):
    a = np.eye(D*D, dtype=complex)
    b = np.zeros_like(a)
    c = np.zeros_like(a)
    for r in range(D):
        for s in range(D):
            i = r*D+s
            w = (r+s) % D
            b[s*D+w, i] = 1
            c[w*D+r, i] = 1
    return [a,b,c]


def bell(D):
    a = np.zeros((D*D,D*D), complex)
    for r in range(D):
        for s in range(D):
            for x in range(D):
                a[x*D+(x+r)%D, r*D+s] = np.exp(2j*np.pi*s*x/D)/np.sqrt(D)
    assert np.linalg.norm(a.conj().T@a-np.eye(D*D)) < 1e-12
    return a


def state(us, D):
    return np.einsum('ai,bi,ci->abc', *us, optimize=True).reshape((D,)*6)/D


def optimize_weighted(psi, starts, iterations, rng):
    D = psi.shape[0]
    yw, ow = flatten(psi, W)
    T = D * (yw @ yw.conj().T)
    vals, vecs = np.linalg.eigh(T)
    sqrtT = (vecs*np.sqrt(np.maximum(vals,0))) @ vecs.conj().T
    weighted = sqrtT @ yw
    rows = []
    best = None
    for start in range(starts):
        unitary = np.eye(D*D) if start == 0 else haar(D*D, rng)
        previous = -1
        for it in range(iterations):
            rotated = unflatten(unitary @ weighted, D, ow)
            xl, ol = flatten(rotated, L)
            u,s,vh = np.linalg.svd(xl, full_matrices=False)
            value = float(s[0])
            product = unflatten(np.outer(u[:,0], vh[0,:]), D, ol)
            zw, _ = flatten(product, W)
            left, _, right = np.linalg.svd(zw @ weighted.conj().T)
            unitary = left @ right
            if value-previous < 1e-12:
                break
            previous = value
        row = {"start":start,"iterations":it+1,
               "weighted_map_operator_norm":value,
               "candidate_rhs":float(1/np.sqrt(D)),
               "candidate_ratio":float(value*np.sqrt(D))}
        rows.append(row)
        if best is None or value > best[0]:
            best = (value,unitary.copy())
    return rows, best, float(np.linalg.norm(weighted)**2)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path(__file__).with_suffix('.json'))
    args = parser.parse_args()
    rng = np.random.default_rng(20261214031)
    cases = []
    for D in [2,4]:
        for name in ['canonical_A','bell_A','haar_A_1','haar_A_2']:
            us = latin(D)
            if name == 'bell_A':
                us[0] = bell(D)
            elif name.startswith('haar'):
                us[0] = haar(D*D,rng)
            rows, best, norm2 = optimize_weighted(state(us,D), 3, 80, rng)
            cases.append({"D":D,"family":"Latin B/C with "+name,
                          "weighted_state_squared_norm":norm2,
                          "starts":rows,
                          "best_candidate_ratio":best[0]*np.sqrt(D)})
            if best[0]*np.sqrt(D) > 1+1e-6:
                np.savez(args.output.with_name(f'adversary_weighted_map_witness_D{D}_{name}.npz'),
                         A=us[0],B=us[1],C=us[2],W_unitary=best[1])
    out = {"status":"finite numerical probe, not proof",
           "candidate":"||M[Q_W T^(1/2) Gamma]||inf <= sqrt(D/K)||Q_W||inf",
           "scope":"full K=D^2; Latin B/C and four choices of A per D",
           "cases":cases}
    args.output.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({"status":out['status'],
                      "best_ratios":[[c['D'],c['family'],c['best_candidate_ratio']] for c in cases],
                      "output":str(args.output)},indent=2))


if __name__ == '__main__':
    main()
