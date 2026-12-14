"""Finite diagnostics for the memory proof; not an asymptotic proof.

Run with Python, NumPy and SciPy.  The channel integral is approximated by
positive quadrature weights.  Exact algebraic identities are tested separately
from the numerical Golden--Thompson comparison.  No optimizer is assumed.
"""
import json
import sys
import numpy as np
from scipy.linalg import expm
from numpy.polynomial.legendre import leggauss

if sys.flags.optimize:
    raise SystemExit("Run with assertions enabled")

rng = np.random.default_rng(20261214)


def spectral(a, fn):
    w, v = np.linalg.eigh((a + a.conj().T) / 2)
    assert w.min() > 0
    return (v * fn(w)) @ v.conj().T


def mpow(a, z):
    return spectral(a, lambda w: np.exp(z * np.log(w)))


def mlog(a):
    return spectral(a, np.log)


def ptr(a, dims, keep):
    out = a.reshape(tuple(dims) * 2)
    remaining = list(range(len(dims)))
    for i in reversed(range(len(dims))):
        if i not in keep:
            pos = remaining.index(i)
            out = np.trace(out, axis1=pos, axis2=pos + len(remaining))
            remaining.pop(pos)
    d = int(np.prod([dims[i] for i in keep]))
    return out.reshape(d, d)


def state(d):
    g = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    a = g @ g.conj().T + 0.7 * d * np.eye(d)
    return a / np.trace(a)


errors = dict(trace_preservation=0.0, four_factor_identity=0.0,
              resolvent=0.0, logarithm_identity=0.0,
              entropy_identity=0.0, adjoint_identity=0.0)
min_gt_gap = float("inf")
max_commutator = 0.0
nodes, weights = leggauss(240)
nodes = 14 * nodes
weights = 14 * weights * np.pi / (2 * (np.cosh(np.pi * nodes) + 1))
quadrature_mass_error = abs(float(weights.sum()) - 1)
assert quadrature_mass_error < 2e-12

for case in range(24):
    # Order: A, B, A', B'.  Each dimension is two.
    theta = state(16)
    rho = ptr(theta, [2] * 4, [0, 1])
    tau = ptr(theta, [2] * 4, [2, 3])
    sa = ptr(theta, [2] * 4, [0, 2])
    sb = ptr(theta, [2] * 4, [1, 3])
    S = np.kron(sa, sb).reshape([2] * 8)
    S = S.transpose(0, 2, 1, 3, 4, 6, 5, 7).reshape(16, 16)
    T = ptr(S, [4, 4], [1])
    Y = 4 * state(4) + 0.1 * np.eye(4)
    eye = np.eye(4)
    ks = []
    for u in nodes:
        a = (1 + 1j * u) / 2
        K = mpow(S, a) @ np.kron(eye, mpow(T, -a))
        ks.append(K)
        tp = ptr(K.conj().T @ K, [4, 4], [1])
        errors['trace_preservation'] = max(errors['trace_preservation'],
                                          float(np.linalg.norm(tp - eye)))

    def recover(x):
        return sum(w * (K @ np.kron(eye, x) @ K.conj().T)
                   for w, K in zip(weights, ks))

    def adjoint(o):
        return sum(w * ptr(K.conj().T @ o @ K, [4, 4], [1])
                   for w, K in zip(weights, ks))

    def L(z):
        return adjoint(np.kron(Y, z))

    basis = np.eye(16).reshape(16, 4, 4)
    superop = np.stack([L(e).ravel() for e in basis], axis=1)
    t = 1.25 * np.linalg.eigvalsh(Y)[-1]
    Z = np.linalg.solve(np.eye(16) - superop / t, eye.ravel()).reshape(4, 4)
    Z = (Z + Z.conj().T) / 2
    errors['resolvent'] = max(errors['resolvent'],
                             float(np.linalg.norm(L(Z) - t * (Z - eye))))
    assert np.linalg.eigvalsh(Z).min() >= 1 - 1e-10
    zvals, v = np.linalg.eigh(Z)
    # Generic samples have simple spectrum. No degenerate pinching is inferred.
    assert np.min(np.diff(zvals)) > 1e-8
    tau_pinched = (v * np.diag(v.conj().T @ tau @ v).real) @ v.conj().T
    X = np.linalg.solve(Z, tau_pinched)
    X = (X + X.conj().T) / 2
    max_commutator = max(max_commutator, float(np.linalg.norm(Z @ tau - tau @ Z)))
    errors['logarithm_identity'] = max(errors['logarithm_identity'],
        float(np.linalg.norm(mlog(X) + mlog(Z) - mlog(tau_pinched))))
    assert abs(np.trace(X @ Z) - 1) < 1e-10
    A = np.kron(Y, Z)
    H = mlog(A) + mlog(S) - np.kron(eye, mlog(T)) + np.kron(eye, mlog(X))
    rhs = np.trace(A @ recover(X)).real
    adj = np.trace(X @ L(Z)).real
    errors['adjoint_identity'] = max(errors['adjoint_identity'], abs(rhs - adj))
    assert rhs <= t + 1e-10
    gt_gap = rhs - np.trace(expm(H)).real
    min_gt_gap = min(min_gt_gap, float(gt_gap))
    assert gt_gap >= -1e-10
    info = np.trace(theta @ (mlog(theta) - mlog(S))).real
    info -= np.trace(tau @ (mlog(tau) - mlog(T))).real
    pinch_cost = np.trace(tau @ (mlog(tau) - mlog(tau_pinched))).real
    lhs_identity = np.trace(theta @ (H - mlog(theta))).real
    rhs_identity = np.trace(rho @ mlog(Y)).real - info - pinch_cost
    errors['entropy_identity'] = max(errors['entropy_identity'], abs(lhs_identity - rhs_identity))
    assert -1e-10 <= pinch_cost <= np.log(4) + 1e-10
    # Verify the exact four-factor integrand at five nonzero rotation times.
    for u in [-2.7, -0.3, 0.0, 0.8, 3.1]:
        a = (1 + 1j * u) / 2
        product = mpow(A, a) @ mpow(S, a) @ np.kron(eye, mpow(T, -a) @ mpow(X, a))
        normsq = np.vdot(product, product).real
        K = mpow(S, a) @ np.kron(eye, mpow(T, -a))
        traceform = np.trace(A @ K @ np.kron(eye, X) @ K.conj().T).real
        errors['four_factor_identity'] = max(errors['four_factor_identity'], abs(normsq - traceform))

assert max(errors.values()) < 2e-9
assert max_commutator > 1e-4
print(json.dumps(dict(cases=24, four_factor_cases=120,
    quadrature_nodes=240, quadrature_mass_error=quadrature_mass_error,
    max_errors=errors, smallest_numerical_GT_gap=min_gt_gap,
    largest_memory_commutator=max_commutator,
    status="Finite numerical diagnostics passed; no asymptotic or kernel certificate"), indent=2))
