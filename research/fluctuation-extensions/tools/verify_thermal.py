#!/usr/bin/env python3
"""Offline reproducibility diagnostics for thermal information fluctuations.

Run ``python diagnostics/verify.py`` from the repository root, or run this
file by absolute path from any directory. The full report is JSON on stdout.
``--output PATH`` additionally saves that report to the explicitly supplied
path. No file is written without that option, and no network is used.

Dependencies: Python 3.10+, NumPy, SciPy, and mpmath. Every matrix check uses
the actual state and marginals. Numerical diagnostics are error checks, not
proof certificates. Canonical and ordinary moments are labeled separately.
"""

from __future__ import annotations

import argparse
import json
import platform
import sys
from time import perf_counter
from pathlib import Path

import mpmath as mp
import numpy as np
import scipy
from scipy.special import logsumexp

ENERGY_CONSERVING_SEED = 2026121401
CANONICAL_GIBBS_SEED = 2026121402


def spectral_groups(labels):
    return [np.flatnonzero(labels == k) for k in np.unique(labels)]


def charges(dims):
    return np.indices(dims).sum(axis=0).reshape(-1)


def partial_trace(rho, dims, keep):
    a = rho.reshape(dims + dims)
    remaining = list(range(len(dims)))
    for k in reversed(range(len(dims))):
        if k not in keep:
            pos = remaining.index(k)
            a = np.trace(a, axis1=pos, axis2=pos + len(remaining))
            remaining.pop(pos)
    d = int(np.prod([dims[k] for k in keep]))
    return a.reshape(d, d)


def block_log(rho, labels):
    out = np.zeros_like(rho, dtype=complex)
    for inds in spectral_groups(labels):
        vals, vecs = np.linalg.eigh(rho[np.ix_(inds, inds)])
        assert vals.min() > 0
        out[np.ix_(inds, inds)] = (vecs * np.log(vals)) @ vecs.conj().T
    return out


def thermal_block_state(H, labels):
    eigendata = []
    evals = []
    for inds in spectral_groups(labels):
        vals, vecs = np.linalg.eigh(H[np.ix_(inds, inds)])
        eigendata.append((inds, vals, vecs))
        evals.extend(vals)
    logZ = logsumexp(-np.asarray(evals))
    rho = np.zeros_like(H, dtype=complex)
    for inds, vals, vecs in eigendata:
        rho[np.ix_(inds, inds)] = (vecs * np.exp(-vals - logZ)) @ vecs.conj().T
    return rho, -H - logZ * np.eye(len(H))


def kappa(x):
    return 2.0 if x == 0 else x * x / (x + np.expm1(-x))


def moment_coefficient(t, x):
    return t + (np.expm1(t * x) - t * x) / (x + np.expm1(-x))


def compute_cmi(rho, log_rho, dims, labels):
    da, db, dc = dims
    rab = partial_trace(rho, dims, (0, 1))
    rbc = partial_trace(rho, dims, (1, 2))
    rb = partial_trace(rho, dims, (1,))
    lab = block_log(rab, charges((da, db)))
    lbc = block_log(rbc, charges((db, dc)))
    lb = block_log(rb, np.arange(db))
    logT = np.kron(lab, np.eye(dc)) + np.kron(np.eye(da), lbc)
    logT -= np.kron(np.eye(da), np.kron(lb, np.eye(dc)))
    K = log_rho - logT
    I = float(np.trace(rho @ K).real)
    Q = float(np.trace(rho @ K @ K).real)
    z = 0.0
    nI = nQ = mass = 0.0
    umin, umax = float("inf"), -float("inf")
    moments = {t: 0.0 for t in (0.3, 1.0, 2.0)}
    T = np.zeros_like(rho)
    for inds in spectral_groups(labels):
        lp, up = np.linalg.eigh(log_rho[np.ix_(inds, inds)])
        lt, ut = np.linalg.eigh(logT[np.ix_(inds, inds)])
        overlap = np.abs(up.conj().T @ ut) ** 2
        w = np.exp(lp)[:, None] * overlap
        u = lp[:, None] - lt[None, :]
        mass += np.sum(w)
        nI += np.sum(w * u)
        nQ += np.sum(w * u * u)
        # All within-sector eigenvalue differences obey the theorem, including
        # those with zero overlap; cross-sector atoms have zero weight.
        umin, umax = min(umin, np.min(u)), max(umax, np.max(u))
        for t in moments:
            moments[t] += np.sum(w * np.exp(t * u))
        z += np.exp(lt).sum()
        T[np.ix_(inds, inds)] = (ut * np.exp(lt)) @ ut.conj().T
    assert abs(mass - 1) < 1e-10
    assert abs(nI - I) < 1e-10 and abs(nQ - Q) < 1e-10
    return {"I": I, "Q": Q, "V": Q - I * I, "z": float(z),
            "U_min": float(umin), "U_max": float(umax),
            "moments": {str(t): float(moments[t]) for t in moments},
            "NS_identity_error": float(max(abs(nI - I), abs(nQ - Q))),
            "rho_T_commutator_norm": float(np.linalg.norm(rho @ T - T @ rho, 2))}


def random_energy_conserving_tests():
    rng = np.random.default_rng(ENERGY_CONSERVING_SEED)
    rows = []
    for dims in [(2, 2, 2), (2, 2, 3)]:
        lab = charges(dims)
        size = len(lab)
        for field in [0.0, 0.5, 3.0, 12.0]:
            for delta in [0.2, 1.0, 3.0]:
                for _ in range(5):
                    W = np.zeros((size, size), dtype=complex)
                    for inds in spectral_groups(lab):
                        z = rng.normal(size=(len(inds), len(inds)))
                        z = z + 1j * rng.normal(size=z.shape)
                        W[np.ix_(inds, inds)] = (z + z.conj().T) / 2
                    ev = np.linalg.eigvalsh(W)
                    W = delta * (W - ev[0] * np.eye(size)) / np.ptp(ev)
                    H0 = np.diag(field * lab)
                    assert np.linalg.norm(H0 @ W - W @ H0) < 1e-11
                    rho, lr = thermal_block_state(H0 + W, lab)
                    values = compute_cmi(rho, lr, dims, lab)
                    bound = kappa(2 * delta) * values["I"]
                    stronger = kappa(2 * delta) * (values["I"] + values["z"] - 1)
                    assert values["Q"] <= bound + 2e-10
                    assert values["Q"] <= stronger + 2e-10
                    assert values["U_min"] >= -2 * delta - 2e-10
                    assert values["U_max"] <= 2 * delta + 2e-10
                    assert values["z"] <= 1 + 1e-10
                    for t in (0.3, 1.0, 2.0):
                        pt = values["moments"][str(t)]
                        assert pt <= 1 + moment_coefficient(t, 2 * delta) * values["I"] + 2e-9
                    rows.append({"dimensions": dims, "local_field": field,
                                 "interaction_width": delta, **values,
                                 "Q_over_linear_bound": values["Q"] / bound if bound > 1e-12 else None})
    return {"cases": len(rows), "seed": ENERGY_CONSERVING_SEED,
            "scope": "Ordinary CMI moments under exact conservation of an additive product background; full quantum conditioning system.",
            "max_NS_identity_error": max(x["NS_identity_error"] for x in rows),
            "max_noncommuting_reference_norm": max(x["rho_T_commutator_norm"] for x in rows),
            "max_Q_over_bound": max(x["Q_over_linear_bound"] for x in rows if x["Q_over_linear_bound"] is not None),
            "examples": [rows[i] for i in [0, 14, 29, 59, 74, 104, 119]]}


def hermitian_log(matrix):
    values, vectors = np.linalg.eigh((matrix + matrix.conj().T) / 2)
    assert values.min() > 0
    return (vectors * np.log(values)) @ vectors.conj().T


def random_hermitian_with_width(rng, size, width):
    if width == 0:
        return np.zeros((size, size), dtype=complex)
    z = rng.normal(size=(size, size)) + 1j * rng.normal(size=(size, size))
    matrix = (z + z.conj().T) / 2
    values = np.linalg.eigvalsh(matrix)
    return width * (matrix - values[0] * np.eye(size)) / np.ptp(values)


def canonical_gibbs_matrix_tests():
    """Direct logarithmic-mean computation for arbitrary bipartite Gibbs states.

    The logarithmic mean gives the canonical quadratic form exactly in the
    state eigenbasis. Gauss-Legendre integration independently checks its
    defining integral. This is a finite sample, not a proof of the theorem.
    """
    rng = np.random.default_rng(CANONICAL_GIBBS_SEED)
    nodes, weights = np.polynomial.legendre.leggauss(40)
    nodes, weights = (nodes + 1) / 2, weights / 2
    rows = []
    for dims in [(2, 2), (2, 3), (3, 3)]:
        da, dc = dims
        size = da * dc
        for field in [0.0, 0.5, 3.0, 12.0]:
            for delta in [0.1, 1.0, 3.0]:
                for _ in range(4):
                    ha = random_hermitian_with_width(rng, da, field)
                    hc = random_hermitian_with_width(rng, dc, field)
                    h0 = np.kron(ha, np.eye(dc)) + np.kron(np.eye(da), hc)
                    interaction = random_hermitian_with_width(rng, size, delta)
                    h = h0 + interaction
                    energy, vectors = np.linalg.eigh(h)
                    logz = logsumexp(-energy)
                    logp = -energy - logz
                    p = np.exp(logp)
                    rho = (vectors * p) @ vectors.conj().T
                    log_rho = -h - logz * np.eye(size)
                    ra = partial_trace(rho, dims, (0,))
                    rc = partial_trace(rho, dims, (1,))
                    loga, logc = hermitian_log(ra), hermitian_log(rc)
                    log_sigma = np.kron(loga, np.eye(dc)) + np.kron(np.eye(da), logc)
                    K = log_rho - log_sigma
                    I = float(np.trace(rho @ K).real)
                    Q = float(np.trace(rho @ K @ K).real)
                    K_eigen = vectors.conj().T @ K @ vectors
                    squared = np.abs(K_eigen) ** 2
                    differences = logp[:, None] - logp[None, :]
                    midpoints = (logp[:, None] + logp[None, :]) / 2
                    sinhc = np.ones_like(differences)
                    offdiag = np.abs(differences) > 1e-8
                    half = differences[offdiag] / 2
                    sinhc[offdiag] = np.sinh(half) / half
                    sinhc[~offdiag] += differences[~offdiag] ** 2 / 24
                    logarithmic_means = np.exp(midpoints) * sinhc
                    canonical_second = float(np.sum(logarithmic_means * squared))
                    canonical_variance = canonical_second - I * I
                    quadrature = sum(
                        weight * np.sum(np.exp(s * logp[:, None] + (1 - s) * logp[None, :]) * squared)
                        for s, weight in zip(nodes, weights)
                    )
                    quadrature_error = abs(canonical_second - float(quadrature))
                    bound = kappa(2 * delta) * I
                    # Here E=log(rho)-log(tau)=-interaction-logZ+logZ0.
                    # Its interval endpoints also test the stronger Jensen step.
                    logz0 = logsumexp(-np.linalg.eigvalsh(h0))
                    weigs = np.linalg.eigvalsh(interaction)
                    lower = -weigs[-1] - logz + logz0
                    upper = -weigs[0] - logz + logz0
                    kmax = float(np.linalg.eigvalsh(K)[-1])
                    assert I >= -2e-10
                    assert lower <= 2e-10 and upper >= -2e-10
                    assert kmax <= upper - 2 * lower + 2e-9
                    assert kmax <= 2 * delta + 2e-9
                    assert canonical_second <= bound + 2e-9
                    assert canonical_variance >= -2e-10
                    assert canonical_second <= Q + 2e-9
                    assert quadrature_error < 2e-10
                    rows.append({
                        "dimensions": dims, "local_width_each": field,
                        "interaction_width": delta, "I": I,
                        "ordinary_second_moment": Q,
                        "ordinary_variance": Q - I * I,
                        "canonical_second_moment": canonical_second,
                        "canonical_variance": canonical_variance,
                        "canonical_second_over_linear_bound": canonical_second / bound if bound > 1e-12 else None,
                        "max_eigenvalue_information_operator": kmax,
                        "jensen_upper_bound": float(upper - 2 * lower),
                        "canonical_integral_error": quadrature_error,
                        "background_interaction_commutator_norm": float(np.linalg.norm(h0 @ interaction - interaction @ h0, 2)),
                    })
    ratios = [row["canonical_second_over_linear_bound"] for row in rows
              if row["canonical_second_over_linear_bound"] is not None]
    return {
        "cases": len(rows), "seed": CANONICAL_GIBBS_SEED,
        "scope": "Canonical bipartite mutual-information bound for arbitrary interactions; no commutation assumed. Does not assert a full quantum-CMI bound.",
        "max_canonical_second_over_bound": max(ratios),
        "max_canonical_integral_error": max(row["canonical_integral_error"] for row in rows),
        "max_background_interaction_commutator_norm": max(row["background_interaction_commutator_norm"] for row in rows),
        "examples": [rows[i] for i in [0, 47, 48, 95, 96, 143]],
    }


def entangled_exchange_example():
    E, g1, g2 = 1.0, 1.2, 0.4
    dims = (2, 1, 3)
    lab = charges(dims)
    H0 = np.diag(E * lab)
    W = np.zeros((6, 6))
    W[1, 3] = W[3, 1] = g1
    W[2, 4] = W[4, 2] = g2
    rho, lr = thermal_block_state(H0 + W, lab)
    values = compute_cmi(rho, lr, dims, lab)
    ra = partial_trace(rho, dims, (0,))
    rc = partial_trace(rho, dims, (2,))
    sigma = np.kron(ra, rc)
    comm = np.linalg.norm(rho @ sigma - sigma @ rho, 2)
    rho_pt = rho.reshape(2, 3, 2, 3).transpose(2, 1, 0, 3).reshape(6, 6)
    pt_min = np.linalg.eigvalsh(rho_pt).min()
    assert comm > 1e-5 and pt_min < -1e-5
    return {"parameters": {"E": E, "g1": g1, "g2": g2},
            "interaction_width": 2.4, "commutator_norm": float(comm),
            "partial_transpose_min_eigenvalue": float(pt_min),
            "linear_bound": kappa(4.8) * values["I"], **values}


def sharpness_examples():
    mp.mp.dps = 70
    rows = []
    for d in [mp.mpf("0.2"), mp.mpf("1"), mp.mpf("3")]:
        r = mp.exp(d)
        coefficient = (2 * d) ** 2 / (2 * d - 1 + mp.exp(-2 * d))
        for ki in [10, 1000, 1000000]:
            k = mp.mpf(ki)
            N = r * k * k + 2 * k + r
            a, c = k + r, r * k + 1
            ps = [r / N, 2 * k / N, r * k * k / N]
            us = [mp.log(r * N / (a * a)), mp.log(N / (a * c)), mp.log(r * N / (c * c))]
            I = sum(p * u for p, u in zip(ps, us))
            Q = sum(p * u * u for p, u in zip(ps, us))
            assert 0 < Q / I < coefficient
            rows.append({"physical_delta": float(d), "k": ki, "Q_over_I": float(Q / I),
                         "sharp_coefficient": float(coefficient)})
    return {"cases": len(rows), "examples": rows}


def small_commutator_counterexample():
    mp.mp.dps = 100
    rows = []
    for Li in [16, 64, 256, 1024, 4096, 16384]:
        L = mp.mpf(Li)
        g = mp.exp(-mp.sqrt(L))
        r = mp.sqrt(L * L + g * g)
        lam = g * g / (2 * r * (r + L))
        s = mp.exp(-r)
        lg = -2 * mp.log1p(s)
        le, lo = -2 * r + lg, -r + lg
        qg, qe, qo = mp.exp(lg), mp.exp(le), mp.exp(lo)
        p = (lam + (1 - lam) * s) / (1 + s)
        l0, l1 = mp.log1p(-p), mp.log(p)

        def h(x):
            return -x * mp.log(x) - (1 - x) * mp.log1p(-x)

        def f(q, lq, x):
            return q * (lq * lq - 4 * lq * ((1 - x) * l0 + x * l1)
                        + 4 * ((1 - x) * l0 * l0 + x * l1 * l1))

        I = 2 * h(p) - 2 * h(s / (1 + s))
        Q = f(qg, lg, lam) + f(qe, le, 1 - lam) + 2 * qo * (lo - l0 - l1) ** 2
        V = Q - I * I
        dg = lg - 2 * ((1 - lam) * l0 + lam * l1)
        de = le - 2 * (lam * l0 + (1 - lam) * l1)
        do = lo - l0 - l1
        diagonal_variance = qg * (dg - I) ** 2 + qe * (de - I) ** 2 + 2 * qo * (do - I) ** 2
        offdiagonal_variance = (qg + qe) * 4 * lam * (1 - lam) * (l0 - l1) ** 2
        # Exact logarithmic-mean weighting of the two changed eigenvectors.
        canonical_variance = diagonal_variance + mp.tanh(r) / r * offdiagonal_variance
        assert mp.almosteq(V, diagonal_variance + offdiagonal_variance, rel_eps=mp.mpf("1e-80"))
        assert 0 < canonical_variance <= V
        u = -mp.log(lam)
        assert I > 0 and V > 0
        rows.append({"L": Li, "interaction_norm": float(g),
                     "first_commutator_norm": float(2 * L * g),
                     "second_commutator_norm": float((2 * L) ** 2 * g),
                     "fourth_commutator_norm": float((2 * L) ** 4 * g),
                     "I": mp.nstr(I, 18), "V": mp.nstr(V, 18),
                     "ordinary_second_moment": mp.nstr(Q, 18),
                     "canonical_variance": mp.nstr(canonical_variance, 18),
                     "canonical_V_over_I": float(canonical_variance / I),
                     "offdiagonal_fraction_of_ordinary_variance": float(offdiagonal_variance / V),
                     "V_over_I": float(V / I),
                     "refined_prediction": float(2 * u - 2),
                     "prediction_error": float(V / I - (2 * u - 2)),
                     "log_imaginary_time_integral": float(-mp.sqrt(L) + mp.log(mp.expm1(L)) - mp.log(2 * L))})
    return {"cases": len(rows), "decimal_precision": 100,
            "scope": "Exact two-qubit formulas evaluated at high precision. Finite values illustrate the written asymptotic proof; they do not prove a uniform limit.",
            "examples": rows}


def separable_fixed_marginal_decomposition():
    """Check the explicit four-product-state decomposition, without PPT."""
    rows = []
    X = np.zeros((4, 4), dtype=complex)
    X[0, 3] = X[3, 0] = 1
    for B in [2.0, 4.0, 8.0, 16.0, 24.0]:
        p = 1 / (1 + np.exp(B / 2))
        local = np.diag([1 - p, p])
        tau = np.kron(local, local)
        b = p * (1 - p)
        omega = np.zeros((4, 4), dtype=complex)
        for j in range(4):
            psi = np.array([np.sqrt(1 - p), 1j ** j * np.sqrt(p)])
            product_vector = np.kron(psi, psi.conj())
            omega += np.outer(product_vector, product_vector.conj()) / 4
        phase_residual = float(np.linalg.norm(omega - (tau + b * X), 2))
        assert phase_residual < 1e-14
        for fraction in [0.1, 0.5, 0.9]:
            theta = fraction * b
            rho = tau + theta * X
            mixture = (1 - fraction) * tau + fraction * omega
            mixture_residual = float(np.linalg.norm(rho - mixture, 2))
            marginal_residual = max(
                np.linalg.norm(partial_trace(rho, (2, 2), (keep,)) - local, 2)
                for keep in (0, 1)
            )
            smallest_eigenvalue = float(np.linalg.eigvalsh(rho)[0])
            assert mixture_residual < 1e-14 and marginal_residual < 1e-14
            assert smallest_eigenvalue > 0
            rows.append({"B": B, "theta_over_b": fraction,
                         "phase_average_residual": phase_residual,
                         "mixture_residual": mixture_residual,
                         "fixed_marginal_residual": float(marginal_residual),
                         "smallest_eigenvalue": smallest_eigenvalue})
    return {
        "cases": len(rows),
        "scope": "Numerical check of an explicit separable decomposition proved by four-phase cancellation. Marginals are fixed as theta varies at each fixed B; they vary across B.",
        "max_phase_average_residual": max(row["phase_average_residual"] for row in rows),
        "max_mixture_residual": max(row["mixture_residual"] for row in rows),
        "max_fixed_marginal_residual": max(row["fixed_marginal_residual"] for row in rows),
        "examples": rows,
    }


def fixed_marginal_counterexample():
    # High precision is essential: theta=exp(-B^2) makes the information
    # much smaller than the unchanged diagonal probabilities.
    mp.mp.dps = 650
    rows = []
    for Bi in [2, 4, 8, 16, 24]:
        B = mp.mpf(Bi)
        p = 1 / (1 + mp.exp(B / 2))
        a, c = (1 - p) ** 2, p * p
        theta = mp.exp(-B * B)
        assert theta < mp.sqrt(a * c)
        d = a - c
        gap = mp.sqrt(d * d + 4 * theta * theta)
        shift = 2 * theta * theta / (gap + d)
        lp_delta = mp.log1p(shift / a)
        lm_delta = mp.log1p(-shift / c)
        lam_p, lam_m = a + shift, c - shift
        sin2 = 2 * theta * theta / (gap * (gap + d))
        sincos = theta / gap
        # K in the rho eigenbasis. The other two eigenvectors have K=0.
        kp = lp_delta + B * sin2
        km = lm_delta - B * sin2
        ko = B * sincos
        I = shift * B + lam_p * lp_delta + lam_m * lm_delta
        assert mp.almosteq(I, lam_p * kp + lam_m * km)
        diag_second = lam_p * kp * kp + lam_m * km * km
        Q = diag_second + (a + c) * ko * ko
        V = Q - I * I
        logarithmic_mean = gap / (B + lp_delta - lm_delta)
        Vcan = diag_second + 2 * logarithmic_mean * ko * ko - I * I
        assert I > 0 and Vcan > 0 and V > 0
        local_limit = B / mp.tanh(B / 2)
        if Bi >= 8:
            assert abs(V / I - local_limit) < mp.mpf("1e-40")
            assert abs(Vcan / I - 2) < mp.mpf("1e-40")
        # K in the original H0 eigenbasis for the commutator and
        # imaginary-time norm estimates.
        k00 = lp_delta * (1 - sin2) + (-B + lm_delta) * sin2
        k11 = (B + lp_delta) * sin2 + lm_delta * (1 - sin2)
        k01 = theta * (B + lp_delta - lm_delta) / gap
        eig_gap = mp.sqrt((kp - km) ** 2 + 4 * ko * ko)
        Wnorm = max(abs((kp + km + eig_gap) / 2), abs((kp + km - eig_gap) / 2))
        im_bounds = {
            str(T): mp.nstr(max(abs(k00), abs(k11)) + abs(k01) * mp.exp(T * B), 18)
            for T in (0.5, 1, 2, 3)
        }
        rows.append({"B": Bi, "theta": mp.nstr(theta, 18),
                     "I": mp.nstr(I, 18), "V": mp.nstr(V, 18),
                     "ordinary_second_moment": mp.nstr(Q, 18),
                     "canonical_second_moment": mp.nstr(Vcan + I * I, 18),
                     "canonical_variance": mp.nstr(Vcan, 18),
                     "V_over_I": float(V / I), "canonical_V_over_I": float(Vcan / I),
                     "fixed_B_local_limit": float(local_limit),
                     "operator_norm_W": mp.nstr(Wnorm, 18),
                     "first_commutator_norm": mp.nstr(B * abs(k01), 18),
                     "fourth_commutator_norm": mp.nstr(B ** 4 * abs(k01), 18),
                     "imaginary_time_supremum_upper_bounds": im_bounds})
    return {"cases": len(rows), "decimal_precision": 650,
            "note": "Explicit illustrative sequence; theorem uses a rigorous fixed-B diagonal choice. Marginals are fixed only within each fixed-B family. Every state is separable.",
            "examples": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--output", type=Path, help="Also write JSON to this explicit path; its parent directory must exist.")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without Python -O or PYTHONOPTIMIZE: the diagnostic assertions must be enabled.")
    started = perf_counter()
    result = {
        "status": "all finite diagnostics passed",
        "scope": "Offline numerical reproducibility diagnostics. These checks are not a proof certificate and do not claim formal verification of matrix theorems or asymptotic sequences.",
        "metadata": {
            "python": platform.python_version(),
            "numpy": np.__version__, "scipy": scipy.__version__,
            "mpmath": mp.__version__,
            "platform": platform.platform(),
            "rng_algorithm": "NumPy default_rng (PCG64)",
            "seeds": {"energy_conserving": ENERGY_CONSERVING_SEED,
                      "canonical_gibbs": CANONICAL_GIBBS_SEED},
            "arbitrary_precision_digits": {"sharpness": 70,
                                           "small_commutator": 100,
                                           "fixed_marginal": 650},
            "logarithm_convention": "natural logarithms (nats)",
        },
        "canonical_gibbs_matrix_tests": canonical_gibbs_matrix_tests(),
        "energy_conserving_matrix_tests": random_energy_conserving_tests(),
        "entangled_exchange_example": entangled_exchange_example(),
        "sharpness": sharpness_examples(),
        "small_commutator_counterexample": small_commutator_counterexample(),
        "separable_fixed_marginal_decomposition": separable_fixed_marginal_decomposition(),
        "fixed_marginal_counterexample": fixed_marginal_counterexample(),
    }
    result["metadata"]["elapsed_seconds"] = perf_counter() - started
    report = json.dumps(result, indent=2, allow_nan=False) + "\n"
    if args.output is not None:
        args.output.write_text(report, encoding="utf-8")
    sys.stdout.write(report)


if __name__ == "__main__":
    main()
