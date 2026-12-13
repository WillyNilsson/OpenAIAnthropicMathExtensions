"""Finite diagnostics for LARGE_SYSTEMS_AND_LOCAL_INTERACTIONS.md.

These are mathematical consistency tests, not proofs or global optimization.
Run with Python, NumPy, SciPy and mpmath. Writes results/large_systems.json.
"""

from __future__ import annotations

import json
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.special import logsumexp


def kappa(x: float) -> float:
    if abs(x) < 1e-5:
        return 2.0 + 2.0 * x / 3.0 + x * x / 18.0
    return x * x / (x + np.expm1(-x))


def logm_positive(a: np.ndarray) -> np.ndarray:
    e, u = np.linalg.eigh(a)
    assert e.min() > 0
    return (u * np.log(e)) @ u.conj().T


def marginal(rho: np.ndarray, dims: tuple[int, ...], keep: tuple[int, ...]) -> np.ndarray:
    arr = rho.reshape(dims + dims)
    remaining = list(range(len(dims)))
    for k in reversed(range(len(dims))):
        if k not in keep:
            pos = remaining.index(k)
            arr = np.trace(arr, axis1=pos, axis2=pos + len(remaining))
            remaining.pop(pos)
    d = int(np.prod([dims[k] for k in keep]))
    return arr.reshape(d, d)


def cmi(rho: np.ndarray, dims: tuple[int, int, int]) -> dict[str, float]:
    a, b, c = dims
    rab = marginal(rho, dims, (0, 1))
    rbc = marginal(rho, dims, (1, 2))
    rb = marginal(rho, dims, (1,))
    K = logm_positive(rho)
    K -= np.kron(logm_positive(rab), np.eye(c))
    K -= np.kron(np.eye(a), logm_positive(rbc))
    K += np.kron(np.eye(a), np.kron(logm_positive(rb), np.eye(c)))
    I = float(np.trace(rho @ K).real)
    Q = float(np.trace(rho @ K @ K).real)
    return {"I": I, "Q": Q, "V": Q - I * I}


def test_tensorization(rng: np.random.Generator) -> dict:
    rows = []
    for _ in range(5):
        z = rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8))
        rho = z @ z.conj().T + 2 * np.eye(8)
        rho /= np.trace(rho)
        first = cmi(rho, (2, 2, 2))
        product = np.kron(rho, rho).reshape((2,) * 12)
        # A1,B1,C1,A2,B2,C2 -> A1,A2,B1,B2,C1,C2, both row and column.
        order = [0, 3, 1, 4, 2, 5]
        product = product.transpose(order + [x + 6 for x in order]).reshape(64, 64)
        second = cmi(product, (4, 4, 4))
        eI = abs(second["I"] - 2 * first["I"])
        eV = abs(second["V"] - 2 * first["V"])
        eQ = abs(second["Q"] - 2 * first["Q"] - 2 * first["I"] ** 2)
        assert max(eI, eV, eQ) < 2e-10
        rows.append({"one_copy": first, "two_copy": second,
                     "max_identity_error": max(eI, eV, eQ)})
    return {"cases": len(rows), "max_error": max(r["max_identity_error"] for r in rows),
            "examples": rows}


def test_classical_interactions(rng: np.random.Generator) -> dict:
    maximum_fraction = 0.0
    minimum_background_independent_margin = float("inf")
    examples = []
    for scale in [0.0, 1.0, 10.0, 50.0]:
        for _ in range(20):
            hab = scale * rng.normal(size=(3, 2))
            hbc = scale * rng.normal(size=(2, 4))
            w = rng.uniform(-0.7, 0.7, size=(3, 2, 4))
            logp = -(hab[:, :, None] + hbc[None, :, :] + w)
            logp -= logsumexp(logp)
            pab = logsumexp(logp, axis=2)
            pbc = logsumexp(logp, axis=0)
            pb = logsumexp(logp, axis=(0, 2))
            U = logp + pb[None, :, None] - pab[:, :, None] - pbc[None, :, :]
            p = np.exp(logp)
            I = float(np.sum(p * U))
            Q = float(np.sum(p * U * U))
            gamma = 0.0
            for b in range(2):
                for a in range(3):
                    for ap in range(3):
                        for c in range(4):
                            for cp in range(4):
                                gamma = max(gamma, abs(w[a, b, c] + w[ap, b, cp]
                                                       - w[a, b, cp] - w[ap, b, c]))
            delta = max(float(np.ptp(w[:, b, :])) for b in range(2))
            assert gamma <= 2 * delta + 1e-12
            assert np.max(np.abs(U)) <= gamma + 1e-10
            margin = kappa(gamma) * I - Q
            assert margin >= -2e-12
            minimum_background_independent_margin = min(minimum_background_independent_margin, margin)
            if I > 1e-11:
                maximum_fraction = max(maximum_fraction, Q / (kappa(gamma) * I))
            if len(examples) < 2 or scale == 50 and len(examples) < 5:
                examples.append({"background_scale": scale, "full_log_condition_number":
                                 float(np.ptp(logp)), "interaction_delta": delta,
                                 "cross_ratio_gamma": gamma, "I": I, "Q": Q,
                                 "margin": margin})
    return {"cases": 80, "max_Q_over_bound": maximum_fraction,
            "minimum_margin": minimum_background_independent_margin, "examples": examples}


def sharpness() -> dict:
    mp.mp.dps = 70
    out = []
    for gamma in [mp.mpf("0.5"), mp.mpf("2"), mp.mpf("5")]:
        r = mp.exp(gamma / 2)
        optimum = gamma * gamma / (gamma - 1 + mp.exp(-gamma))
        for kint in [10, 1000, 1000000]:
            k = mp.mpf(kint)
            Z = r * k * k + 2 * k + r
            a, c = k + r, r * k + 1
            weights = [r / Z, 2 * k / Z, r * k * k / Z]
            logs = [mp.log(r * Z / (a * a)), mp.log(Z / (a * c)),
                    mp.log(r * Z / (c * c))]
            I = sum(w * u for w, u in zip(weights, logs))
            Q = sum(w * u * u for w, u in zip(weights, logs))
            assert 0 < Q / I < optimum
            out.append({"gamma": float(gamma), "k": kint, "Q_over_I": float(Q / I),
                        "optimal_coefficient": float(optimum)})
    return {"cases": len(out), "examples": out}


def binary_entropy(p: float) -> float:
    return float(-p * np.log(p) - (1 - p) * np.log1p(-p))


def test_quantum_mediation() -> dict:
    X = np.array([[0, 1], [1, 0]], dtype=float)
    Z = np.diag([1.0, -1.0])
    eye = np.eye(2)
    a, b = 1.0, 1.7
    r = np.hypot(a, b)
    H = a * np.kron(np.kron(X, X), eye) + b * np.kron(np.kron(eye, Z), Z)
    rows = []
    for beta in [0.02, 0.1, 0.5, 1.0]:
        t = np.tanh(beta * r)
        rho = (np.eye(8) - t * H / r) / 8
        values = cmi(rho, (2, 2, 2))
        theory = binary_entropy((1 + a * t / r) / 2)
        theory += binary_entropy((1 + b * t / r) / 2)
        theory -= binary_entropy((1 + t) / 2) + np.log(2)
        assert theory > 0
        assert abs(values["I"] - theory) < 2e-12
        leading = a * a * b * b * t ** 4 / (6 * r ** 4)
        rows.append({"beta": beta, **values, "entropy_formula": theory,
                     "leading_small_t": leading, "I_over_leading": theory / leading})
    return {"cases": len(rows), "examples": rows}


def test_quantum_fixed_interaction() -> dict:
    mp.mp.dps = 80
    rows = []
    for Lint in [2, 4, 8, 16, 32, 64, 128, 512, 2048]:
        L = mp.mpf(Lint)
        r = mp.sqrt(L * L + 1)
        lam = 1 / (2 * r * (r + L))  # stable form of (1-L/r)/2
        s = mp.exp(-r)
        logZ = 2 * mp.log1p(s)
        lg, le, lo = -logZ, -2 * r - logZ, -r - logZ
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
        assert I > 0 and Q > 0 and V > 0
        rows.append({"L": Lint, "beta_times_interaction_width": 2.0,
                     "I": float(I), "Q": float(Q), "V_over_I": float(V / I),
                     "asymptotic_2log_inverse_lambda": float(2 * mp.log(1 / lam)),
                     "V_over_I_divided_by_asymptotic":
                     float(V / I / (2 * mp.log(1 / lam)))})
        if Lint <= 16:
            # Compare the exact spectral formula with an independent 4x4 calculation.
            ground = np.array([mp.sqrt(1 - lam), 0, 0, -mp.sqrt(lam)], dtype=float)
            excited = np.array([mp.sqrt(lam), 0, 0, mp.sqrt(1 - lam)], dtype=float)
            rho = float(qg) * np.outer(ground, ground) + float(qe) * np.outer(excited, excited)
            rho[1, 1] += float(qo)
            rho[2, 2] += float(qo)
            H = np.diag([0.0, Lint, Lint, 2.0 * Lint])
            H[0, 3] = H[3, 0] = 1
            log_rho = -(H - (float(L - r)) * np.eye(4)) - float(logZ) * np.eye(4)
            d = np.diag([2 * float(l0), float(l0 + l1), float(l0 + l1), 2 * float(l1)])
            K = log_rho - d
            directI = np.trace(rho @ K)
            directQ = np.trace(rho @ K @ K)
            assert abs(float(I) - directI) < 1e-10
            assert abs(float(Q) - directQ) < 1e-10
    return {"cases": len(rows), "examples": rows}


def main() -> None:
    rng = np.random.default_rng(20261213)
    report = {
        "status": "finite numerical checks passed; analytic proofs are in the companion note",
        "tensorization": test_tensorization(rng),
        "classical_interaction_bound": test_classical_interactions(rng),
        "sharpness": sharpness(),
        "noncommuting_mediation": test_quantum_mediation(),
        "fixed_quantum_interaction": test_quantum_fixed_interaction(),
    }
    output = Path(__file__).resolve().parents[1] / "results" / "large_systems.json"
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: value["cases"] for key, value in report.items()
                      if isinstance(value, dict)}, indent=2))
    print("Tensorization maximum absolute error:", report["tensorization"]["max_error"])
    print("Fixed-interaction V/I range:",
          report["fixed_quantum_interaction"]["examples"][0]["V_over_I"],
          report["fixed_quantum_interaction"]["examples"][-1]["V_over_I"])


if __name__ == "__main__":
    main()
