#!/usr/bin/env python3
"""Reproducible quantum Gaussian and finite-sample classical calculations.

Gaussian outputs are asymptotic predictions under the companion pure-source
theorem. The binomial testing errors are finite-sample exact probabilities.
No numerical check here proves an unrestricted communication capacity.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.special import erf
from scipy.stats import binom, norm


def binary_entropy(p: float) -> float:
    return -p * math.log2(p) - (1 - p) * math.log2(1 - p)


def two_w_state() -> np.ndarray:
    # Register order A1,A2,B1,B2,C1,C2, grouping two qubits at A and B.
    psi = np.zeros((2,) * 6, dtype=complex)
    for i in range(3):
        for j in range(3):
            bits = [0] * 6
            bits[(0, 2, 4)[i]] = 1
            bits[(1, 3, 5)[j]] = 1
            psi[tuple(bits)] = 1 / 3
    return psi.reshape(4, 4, 2, 2)


def cut_vector(psi: np.ndarray, cut: tuple[int, ...]) -> tuple[float, np.ndarray]:
    rest = tuple(i for i in range(psi.ndim) if i not in cut)
    perm = cut + rest
    inverse = np.argsort(perm)
    shape = tuple(psi.shape[i] for i in perm)
    dcut = math.prod(psi.shape[i] for i in cut)
    flat = psi.transpose(perm).reshape(dcut, -1)
    rho = flat @ flat.conj().T
    eig, vec = np.linalg.eigh(rho)
    support = eig > 1e-13
    log_values = np.zeros_like(eig)
    log_values[support] = -np.log2(eig[support])
    mean = float(np.dot(eig, log_values))
    operator = (vec * log_values) @ vec.conj().T
    v = ((operator - mean * np.eye(dcut)) @ flat).reshape(shape)
    return mean, v.transpose(inverse).reshape(-1)


def two_w_probability(r: float) -> tuple[float, float]:
    v = 2 / 9

    def integrand(t: float) -> float:
        density = 2 / math.sqrt(math.pi) * math.exp(-t * t / 4) * erf(t / 2)
        return float(norm.sf((2 * r + math.sqrt(3 * v) * t) / math.sqrt(2 * v))) * density

    result, error = quad(integrand, 0, np.inf, epsabs=2e-12, epsrel=2e-12)
    return float(result), float(error)


def gaussian_shift(vector_error: float, cuts: int, failure_probability: float) -> float:
    if vector_error < 0 or cuts < 1 or not 0 < failure_probability < 1:
        raise ValueError("Require nonnegative vector error, at least one cut, and 0<alpha<1")
    return vector_error * math.sqrt(2 * math.log(2 * cuts / failure_probability))


def quantum_calculation() -> dict:
    psi = two_w_state()
    cuts = [(0,), (0, 2), (0, 3), (0, 2, 3)]
    values = [cut_vector(psi, cut) for cut in cuts]
    entropies = [x[0] for x in values]
    vectors = np.stack([x[1] for x in values])
    gram = vectors.conj() @ vectors.T
    v = 2 / 9
    expected = v * np.array([[2, .5, .5, -1], [.5, 2, -1, .5],
                             [.5, -1, 2, .5], [-1, .5, .5, 2]])
    assert np.max(np.abs(gram - expected)) < 2e-12
    assert np.max(np.abs(np.array(entropies) - 2 * binary_entropy(1 / 3))) < 2e-12
    assert np.linalg.matrix_rank(gram, tol=1e-10) == 3
    assert np.linalg.norm(vectors[0] + vectors[3] - vectors[1] - vectors[2]) < 2e-12
    p0, integration_error = two_w_probability(0)
    exact = math.asin(1 / 4) / math.pi
    assert abs(p0 - exact) < 3e-12
    rows = []
    for r in (-2., -1., -.5, 0., .5, 1.):
        prob, err = two_w_probability(r)
        rows.append({"r_bits_per_sqrt_copy": r, "joint_limit": prob,
                     "one_cut_limit": float(norm.sf(r / math.sqrt(2 * v))),
                     "quadrature_error_estimate": err})
    brackets = []
    for e in (.001, .01, .05):
        shift = gaussian_shift(e, 4, .01)
        brackets.append({"assumed_uniform_vector_error": e, "alpha": .01,
                         "threshold_shift": shift,
                         "probability_lower": max(0., two_w_probability(shift)[0] - .01),
                         "probability_upper": min(1., two_w_probability(-shift)[0] + .01)})
    return {"scope": "Asymptotic pure two-terminal helper theorem; no finite-n CLT error claimed",
            "entropy_bits": entropies[0], "covariance_bits_squared": gram.real.tolist(),
            "max_covariance_reconstruction_error": float(np.max(np.abs(gram - expected))),
            "rank": 3, "threshold_probability": p0, "analytic_threshold_probability": exact,
            "threshold_quadrature_error_estimate": integration_error,
            "profile": rows, "hypothetical_model_error_brackets": brackets}


def classical_calculation() -> dict:
    # P(00)=P(11)=exp(delta)/[2(1+exp(delta))], P(01)=P(10)=1/[2(1+exp(delta))].
    # Its conditional-product comparison is uniform; B is trivial.
    delta = .7
    prob_high = 1 / (1 + math.exp(-delta))
    u_high = math.log(2 * prob_high)
    u_low = math.log(2 * (1 - prob_high))
    information = prob_high * u_high + (1 - prob_high) * u_low
    variance = prob_high * (u_high - information)**2 + (1 - prob_high) * (u_low - information)**2
    m3 = prob_high * max(u_high, 0)**3 + (1 - prob_high) * max(u_low, 0)**3
    gamma = 2 * delta
    coefficient = gamma**2 / (gamma + math.expm1(-gamma))
    spectral_v = coefficient * information - information**2
    moment_v = 2 * information + math.sqrt(m3 * information) - information**2
    assert variance <= spectral_v and variance <= moment_v
    eta, zeta = .05, .01
    out = []
    for name, upper in (("actual_variance", variance), ("cross_ratio_bound", spectral_v),
                        ("third_moment_bound", moment_v)):
        n = math.ceil(max(4 * (1 - eta) * upper / (eta * information**2),
                          2 * math.log(1 / zeta) / information))
        k_min = math.ceil(n * (information / 2 - u_low) / delta)
        alpha = float(binom.cdf(k_min - 1, n, prob_high))
        beta = float(binom.sf(k_min - 1, n, .5))
        cantelli = upper / (upper + n * (information / 2)**2)
        markov = math.exp(-n * information / 2)
        assert alpha <= cantelli + 1e-12 <= eta + 1e-12
        assert beta <= markov + 1e-12 <= zeta + 1e-12
        out.append({"variance_input": name, "samples": n, "accept_if_equal_pairs_at_least": k_min,
                    "exact_false_rejection": alpha, "exact_false_acceptance": beta,
                    "cantelli_upper": cantelli, "likelihood_markov_upper": markov})
    return {"scope": "Finite-sample exact binomial verification for known classical distributions",
            "delta": delta, "mean_nats": information, "variance_nats_squared": variance,
            "positive_third_moment": m3, "cross_ratio_variance_bound": spectral_v,
            "third_moment_variance_bound": moment_v, "error_targets": [eta, zeta], "rows": out}


def main() -> None:
    results = {"quantum": quantum_calculation(), "classical": classical_calculation()}
    path = Path(__file__).resolve().parents[1] / "results" / "operational.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(results, indent=2) + "\n")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
