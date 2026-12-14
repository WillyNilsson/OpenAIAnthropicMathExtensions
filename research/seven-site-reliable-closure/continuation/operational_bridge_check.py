"""Finite diagnostics for OPERATIONAL_BRIDGE.md; NumPy only, no optimization."""

from __future__ import annotations

import json
from itertools import product
from pathlib import Path

import numpy as np


def entropy(probabilities):
    values = np.asarray(probabilities, dtype=float)
    values = values[values > 1e-14]
    return float(-np.sum(values * np.log2(values)))


def reduced_spectrum(vector, keep):
    keep = tuple(keep)
    rest = tuple(i for i in range(vector.ndim) if i not in keep)
    shape = int(np.prod([vector.shape[i] for i in keep]))
    matrix = vector.transpose(keep + rest).reshape(shape, -1)
    return np.linalg.svd(matrix, compute_uv=False) ** 2


def projector_diagnostic(d):
    swap = np.eye(d * d).reshape(d, d, d, d).transpose(1, 0, 2, 3)
    swap = swap.reshape(d * d, d * d)
    # Rows are Ar,As; columns Bs,Cr.  This is Phi(Ar,Cr) Phi(As,Bs).
    original = swap / d
    result = {"d": d, "branches": []}
    mean_A = 0.0
    mean_extra_L = 0.0
    for sign in [1, -1]:
        projector = (np.eye(d * d) + sign * swap) / 2
        raw = projector @ original
        probability = float(np.vdot(raw, raw).real)
        expected_probability = (d + sign) / (2 * d)
        vector = (raw / np.sqrt(probability)).reshape(d, d, d, d)
        A_spectrum = reduced_spectrum(vector, (0, 1))
        Bs_spectrum = reduced_spectrum(vector, (2,))
        Cr_spectrum = reduced_spectrum(vector, (3,))
        crossed_spectrum = np.sort(reduced_spectrum(vector, (0, 3)))[::-1]
        expected_spectrum = np.sort(
            [expected_probability]
            + [1 / (2 * d * (d + sign))] * (d * d - 1)
        )[::-1]
        expected_rank = d * (d + sign) // 2
        A_entropy = entropy(A_spectrum)
        extra_L = entropy(crossed_spectrum)
        mean_A += probability * A_entropy
        mean_extra_L += probability * extra_L
        checks = {
            "probability_error": abs(probability - expected_probability),
            "normalization_error": abs(float(np.vdot(vector, vector).real) - 1),
            "A_entropy_error": abs(A_entropy - np.log2(expected_rank)),
            "Bs_marginal_error": float(np.max(np.abs(Bs_spectrum - 1 / d))),
            "Cr_marginal_error": float(np.max(np.abs(Cr_spectrum - 1 / d))),
            "crossed_spectrum_error": float(np.max(np.abs(crossed_spectrum - expected_spectrum))),
        }
        assert max(checks.values()) < 2e-11, checks
        assert int(np.count_nonzero(crossed_spectrum > 1e-12)) == d * d
        result["branches"].append(
            {"sign": sign, "probability": probability, "A_rank": expected_rank,
             "A_entropy": A_entropy, "extra_crossed_entropy": extra_L, **checks}
        )
    p = (d + 1) / (2 * d)
    recipient_loss = 2 * np.log2(d) - mean_A
    expected_loss = entropy([p, 1 - p])
    expected_gain = expected_loss + (d * d - 1) / (2 * d * d) * np.log2(d * d - 1)
    assert abs(recipient_loss - expected_loss) < 2e-11
    assert abs(mean_extra_L - expected_gain) < 2e-11
    result.update(
        recipient_entropy_loss=recipient_loss,
        crossed_entropy_gain=mean_extra_L,
        gain_over_loss=mean_extra_L / recipient_loss,
    )
    return result


def random_unitary(d, rng):
    matrix = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    q, r = np.linalg.qr(matrix)
    phases = np.diag(r)
    return q * (phases / np.abs(phases)).conj()


def controlled_vector(d, labels, probabilities, a, u, v):
    vector = np.zeros((d,) * 6, dtype=complex)
    for i, (s, t) in enumerate(labels):
        term = np.einsum("ab,c,e->abce", a[:, i].reshape(d, d), u[s, :, t], v[t, :, s])
        vector[:, :, s, :, :, t] += np.sqrt(probabilities[i]) * term
    return vector


def weighted_diagnostic(d, labels, probabilities, a, u, v, description):
    vector = controlled_vector(d, labels, probabilities, a, u, v)
    norm_error = abs(float(np.vdot(vector, vector).real) - 1)
    assert norm_error < 2e-12
    S_L = entropy(reduced_spectrum(vector, (0, 3, 5)))
    S_W = entropy(reduced_spectrum(vector, (3, 4)))
    H = entropy(probabilities)
    slack = S_L + 2 * S_W - 3 * H + 2 * np.log2(d)
    assert slack > -2e-10, (d, labels, slack)
    return dict(d=d, K=len(labels), distribution=description,
                H=H, S_L=S_L, S_W=S_W, theorem_slack=slack,
                normalization_error=norm_error)


def weighted_examples():
    rng = np.random.default_rng(202612140731)
    results = []
    for d in [2, 3, 4]:
        all_labels = [(s, t) for s in range(d) for t in range(d)]
        for K in sorted(set([1, d, d * d - 1, d * d])):
            indices = rng.choice(d * d, K, replace=False)
            labels = [all_labels[i] for i in indices]
            a = random_unitary(d * d, rng)[:, :K]
            u = np.asarray([random_unitary(d, rng) for _ in range(d)])
            v = np.asarray([random_unitary(d, rng) for _ in range(d)])
            for name, probabilities in [
                ("uniform", np.ones(K) / K),
                ("nonuniform Dirichlet", rng.dirichlet(np.ones(K) * 0.7)),
            ]:
                results.append(weighted_diagnostic(d, labels, probabilities, a, u, v, name))

        # Exact smaller-target equality example: i -> |i,0>|i,0>|0,i>.
        labels = [(i, i) for i in range(d)]
        a = np.eye(d * d)[:, [i * d for i in range(d)]]
        u = np.zeros((d, d, d), dtype=complex)
        v = np.zeros((d, d, d), dtype=complex)
        for s in range(d):
            for t in range(d):
                u[s, (t - s) % d, t] = 1
                v[t, (s - t) % d, s] = 1
        result = weighted_diagnostic(d, labels, np.ones(d) / d, a, u, v, "smaller-target equality")
        assert abs(result["theorem_slack"]) < 2e-12
        results.append(result)

        for kind in ["Latin equality", "split equality"]:
            labels = all_labels
            a = np.eye(d * d)[:, [t * d + s for s, t in labels]]
            u = np.zeros((d, d, d), dtype=complex)
            v = np.zeros((d, d, d), dtype=complex)
            for s in range(d):
                for t in range(d):
                    u[s, ((s + t) % d if kind == "Latin equality" else t), t] = 1
                    v[t, ((s + t) % d if kind == "Latin equality" else s), s] = 1
            result = weighted_diagnostic(d, labels, np.ones(d * d) / (d * d), a, u, v, kind)
            assert abs(result["theorem_slack"]) < 2e-12
            results.append(result)
    return results


def one_controlled_examples():
    """Independent check with arbitrary, generally entangled C codewords."""
    rng = np.random.default_rng(202612140732)
    results = []
    for d in [2, 3, 4]:
        labels_all = [(s, t) for s in range(d) for t in range(d)]
        for K in sorted(set([d, d * d - 1, d * d])):
            labels = [labels_all[i] for i in rng.choice(d * d, K, replace=False)]
            probabilities = rng.dirichlet(np.ones(K) * 0.7)
            a = random_unitary(d * d, rng)[:, :K]
            c = random_unitary(d * d, rng)[:, :K]
            u = np.asarray([random_unitary(d, rng) for _ in range(d)])
            vector = np.zeros((d,) * 6, dtype=complex)
            e_A = 0.0
            for i, (s, t) in enumerate(labels):
                term = np.einsum("ab,c,ef->abcef", a[:, i].reshape(d, d),
                                 u[s, :, t], c[:, i].reshape(d, d))
                vector[:, :, s, :, :, :] += np.sqrt(probabilities[i]) * term
                e_A += probabilities[i] * entropy(np.linalg.svd(a[:, i].reshape(d, d), compute_uv=False) ** 2)
            S_L = entropy(reduced_spectrum(vector, (0, 3, 5)))
            S_W = entropy(reduced_spectrum(vector, (3, 4)))
            S_Bq = entropy(reduced_spectrum(vector, (3,)))
            S_Cp = entropy(reduced_spectrum(vector, (4,)))
            H = entropy(probabilities)
            strengthened_slack = S_L + 2 * S_W - H - S_Bq - S_Cp - e_A
            rate_slack = S_L + 2 * S_W - 3 * H + 2 * np.log2(d)
            assert strengthened_slack > -2e-10
            assert rate_slack > -2e-10
            results.append(dict(d=d, K=K, H=H, S_L=S_L, S_W=S_W, e_A=e_A,
                                strengthened_slack=strengthened_slack, rate_slack=rate_slack))
    return results


def complete_monomial_protocol(d):
    """Three complete two-outcome terminal instruments on a helper-made triangle.

    Each full terminal Kraus matrix is diagonal times a permutation.  All eight
    joint outcomes are retained, and both actual and auxiliary probabilities
    are evaluated separately.  This verifies the Holder transfer, not a rate
    improvement.
    """
    rng = np.random.default_rng(202612140800 + d)
    M = d * d
    K = M
    phi = np.zeros((M, M, M), dtype=complex)
    for r, s, t in product(range(d), repeat=3):
        phi[r * d + s, s * d + t, t * d + r] = d ** (-1.5)
    phi_ports = phi.reshape((d,) * 6)
    actual_chi = int(np.count_nonzero(reduced_spectrum(phi_ports, (0, 3, 5)) > 1e-12))
    actual_W_rank = int(np.count_nonzero(reduced_spectrum(phi_ports, (3, 4)) > 1e-12))
    assert actual_chi == d and actual_W_rank == 1
    ratio = actual_chi / (d * d)
    B = d * ratio ** (1 / 6)
    # For output label (r,s), use input A=(r,s), B=(s,r+s), C=(r+s,r).
    preimages = [[], [], []]
    for r, s in product(range(d), repeat=2):
        t = (r + s) % d
        preimages[0].append(r * d + s)
        preimages[1].append(s * d + t)
        preimages[2].append(t * d + r)
    operators = []
    for mapping in preimages:
        permutation = np.zeros((M, M), dtype=complex)
        permutation[np.arange(M), mapping] = 1
        weights = rng.uniform(0.1, 0.9, M)
        phases = np.exp(1j * rng.uniform(-np.pi, np.pi, M))
        operators.append([
            np.diag(np.sqrt(weights)) @ permutation,
            np.diag(phases * np.sqrt(1 - weights)) @ permutation,
        ])
        complete = sum(op.conj().T @ op for op in operators[-1])
        assert np.max(np.abs(complete - np.eye(M))) < 2e-12
    coefficients = np.abs(phi[tuple(np.asarray(x) for x in preimages)])
    assert np.sum(coefficients) <= B + 2e-12
    total_actual = 0.0
    total_auxiliary = 0.0
    total_fidelity = 0.0
    rows = []
    for outcome in product([0, 1], repeat=3):
        maps = [operators[T][outcome[T]] for T in range(3)]
        auxiliary_local = [float(np.vdot(op, op).real) / M for op in maps]
        u = float(np.prod(auxiliary_local))
        G = [maps[T] / np.sqrt(auxiliary_local[T]) for T in range(3)]
        psi = np.einsum("ia,jb,kc,abc->ijk", *maps, phi, optimize=True)
        p = float(np.vdot(psi, psi).real)
        diagonal = psi[np.arange(K), np.arange(K), np.arange(K)]
        fidelity = float(abs(np.sum(diagonal)) ** 2 / K)
        g = [np.abs(G[T][np.arange(K), preimages[T]]) for T in range(3)]
        z = coefficients * g[0] * g[1] * g[2]
        assert np.sum(z * z) <= p / u + 2e-11
        holder_lhs = float(np.sum(z))
        holder_rhs = float(np.sum(z * z) ** (3 / 8)
                           * np.sum(coefficients) ** (1 / 4)
                           * np.prod([np.sum(x * x) ** (1 / 8) for x in g]))
        branch_bound = u ** (1 / 4) * p ** (3 / 4) * ratio ** (1 / 12)
        assert holder_lhs <= holder_rhs + 2e-11
        assert fidelity <= branch_bound + 2e-11
        total_actual += p
        total_auxiliary += u
        total_fidelity += fidelity
        rows.append(dict(outcome=outcome, actual_probability=p, auxiliary_probability=u,
                         fidelity_contribution=fidelity, branch_bound=branch_bound,
                         holder_lhs=holder_lhs, holder_rhs=holder_rhs))
    assert abs(total_actual - 1) < 2e-11
    assert abs(total_auxiliary - 1) < 2e-11
    bound = ratio ** (1 / 12)
    assert total_fidelity <= bound + 2e-11
    return dict(d=d, K=K, helper_rank_L=actual_chi, helper_rank_W=actual_W_rank,
                sum_actual_probabilities=total_actual, sum_auxiliary_probabilities=total_auxiliary,
                unconditional_fidelity=total_fidelity, constant_one_bound=bound, branches=rows)


if __name__ == "__main__":
    data = {
        "status": "Finite diagnostics passed; analytic proofs are in OPERATIONAL_BRIDGE.md.",
        "projectors": [projector_diagnostic(d) for d in [2, 3, 4, 8, 16]],
        "weighted_controlled_examples": weighted_examples(),
        "weighted_one_controlled_examples": one_controlled_examples(),
        "complete_monomial_terminal_instruments": [complete_monomial_protocol(d) for d in [2, 3, 4]],
        "capacity_claim": "Unrestricted reliable GHZ capacity remains in [23/6, 4].",
    }
    destination = Path(__file__).with_suffix(".json")
    destination.write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps({
        "output": str(destination),
        "projector_dimensions": [row["d"] for row in data["projectors"]],
        "weighted_example_count": len(data["weighted_controlled_examples"]),
        "one_controlled_example_count": len(data["weighted_one_controlled_examples"]),
        "complete_monomial_instrument_count": len(data["complete_monomial_terminal_instruments"]),
        "minimum_weighted_slack": min(row["theorem_slack"] for row in data["weighted_controlled_examples"]),
        "d16_recipient_loss": data["projectors"][-1]["recipient_entropy_loss"],
        "d16_crossed_gain": data["projectors"][-1]["crossed_entropy_gain"],
    }, indent=2))
