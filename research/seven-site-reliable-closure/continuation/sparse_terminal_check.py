"""Finite diagnostics for the written sparse-terminal proof; not a proof.

Construct a rank-feasible helper vector and a complete coherent terminal
instrument. Check actual and auxiliary normalization, support decomposition,
the dephased completeness identity, and output-row truncation separately.
Only NumPy and the standard library are required. No optimizer is used.
"""
from __future__ import annotations

import itertools
import json
from pathlib import Path

import numpy as np


def action(matrices, vector):
    a, b, c = matrices
    return np.einsum("ai,bj,ck,ijk->abc", a, b, c, vector, optimize=True)


def amplitude(vector):
    k = vector.shape[0]
    return sum(vector[i, i, i] for i in range(k)) / np.sqrt(k)


def degree(matrix):
    support = np.abs(matrix) > 1e-13
    return int(max(support.sum(axis=0).max(), support.sum(axis=1).max()))


def split_matchings(matrix):
    """For this constructed two-coordinate-block instrument, use its two colors."""
    m = matrix.shape[0]
    diagonal = np.diag(np.diag(matrix))
    off_diagonal = matrix - diagonal
    assert degree(diagonal) <= 1
    assert degree(off_diagonal) <= 1
    assert np.allclose(diagonal + off_diagonal, matrix)
    return diagonal, off_diagonal


def rank_at(vector, ports, d):
    order = list(ports) + [j for j in range(6) if j not in ports]
    matrix = vector.reshape((d,) * 6).transpose(order).reshape(d ** len(ports), -1)
    return int(np.count_nonzero(np.linalg.svd(matrix, compute_uv=False) > 1e-11))


def main():
    d, m, k, chi = 4, 16, 16, 2
    xi, ratio = m / k, chi / (d * d)
    phi = np.zeros((m, m, m), dtype=complex)
    # Latin(2), restricted to sum zero, tensored with split(2).
    for r1, r2, s1, s2 in itertools.product(range(2), repeat=4):
        w1 = (r1 + s1) % 2
        if w1:
            continue
        r, s = 2 * r1 + r2, 2 * s1 + s2
        a = d * r + s
        b = d * s + 2 * w1 + r2
        c = d * (2 * w1 + s2) + r
        phi[a, b, c] = 1 / np.sqrt(8)
    assert np.isclose(np.vdot(phi, phi).real, 1)
    ranks = {name: rank_at(phi, ports, d) for name, ports in
             {"U": (0, 5), "V": (1, 2), "W": (3, 4), "L": (0, 3, 5)}.items()}
    assert ranks == {"U": d, "V": d, "W": d, "L": chi}

    h2 = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)
    h = np.kron(np.eye(m // 2), h2)
    instruments = []
    for terminal in range(3):
        weights = 0.12 + 0.76 * ((np.arange(m) * (3 + 2 * terminal) + terminal) % 17) / 16
        phase = np.diag(np.exp(1j * np.arange(m) * (terminal + 1) / 11))
        local = [phase @ h @ np.diag(np.sqrt(v)) @ h
                 for v in (weights, 1 - weights)]
        assert np.allclose(sum(x.conj().T @ x for x in local), np.eye(m))
        assert all(degree(x) == 2 for x in local)
        for matrix in local:
            pieces = split_matchings(matrix)
            gram = matrix.conj().T @ matrix
            assert np.allclose(sum(x.conj().T @ x for x in pieces), np.diag(np.diag(gram)))
        instruments.append(local)

    records = []
    expanded_probability = 0.0
    expanded_fidelity = 0.0
    for outcomes in itertools.product(range(2), repeat=3):
        kraus = [instruments[t][outcomes[t]] for t in range(3)]
        local_u = [np.vdot(x, x).real / m for x in kraus]
        u = float(np.prod(local_u))
        gs = [x / np.sqrt(v) for x, v in zip(kraus, local_u)]
        psi = action(kraus, phi)
        p = float(np.vdot(psi, psi).real)
        assert np.allclose(psi, np.sqrt(u) * action(gs, phi))
        assert all(np.isclose(np.vdot(g, g).real, m) for g in gs)
        component_amplitudes = []
        for pieces in itertools.product(*(split_matchings(x) for x in kraus)):
            component = action(pieces, phi)
            expanded_probability += np.vdot(component, component).real
            component_amplitudes.append(amplitude(component))
        component_fidelity = sum(abs(a) ** 2 for a in component_amplitudes)
        expanded_fidelity += component_fidelity
        assert abs(amplitude(psi)) ** 2 <= 8 * component_fidelity + 1e-12
        records.append({"outcomes": list(outcomes), "u": u, "p": p,
                        "fidelity_contribution": float(abs(amplitude(psi)) ** 2),
                        "G": gs, "psi": psi, "S": 8})

    assert np.isclose(sum(row["u"] for row in records), 1)
    assert np.isclose(sum(row["p"] for row in records), 1)
    assert np.isclose(expanded_probability, 1)
    assert expanded_fidelity <= xi * ratio ** (1 / 12) + 1e-12
    fidelity = sum(row["fidelity_contribution"] for row in records)
    moment = sum(row["u"] * row["S"] ** 2 for row in records)
    helper_bound = np.sqrt(xi) * ratio ** (1 / 6)
    truncations = []
    for alpha in (0.25, 0.75, 1.0, 1.25, 2.0):
        discarded_square = retained_square = 0.0
        for row in records:
            masks = [np.linalg.norm(g, axis=1) <= alpha * np.sqrt(xi) for g in row["G"]]
            common = masks[0] & masks[1] & masks[2]
            lost_target_mass = 1 - common.mean()
            assert lost_target_mass <= 3 / alpha ** 2 + 1e-12
            retained = [g * mask[:, None] for g, mask in zip(row["G"], masks)]
            assert all(np.max(abs(g)) <= alpha * np.sqrt(xi) + 1e-12 for g in retained)
            for pieces in itertools.product(*(split_matchings(x) for x in retained)):
                normalized = [x / (alpha * np.sqrt(xi)) for x in pieces]
                assert all(np.linalg.norm(x, ord=2) <= 1 + 1e-12 for x in normalized)
                assert abs(amplitude(action(normalized, phi))) <= helper_bound + 1e-12
            retained_amplitude = np.sqrt(row["u"]) * amplitude(action(retained, phi))
            discarded_amplitude = amplitude(row["psi"]) - retained_amplitude
            assert abs(discarded_amplitude) ** 2 <= 3 * row["p"] / alpha ** 2 + 1e-12
            assert abs(retained_amplitude) <= np.sqrt(row["u"]) * alpha ** 3 * xi ** 2 * ratio ** (1 / 6) * row["S"] + 1e-12
            discarded_square += abs(discarded_amplitude) ** 2
            retained_square += abs(retained_amplitude) ** 2
        assert np.sqrt(discarded_square) <= np.sqrt(3) / alpha + 1e-12
        assert np.sqrt(retained_square) <= alpha ** 3 * xi ** 2 * ratio ** (1 / 6) * np.sqrt(moment) + 1e-12
        truncations.append({"alpha": alpha, "discarded_amplitude_norm": float(np.sqrt(discarded_square)),
                            "retained_amplitude_norm": float(np.sqrt(retained_square))})

    report = {"scope": "Finite diagnostics for the written sparse-terminal theorem; no numerical proof claim.",
              "helper_ranks": ranks, "complete_original_branches": len(records),
              "complete_expanded_branches": 64, "actual_probability_sum": sum(x["p"] for x in records),
              "auxiliary_probability_sum": sum(x["u"] for x in records),
              "expanded_probability_sum": float(expanded_probability), "fidelity": fidelity,
              "expanded_fidelity": float(expanded_fidelity), "Q": moment,
              "max_actual_auxiliary_difference": max(abs(x["p"] - x["u"]) for x in records),
              "truncations": truncations,
              "branches": [{k: v for k, v in row.items() if k not in {"G", "psi"}} for row in records]}
    target = Path(__file__).with_suffix(".json")
    target.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k not in {"branches", "truncations"}}, indent=2))


if __name__ == "__main__":
    main()
