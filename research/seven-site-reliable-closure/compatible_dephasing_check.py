#!/usr/bin/env python3
"""Focused checks of the compatible Fourier-dephasing multiplier theorem.

No network access or implicit writes. JSON is printed to stdout; --output
optionally writes the same report. This is not a capacity computation.
"""

from __future__ import annotations

import argparse
import json
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
from pathlib import Path
from time import perf_counter

import numpy as np


SEED = 2026121404


def singleton_closure(radius: int):
    last_group = [-1]
    depths = [0]
    triples = [[], [], []]
    frontier = [0]
    for level in range(1, radius + 1):
        following = []
        for parent in frontier:
            for group in range(3):
                if last_group[parent] == group:
                    continue
                child = len(depths)
                depths.extend((level, level))
                last_group.extend((group, group))
                following.extend((child, child + 1))
                triples[group].append((parent, child, child + 1))
        frontier = following
    dimension = 4 ** (radius + 1)
    partitions = []
    for group in range(3):
        used = {vertex for triple in triples[group] for vertex in triple}
        partitions.append(triples[group] + [(vertex,) for vertex in range(dimension) if vertex not in used])
    return np.asarray(depths), partitions, dimension


def block_average(vector, partition):
    result = np.empty_like(vector)
    for block in partition:
        result[list(block)] = np.mean(vector[list(block)])
    return result


def averaged_matrix(partition, dimension):
    result = np.zeros((dimension, dimension))
    for block in partition:
        result[np.ix_(block, block)] = 1 / len(block)
    return result


def fourier_projectors(partition, dimension):
    result = []
    for block in partition:
        for frequency in range(len(block)):
            vector = np.zeros(dimension, complex)
            for position, row in enumerate(block):
                vector[row] = np.exp(2j * np.pi * position * frequency / len(block)) / np.sqrt(len(block))
            result.append(np.outer(vector, vector.conj()))
    return result


def radial_checks():
    rows = []
    z = -4 ** (-1 / 4)
    epsilon = (4 ** (1 / 4) + 4 ** (3 / 4) - 4) / 9
    b = 4 ** (-1 / 3)
    a = 1 / (4 * b)
    coefficient = (4 * b + 1) / (3 * (2 * b + 1))
    strong_epsilon = (4 ** (1 / 3) + 4 ** (2 / 3) - 4) / 9
    for cutoff in range(1, 5):
        depths, partitions, dimension = singleton_closure(cutoff + 1)
        selected = np.flatnonzero(depths <= cutoff)
        f = np.zeros(dimension)
        f[selected] = z ** depths[selected]
        residual = sum(block_average(f, partition) for partition in partitions) / 3 + epsilon * f
        fourth_moment = float(np.sum(abs(residual) ** 4))
        assert abs(fourth_moment - 103 / 6561) < 1e-12
        h = np.zeros(dimension)
        h[selected] = coefficient * (-b) ** depths[selected] + (1 - coefficient) * (-a) ** depths[selected]
        strong_residual = sum(block_average(h, partition) for partition in partitions) / 3 + strong_epsilon * h
        interior = np.flatnonzero(depths < cutoff)
        interior_error = float(np.max(abs(strong_residual[interior])))
        assert interior_error < 2e-15
        weights = np.array((dimension + 2, dimension - 1, dimension - 1)) / (3 * dimension)
        weighted_residual = sum(weight * block_average(h, partition) for weight, partition in zip(weights, partitions)) + strong_epsilon * h
        lower_bound = float((np.sum(abs(h) ** 4) / np.sum(abs(weighted_residual) ** 4)) ** 0.25)
        rows.append({"R": cutoff, "D": dimension, "residual_fourth_moment": fourth_moment,
                     "exact_fourth_moment": "103/6561", "strong_interior_residual": interior_error,
                     "weighted_arbitrary_input_resolvent_lower_bound": lower_bound})
    return rows


def compatible_quantum_checks():
    _, partitions, dimension = singleton_closure(1)
    assert dimension == 16
    for j in range(3):
        for k in range(j):
            assert max(len(set(a).intersection(b)) for a in partitions[j] for b in partitions[k]) <= 1
    counts = ((dimension + 2) // 3, (dimension - 1) // 3, (dimension - 1) // 3)
    weights = np.asarray(counts) / dimension
    projectors = [fourier_projectors(partition, dimension) for partition in partitions]
    diagonal_maps = [averaged_matrix(partition, dimension) for partition in partitions]
    diagonal_map = sum(w * t for w, t in zip(weights, diagonal_maps))
    full_map = sum(w * sum(np.kron(p.T, p) for p in basis) for w, basis in zip(weights, projectors))
    ev, basis = np.linalg.eigh(full_map)
    tev, tbasis = np.linalg.eigh(diagonal_map)
    assert ev.min() > -1e-13 and ev.max() < 1 + 1e-13
    ev = np.maximum(ev, 0)
    tev = np.maximum(tev, 0)
    rng = np.random.default_rng(SEED)
    raw = rng.normal(size=(dimension ** 2, dimension ** 2)) + 1j * rng.normal(size=(dimension ** 2, dimension ** 2))
    avecs, _ = np.linalg.qr(raw)
    a_orthogonality_error = float(np.linalg.norm(avecs.conj().T @ avecs - np.eye(dimension ** 2)))
    assert a_orthogonality_error < 1e-12
    types = [j for j, count in enumerate(counts) for _ in range(count)]
    selected_columns = (0, counts[0], counts[0] + counts[1])
    rows = []
    maximum_residual = 0.0
    maximum_block_norm = 0.0
    for label, hfun in [("epsilon_0.3", lambda t: t / (t + .3)),
                        ("epsilon_0.03", lambda t: t / (t + .03)),
                        ("epsilon_0.003", lambda t: t / (t + .003)),
                        ("spectral_phase", lambda t: np.exp(7.3j * t))]:
        hfull = (basis * hfun(ev)) @ basis.conj().T
        hdiag = (tbasis * hfun(tev)) @ tbasis.conj().T
        for y in selected_columns:
            j = types[y]
            original = np.zeros((dimension ** 2, dimension ** 2), complex)
            filtered = np.zeros_like(original)
            diagonal_part = np.zeros_like(original)
            block_identity_residual = 0.0
            for i, p in enumerate(projectors[j]):
                ai = avecs[:, y * dimension + i].reshape(dimension, dimension)
                original += np.kron(ai, p)
                direct = (hfull @ p.reshape(-1, order="F")).reshape((dimension, dimension), order="F")
                dp = np.diag(p)
                predicted_diagonal = np.diag(hdiag @ dp)
                predicted = predicted_diagonal + hfun(weights[j]) * (p - np.diag(dp))
                block_identity_residual = max(block_identity_residual, float(np.linalg.norm(direct - predicted)))
                filtered += np.kron(ai, direct)
                diagonal_part += np.kron(ai, predicted_diagonal)
            original_norm = float(np.linalg.svd(original, compute_uv=False)[0])
            diagonal_norm = float(np.linalg.svd(diagonal_part, compute_uv=False)[0])
            block_norm = float(np.linalg.svd(filtered, compute_uv=False)[0])
            assert original_norm <= 1 + 1e-12
            assert diagonal_norm <= 1 + 1e-12
            assert block_norm <= 3 + 1e-12
            assert block_identity_residual < 1e-11
            maximum_residual = max(maximum_residual, block_identity_residual)
            maximum_block_norm = max(maximum_block_norm, block_norm)
            rows.append({"multiplier": label, "column_type": j,
                         "direct_vs_decomposed_residual": block_identity_residual,
                         "original_block_opnorm": original_norm,
                         "filtered_diagonal_opnorm": diagonal_norm,
                         "filtered_block_opnorm": block_norm, "proved_block_upper_bound": 3})
    return {"D": dimension, "K": dimension ** 2, "column_counts": counts,
            "complete_A_orthogonality_error": a_orthogonality_error,
            "maximum_direct_decomposition_residual": maximum_residual,
            "maximum_filtered_block_norm": maximum_block_norm,
            "cases": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O: assertions must remain enabled.")
    started = perf_counter()
    result = {"status": "all checks passed", "seed": SEED, "numpy": np.__version__,
              "scope": "Compatibility theorem for Fourier bases of sparse-intersection partitions only; not a universal capacity bound.",
              "singleton_boundary_radial_checks": radial_checks(),
              "compatible_quantum_checks": compatible_quantum_checks()}
    result["elapsed_seconds"] = perf_counter() - started
    report = json.dumps(result, indent=2, allow_nan=False) + "\n"
    if args.output is not None:
        args.output.write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()
