#!/usr/bin/env python3
"""Finite admissible dephasing counterexamples to a uniform Schatten resolvent.

The large examples are evaluated on the invariant diagonal algebra, avoiding
an exponentially larger dense superoperator. A separate small case checks
the exact orthonormal-matrix-family realization. No network or implicit writes.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
from time import perf_counter

import numpy as np


SEED = 2026121403


def partitions_on_ball(radius):
    """Three partitions into triples, locally Z3*Z3*Z3, padded to power four."""
    last_group = [-1]
    depth = [0]
    full_triples = [[], [], []]
    frontier = [0]
    for level in range(1, radius + 1):
        next_frontier = []
        for parent in frontier:
            for group in range(3):
                if last_group[parent] == group:
                    continue
                first = len(depth)
                depth.extend([level, level])
                last_group.extend([group, group])
                next_frontier.extend([first, first + 1])
                full_triples[group].append((parent, first, first + 1))
        frontier = next_frontier
    ball_size = len(depth)
    assert ball_size == 2 * 4 ** radius - 1
    core_size = ball_size + 2
    dimension = 4 ** (radius + 1)
    partitions = []
    for group in range(3):
        used = np.zeros(core_size, dtype=bool)
        triples = np.array(full_triples[group], dtype=np.int64)
        used[triples.reshape(-1)] = True
        leftover = np.flatnonzero(~used)
        assert len(leftover) % 3 == 0
        partition = np.vstack((triples, leftover.reshape(-1, 3)))
        assert np.array_equal(np.sort(partition.reshape(-1)), np.arange(core_size))
        partitions.append(partition)
    return np.asarray(depth), partitions, core_size, dimension


def average_blocks(vector, partition):
    out = vector.copy()
    out[partition] = vector[partition].mean(axis=1)[:, None]
    return out


def mixture(vector, partitions, weights):
    out = np.zeros_like(vector)
    for partition, weight in zip(partitions, weights):
        out += weight * average_blocks(vector, partition)
    return out


def lp_norm(vector, p):
    return float(np.sum(np.abs(vector) ** p) ** (1 / p))


def radial_tests():
    rows = []
    p = 4
    q = 3
    z = -4 ** (-1 / p)
    epsilon = (4 ** (1 / p) + 4 ** (1 - 1 / p) - 4) / 9
    b = 4 ** (-1 / q)
    a = 1 / (4 * b)
    slow_coefficient = (4 * b + 1) / (3 * (2 * b + 1))
    stronger_epsilon = (4 ** (1 / q) + 4 ** (1 - 1 / q) - 4) / 9
    for radius in range(1, 8):
        depth, partitions, core_size, dimension = partitions_on_ball(radius + 1)
        counts = ((dimension + 2) // 3, (dimension - 1) // 3, (dimension - 1) // 3)
        assert sum(counts) == dimension
        weights = np.asarray(counts) / dimension
        assert abs(np.abs(weights - 1 / 3).sum() - 4 / (3 * dimension)) < 1e-14
        f = np.zeros(dimension)
        selected = np.flatnonzero(depth <= radius)
        f[selected] = z ** depth[selected]
        residual = mixture(f, partitions, (1 / 3,) * 3) + epsilon * f
        actual_residual = mixture(f, partitions, weights) + epsilon * f
        norm_power = np.sum(np.abs(f) ** p)
        residual_power = np.sum(np.abs(residual) ** p)
        assert abs(norm_power - (1 + 1.5 * radius)) < 1e-11
        assert abs(residual_power - 103 / 6561) < 1e-12
        perturbation = lp_norm(actual_residual - residual, p)
        assert perturbation <= 4 / (3 * dimension) * lp_norm(f, p) + 1e-12

        h = np.zeros(dimension)
        h[selected] = (slow_coefficient * (-b) ** depth[selected]
                       + (1 - slow_coefficient) * (-a) ** depth[selected])
        h_residual = mixture(h, partitions, (1 / 3,) * 3) + stronger_epsilon * h
        h_actual = mixture(h, partitions, weights) + stronger_epsilon * h
        interior = np.flatnonzero(depth < radius)
        assert np.max(np.abs(h_residual[interior])) < 2e-15
        assert abs(h[0] - 1) < 1e-15
        h_norm = lp_norm(h, p)
        h_residual_norm = lp_norm(h_residual, p)
        h_actual_norm = lp_norm(h_actual, p)
        assert lp_norm(h_actual - h_residual, p) <= 4 / (3 * dimension) * h_norm + 1e-12
        rows.append({
            "radius_R": radius, "dimension_D": dimension, "core_size": core_size,
            "power_of_four_exponent": radius + 2, "column_multiplicities": counts,
            "cutoff_norm_fourth_power": float(norm_power),
            "original_residual_fourth_power": float(residual_power),
            "original_residual_exact": "103/6561",
            "power_four_realization_resolvent_lower_bound": lp_norm(f, p) / lp_norm(actual_residual, p),
            "root_corrected_norm": h_norm,
            "root_corrected_residual_norm": h_residual_norm,
            "root_corrected_actual_residual_norm": h_actual_norm,
            "root_corrected_actual_inverse_lower_bound": h_norm / h_actual_norm,
            "root_corrected_bound_divided_by_D_exponent": h_norm / h_actual_norm / dimension ** (1 / q - 1 / p),
        })
    return {
        "p": p, "q_for_polynomial_growth": q, "fixed_epsilon": epsilon,
        "polynomial_growth_fixed_epsilon": stronger_epsilon,
        "polynomial_dimension_exponent": "1/12",
        "scope": "Lower bounds on an arbitrary-input inverse norm. Does not disprove a bound restricted to Phi M(Gamma).",
        "cases": len(rows), "examples": rows,
    }


def fourier_basis(dimension, blocks):
    columns = []
    for block in blocks:
        size = len(block)
        for frequency in range(size):
            column = np.zeros(dimension, dtype=complex)
            for position, row in enumerate(block):
                column[row] = np.exp(2j * np.pi * position * frequency / size) / np.sqrt(size)
            columns.append(column)
    result = np.column_stack(columns)
    assert np.linalg.norm(result.conj().T @ result - np.eye(dimension)) < 1e-14
    return result


def complete_matrix_family_check():
    dimension = 4
    partitions = [((0, 1, 2), (3,)), ((0, 1, 3), (2,)), ((0, 2, 3), (1,))]
    bases = [fourier_basis(dimension, blocks) for blocks in partitions]
    column_types = (0, 0, 1, 2)
    matrices_b, matrices_c, projectors = [], [], []
    for y, type_index in enumerate(column_types):
        ey = np.eye(dimension)[:, y]
        for i in range(dimension):
            vector = bases[type_index][:, i]
            matrices_b.append(np.outer(vector, ey))
            matrices_c.append(np.outer(ey, vector.conj()))
            projectors.append(np.outer(vector, vector.conj()))
    b_gram = np.asarray(matrices_b).reshape(16, 16).conj() @ np.asarray(matrices_b).reshape(16, 16).T
    c_gram = np.asarray(matrices_c).reshape(16, 16).conj() @ np.asarray(matrices_c).reshape(16, 16).T
    b_error = float(np.linalg.norm(b_gram - np.eye(16)))
    c_error = float(np.linalg.norm(c_gram - np.eye(16)))
    assert max(b_error, c_error) < 1e-13
    assert np.linalg.norm(sum(projectors) - dimension * np.eye(dimension)) < 1e-13
    rng = np.random.default_rng(SEED)
    x = rng.normal(size=(dimension, dimension)) + 1j * rng.normal(size=(dimension, dimension))
    phi_x = sum(p @ x @ p for p in projectors) / dimension
    pinched_x = np.zeros_like(x)
    for basis, weight in zip(bases, (0.5, 0.25, 0.25)):
        pinched_x += weight * basis @ np.diag(np.diag(basis.conj().T @ x @ basis)) @ basis.conj().T
    pinching_error = float(np.linalg.norm(phi_x - pinched_x))
    assert pinching_error < 1e-13
    diagonal = rng.normal(size=dimension)
    output = sum(p @ np.diag(diagonal) @ p for p in projectors) / dimension
    expected = np.zeros(dimension)
    for partition, weight in zip(partitions, (0.5, 0.25, 0.25)):
        current = diagonal.copy()
        for block in partition:
            current[list(block)] = diagonal[list(block)].mean()
        expected += weight * current
    diagonal_error = float(np.linalg.norm(output - np.diag(expected)))
    assert diagonal_error < 1e-13
    superoperator = sum(np.kron(p.T, p) for p in projectors) / dimension
    minimum_eigenvalue = float(np.linalg.eigvalsh(superoperator)[0])
    assert minimum_eigenvalue > -1e-13
    return {
        "D": dimension, "K": dimension ** 2, "seed": SEED,
        "B_orthonormality_residual": b_error, "C_orthonormality_residual": c_error,
        "complete_family_pinching_identity_error": pinching_error,
        "diagonal_restriction_identity_error": diagonal_error,
        "minimum_HS_superoperator_eigenvalue": minimum_eigenvalue,
    }


def exact_semigroup_warning():
    # X has eigenvalues 1,-2. Halving X00 is exp(-t Phi), t=2 ln 2,
    # for the admissible map Phi(X)=|0><0| X |0><0| / 2.
    initial = Fraction(17)
    final = Fraction(11186, 625)
    assert final > initial
    return {"D": 2, "K": 1, "p": 4, "time": "2 ln 2",
            "input_S4_fourth_power": str(initial),
            "output_S4_fourth_power": str(final),
            "conclusion": "exp(-t Phi) need not be a contraction semigroup"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O: assertions must be enabled.")
    started = perf_counter()
    result = {
        "status": "all finite diagnostics passed",
        "scope": "Numerical diagnostics of the written analytic construction; no rate-gap claim.",
        "numpy": np.__version__, "seed": SEED,
        "complete_matrix_family": complete_matrix_family_check(),
        "radial_cutoffs": radial_tests(),
        "semigroup_warning": exact_semigroup_warning(),
    }
    result["elapsed_seconds"] = perf_counter() - started
    report = json.dumps(result, indent=2, allow_nan=False) + "\n"
    if args.output is not None:
        args.output.write_text(report)
    print(report, end="")
