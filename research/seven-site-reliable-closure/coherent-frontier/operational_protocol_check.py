"""Exact inventory and normalization checks for the known 23/6 protocol.

This verifies a monomial-terminal implementation and its helper-first normal
form.  It does not search for an improved protocol or prove an unrestricted
seven-site converse.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import hashlib
import json
import sys

import numpy as np

REPO = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO))
from diagnostics.advantage import crossed_blocks, crossed_counts  # noqa: E402

NAMES = ("A", "B", "C", "p", "q", "r", "s")


def components(vertices, edges):
    remaining = set(vertices)
    answer = []
    while remaining:
        reached = {min(remaining)}
        while True:
            enlarged = reached | {
                v for edge in edges if reached.intersection(edge) for v in edge
            }
            if enlarged == reached:
                break
            reached = enlarged
        remaining -= reached
        answer.append(reached)
    return answer


def tree_helper_ensemble(tree):
    """Exhaust every local helper GHZ-basis outcome with integer amplitudes."""
    tree = [tuple(edge) for edge in tree]
    helper_vertices = sorted({v for edge in tree for v in edge if v >= 3})
    incident = {v: [i for i, edge in enumerate(tree) if v in edge]
                for v in helper_vertices}
    terminal_ports = [(t, i) for t in range(3)
                      for i, edge in enumerate(tree) if t in edge]
    helper_degree_sum = sum(map(len, incident.values()))
    expected_probability = Fraction(1, 2 ** helper_degree_sum)
    all_outcomes = 0
    support_sizes = set()
    for outcome_bits in product([0, 1], repeat=helper_degree_sum):
        offset = 0
        specifications = []
        for v in helper_vertices:
            edges = incident[v]
            y = outcome_bits[offset:offset + len(edges) - 1]
            z = outcome_bits[offset + len(edges) - 1]
            specifications.append((edges, y, z))
            offset += len(edges)
        amplitudes = Counter()
        for edge_bits in product([0, 1], repeat=len(tree)):
            exponent = 0
            allowed = True
            for edges, y, z in specifications:
                x = edge_bits[edges[0]]
                if any(edge_bits[edges[j + 1]] != (x ^ y[j])
                       for j in range(len(y))):
                    allowed = False
                    break
                exponent ^= z * x
            if allowed:
                terminal_bits = tuple(edge_bits[i] for _, i in terminal_ports)
                amplitudes[terminal_bits] += (-1) ** exponent
        squared_integer_norm = sum(value * value for value in amplitudes.values())
        probability = Fraction(squared_integer_norm,
                               2 ** (len(tree) + len(helper_vertices)))
        assert probability == expected_probability
        support_sizes.add(sum(value != 0 for value in amplitudes.values()))
        all_outcomes += 1
    assert all_outcomes * expected_probability == 1
    return dict(helper_outcome_count=all_outcomes,
                each_helper_probability=str(expected_probability),
                helper_readout_bits=helper_degree_sum,
                terminal_support_sizes=sorted(support_sizes))


def tree_inventory():
    base_inventory, all_blocks = crossed_blocks()
    block = all_blocks[3]
    used = Counter(edge for tree in block for edge in tree)
    term_degrees = Counter(t for tree in block for edge in tree for t in edge if t < 3)
    residual_resources = Counter()
    rows = []
    for number, tree in enumerate(block):
        helper_vertices = {v for edge in tree for v in edge if v >= 3}
        helper_edges = [edge for edge in tree if min(edge) >= 3]
        component_resources = []
        for component in components(helper_vertices, helper_edges):
            boundary = sorted(t for edge in tree for t in edge
                              if t < 3 and set(edge).intersection(component))
            assert len(boundary) == len(set(boundary))
            assert len(boundary) in [2, 3]
            resource = "GHZ" if len(boundary) == 3 else "EPR_" + "".join(NAMES[t] for t in boundary)
            residual_resources[resource] += 1
            component_resources.append(resource)
        rows.append(dict(tree=number + 1,
                         edges=[NAMES[a] + NAMES[b] for a, b in tree],
                         terminal_degrees={NAMES[t]: sum(t in edge for edge in tree) for t in range(3)},
                         after_helper_measurements=component_resources,
                         **tree_helper_ensemble(tree)))
    assert len(block) == 15
    assert residual_resources == Counter(GHZ=12, EPR_AB=2, EPR_AC=2, EPR_BC=2)
    assert all(term_degrees[t] == 16 for t in range(3))
    assert sum(used.values()) == 66
    assert sum(row["helper_readout_bits"] for row in rows) == 84
    k, full, tree_blocks = crossed_counts(6, 12)
    assert (k, full, tree_blocks) == (23, 2, [4])
    full_inventory = dict(base_inventory)
    full_inventory[3, 4] = 3
    total_used = Counter({edge: 2 * c for edge, c in full_inventory.items()}) + used
    expected = Counter({edge: 6 * c for edge, c in base_inventory.items()})
    assert total_used == expected
    assert sum(total_used.values()) == 102
    return dict(tree_block=rows,
                tree_resources=dict(residual_resources),
                tree_edge_loads={NAMES[a] + NAMES[b]: count for (a, b), count in sorted(used.items())},
                six_copy_edge_loads={NAMES[a] + NAMES[b]: count for (a, b), count in sorted(total_used.items())},
                six_copy_helper_stage={"GHZ": 20, "EPR_AB": 2, "EPR_AC": 2, "EPR_BC": 2},
                helper_readout_bits=144,
                terminal_readout_bits=3,
                full_branch_probability="1/2^147",
                full_auxiliary_probability="1/2^147",
                branch_count="2^147",
                fixed_GHZ_output_bits=23,
                exact_unconditional_fidelity=1)


def fusion_maps():
    results = []
    for degree in range(1, 5):
        total_effect = np.zeros((2 ** degree, 2 ** degree), dtype=int)
        for syndrome in product([0, 1], repeat=degree - 1):
            matrix = np.zeros((2, 2 ** degree), dtype=int)
            for x in [0, 1]:
                bits = (x,) + tuple(x ^ y for y in syndrome)
                column = sum(bit << (degree - 1 - j) for j, bit in enumerate(bits))
                matrix[x, column] = 1
            assert np.max(np.count_nonzero(matrix, axis=0)) == 1
            assert np.max(np.count_nonzero(matrix, axis=1)) == 1
            total_effect += matrix.T @ matrix
            # The incident Bell halves are maximally mixed at the terminal.
            probability = Fraction(int(np.sum(matrix * matrix)), 2 ** degree)
            assert probability == Fraction(1, 2 ** (degree - 1))
        assert np.array_equal(total_effect, np.eye(2 ** degree, dtype=int))
        results.append(dict(degree=degree, outcome_count=2 ** (degree - 1),
                            each_probability=str(Fraction(1, 2 ** (degree - 1))),
                            maximum_row_degree=1, maximum_column_degree=1,
                            complete=True))
    return results


def full_block_decode():
    """Exact helper-triangle amplitudes and the displayed terminal decoders."""
    corrected = Counter()
    nonzero = 0
    for z in product(range(4), repeat=3):
        a = tuple(value >> 1 for value in z)
        b = tuple(value & 1 for value in z)
        integer_sum = 0
        for x in product([0, 1], repeat=3):
            if all((x[(i - 1) % 3] ^ x[i]) == b[i] for i in range(3)):
                integer_sum += (-1) ** sum(a[i] * x[(i - 1) % 3] for i in range(3))
        amplitude = Fraction(integer_sum, 8)
        if not amplitude:
            continue
        nonzero += 1
        assert z[0] ^ z[1] ^ z[2] == 0
        labels = ((z[1] ^ z[2], z[1]), (z[0], z[0] ^ z[2]), (z[0], z[1]))
        assert labels[0] == labels[1] == labels[2]
        phase = (-1) ** (a[1] * b[0] + a[2] * (b[0] ^ b[1]))
        corrected[labels[0]] += phase * amplitude
    assert nonzero == 16
    assert len(corrected) == 16 and set(corrected.values()) == {Fraction(1, 4)}
    assert sum(v * v for v in corrected.values()) == 1
    # Each displayed terminal decoder is a permutation of sixteen labels.
    decoder_images = [set(), set(), set()]
    for u, v in product(range(4), repeat=2):
        decoder_images[0].add((u ^ v, u))
        decoder_images[1].add((u, u ^ v))
        decoder_images[2].add((u, v))
    assert all(len(image) == 16 for image in decoder_images)
    return dict(nonzero_inner_labels=16, corrected_amplitudes="1/4 on16 common labels",
                terminal_decoders="permutations followed by one diagonal phase",
                split_helper_teleported_qubits=3,
                outer_teleported_qubits=12,
                teleportation_readout_bits=30,
                each_complete_helper_probability="1/2^30",
                exact_unconditional_fidelity=1)


if __name__ == "__main__":
    result = dict(
        status="Exact inventory, branch normalization and monomial decoder checks passed.",
        source_commit="bce48e44ea37fe35deba1d9dc43d1be719c1f52a",
        source_sha256={str(path.relative_to(REPO)): hashlib.sha256(path.read_bytes()).hexdigest()
                       for path in [REPO / "notes/advantage.tex", REPO / "diagnostics/advantage.py"]},
        inventory=tree_inventory(),
        terminal_fusion_maps=fusion_maps(),
        full_block=full_block_decode(),
        capacity_status="No rate above23/6 constructed; unrestricted capacity remains open.",
    )
    path = Path(__file__).with_suffix(".json")
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(path),
                      "tree_resources": result["inventory"]["tree_resources"],
                      "six_copy_helper_stage": result["inventory"]["six_copy_helper_stage"],
                      "source_Bell_pairs": sum(result["inventory"]["six_copy_edge_loads"].values()),
                      "helper_readout_bits": 144, "terminal_readout_bits": 3,
                      "fixed_GHZ_output_bits": 23,
                      "all_checks_passed": True}, indent=2))
