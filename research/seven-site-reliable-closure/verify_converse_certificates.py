#!/usr/bin/env python3
"""Independent, standard-library-only check of the signed-REE LP certificate.

Reconstructs the mathematical inequalities directly rather than importing
the optimization code or calling a solver. Prints JSON; saves only on an
explicit --output path. This is exact rational arithmetic, not Lean proof.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
from time import perf_counter


SITES = "ABCrspq"
FULL = 127
TERMINALS = 7
EDGES = ((1, 8, 2), (1, 16, 2), (2, 16, 2), (2, 64, 2),
         (4, 32, 2), (4, 8, 2), (32, 64, 2), (32, 16, 1),
         (64, 8, 1), (8, 16, 1))


def mask_of(name):
    return 0 if name == "empty" else sum(1 << SITES.index(x) for x in name)


def partitions_of(items):
    # Restricted-growth labels, independently of the discovery implementation.
    items = tuple(items)
    if not items:
        yield ()
        return
    labels = [0] * len(items)

    def visit(position, maximum):
        if position == len(items):
            blocks = [0] * (maximum + 1)
            for bit, label in zip(items, labels):
                blocks[label] |= bit
            yield tuple(blocks)
            return
        for label in range(maximum + 2):
            labels[position] = label
            yield from visit(position + 1, max(maximum, label))

    yield from visit(1, 0)


def cut_weight(mask):
    return sum(weight for u, v, weight in EDGES if bool(u & mask) != bool(v & mask))


def target_cut(mask):
    return int(bool(mask & TERMINALS) and bool((FULL ^ mask) & TERMINALS))


def partition_data(partition):
    union = sum(partition)
    owner = {bit: i for i, block in enumerate(partition)
             for bit in (1, 2, 4, 8, 16, 32, 64) if bit & block}
    weight = sum(w for u, v, w in EDGES if u in owner and v in owner and owner[u] != owner[v])
    active = sum(bool(block & TERMINALS) for block in partition)
    target = int(union & TERMINALS == TERMINALS and active >= 2)
    return union, owner, weight, target, active


def verify(certificate):
    started = perf_counter()
    data = json.loads(certificate.read_text())
    mu = Fraction(data["exact_dual_objective"])
    dual = {(v, mask): Fraction(0) for v in range(7) for mask in range(128) if not mask & (1 << v)}
    for row in data["dual_subset_values"]:
        dual[SITES.index(row["instrument_site"]), row["mask"]] = Fraction(row["value"])
    monotonicity_checks = 0
    for (v, lower), value in dual.items():
        assert value >= 0
        for k in range(7):
            if k != v and not lower & (1 << k):
                assert value <= dual[v, lower | (1 << k)]
                monotonicity_checks += 1
    for mask in range(1, 64):
        budget = sum(dual[v, FULL ^ mask if mask & (1 << v) else mask] for v in range(7))
        assert Fraction(cut_weight(mask)) == mu * target_cut(mask) + budget
    partial_partitions = []
    for retained in range(1, 128):
        if retained.bit_count() < 2:
            continue
        bits = [1 << v for v in range(7) if retained & (1 << v)]
        for partition in partitions_of(bits):
            if len(partition) >= 2:
                partial_partitions.append(partition)
    assert len(partial_partitions) == 4012
    negative_slacks, positive_slacks = [], []
    for partition in partial_partitions:
        union, owner, weight, target, _ = partition_data(partition)
        negative_budget = sum(
            dual[v, FULL ^ partition[owner[1 << v]]] - dual[v, FULL ^ union]
            for v in range(7) if union & (1 << v)
        )
        negative_slack = mu * target + negative_budget - weight
        positive_slack = weight + sum(dual[v, union] for v in range(7) if not union & (1 << v)) - mu * target
        assert negative_slack >= 0 and positive_slack >= 0
        negative_slacks.append(negative_slack)
        positive_slacks.append(positive_slack)
    # Independently reconstruct the primal potential and all seven instruments.
    loss_coefficients = {v: {mask: Fraction(0) for mask in range(1, 128) if not mask & (1 << v)}
                         for v in range(7)}
    initial = normalization = Fraction(0)
    for term in data["potential_terms"]:
        coefficient = Fraction(term["coefficient"])
        if term["type"] == "entropy":
            mask = term["mask"]
            initial += coefficient * cut_weight(mask)
            normalization += coefficient * target_cut(mask)
            for v in range(7):
                loss_coefficients[v][FULL ^ mask if mask & (1 << v) else mask] += coefficient
        else:
            assert coefficient >= 0
            partition = tuple(term["masks"])
            union, owner, weight, target, _ = partition_data(partition)
            sign = 1 if term["type"] == "ree_positive" else -1
            initial += sign * coefficient * weight
            normalization += sign * coefficient * target
            for v in range(7):
                if sign == 1:
                    if not union & (1 << v):
                        loss_coefficients[v][union] -= coefficient
                elif union & (1 << v):
                    loss_coefficients[v][FULL ^ partition[owner[1 << v]]] -= coefficient
                    if FULL ^ union:
                        loss_coefficients[v][FULL ^ union] += coefficient
    for flow in data["instrument_flows"]:
        v = SITES.index(flow["instrument_site"])
        lower, upper = mask_of(flow["lower"]), mask_of(flow["upper"])
        amount = Fraction(flow["coefficient"])
        assert amount >= 0 and lower & upper == lower and (upper ^ lower).bit_count() == 1
        loss_coefficients[v][upper] -= amount
        if lower:
            loss_coefficients[v][lower] += amount
    assert all(value == 0 for coefficients in loss_coefficients.values() for value in coefficients.values())
    assert normalization == 1 and initial == mu == 4
    # All partitions, including blocks occupied only by helpers.
    standard_bounds = {"partition_MEB_or_measured_correlation": [],
                       "multipartite_squashed": [], "partition_relative_entropy": []}
    partition_count = active_count = 0
    for partition in partitions_of((1, 2, 4, 8, 16, 32, 64)):
        partition_count += 1
        union, owner, weight, target, active = partition_data(partition)
        if active < 2:
            continue
        active_count += 1
        standard_bounds["partition_MEB_or_measured_correlation"].append(Fraction(weight, active - 1))
        standard_bounds["multipartite_squashed"].append(Fraction(2 * weight, active))
        standard_bounds["partition_relative_entropy"].append(Fraction(weight))
    assert partition_count == 877
    minima = {key: str(min(values)) for key, values in standard_bounds.items()}
    assert all(value == "4" for value in minima.values())
    return {"status": "exact rational certificate passed", "certificate": certificate.name,
            "scope": "Exact optimum of the specified entropy/REE instrument-budget cone; no claim that the unrestricted GHZ capacity is four.",
            "primal_value": str(initial), "dual_value": str(mu),
            "normalization": str(normalization), "instrument_sites_checked": list(SITES),
            "cut_equalities": 63, "flow_monotonicity_inequalities": monotonicity_checks,
            "negative_REE_inequalities": len(negative_slacks),
            "positive_REE_inequalities": len(positive_slacks),
            "minimum_negative_REE_slack": str(min(negative_slacks)),
            "minimum_positive_REE_slack": str(min(positive_slacks)),
            "all_set_partitions": partition_count, "partitions_separating_terminals": active_count,
            "standard_monotone_minima": minima, "elapsed_seconds": perf_counter() - started}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path,
                        default=Path(__file__).with_name("potential-lp-signed-ree.json"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O: assertions must be enabled.")
    report = json.dumps(verify(args.certificate), indent=2) + "\n"
    if args.output is not None:
        args.output.write_text(report)
    print(report, end="")
