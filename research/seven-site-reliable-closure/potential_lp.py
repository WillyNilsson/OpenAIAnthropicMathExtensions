#!/usr/bin/env python3
"""Optimize entropy-minus-regularized-REE potentials with lattice-flow proofs.

Numerical discovery only unless the emitted rational certificate is verified.
Natural site order: A,B,C,r,s,p,q. No network access or implicit writes.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
from time import perf_counter

import numpy as np
import scipy
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


SITES = ("A", "B", "C", "r", "s", "p", "q")
EDGES = (("A", "r", 2), ("A", "s", 2), ("B", "s", 2),
         ("B", "q", 2), ("C", "p", 2), ("C", "r", 2),
         ("p", "q", 2), ("p", "s", 1), ("q", "r", 1),
         ("r", "s", 1))


def labels(mask):
    return "".join(site for i, site in enumerate(SITES) if mask & (1 << i)) or "empty"


def set_partitions(count):
    if count == 0:
        yield ()
        return
    bit = 1 << (count - 1)
    for partition in set_partitions(count - 1):
        yield partition + (bit,)
        for i in range(len(partition)):
            yield partition[:i] + (partition[i] | bit,) + partition[i + 1:]


def solve(grouped_ree=False, positive_ree=False):
    started = perf_counter()
    n = len(SITES)
    full = (1 << n) - 1
    terminal = 7
    indexed_edges = [(1 << SITES.index(u), 1 << SITES.index(v), weight)
                     for u, v, weight in EDGES]
    cuts = [mask for mask in range(1, full) if mask < (full ^ mask)]
    if grouped_ree:
        partial_partitions = []
        for partition in set_partitions(n + 1):
            kept = tuple(block for block in partition if not block & (1 << n))
            if len(kept) >= 2:
                partial_partitions.append(kept)
    else:
        partial_partitions = [tuple(1 << v for v in range(n) if mask & (1 << v))
                              for mask in range(1, full + 1) if mask.bit_count() >= 2]
    variables = [("entropy", mask) for mask in cuts] + [("ree", partition) for partition in partial_partitions]
    if positive_ree:
        variables += [("ree_positive", partition) for partition in partial_partitions]
    flow_start = len(variables)
    for v in range(n):
        others = full ^ (1 << v)
        for lower in range(full + 1):
            if lower & (1 << v):
                continue
            for added in range(n):
                if added != v and not (lower & (1 << added)):
                    variables.append(("flow", v, lower, lower | (1 << added)))
    rows = [(v, mask) for v in range(n) for mask in range(1, full + 1)
            if not (mask & (1 << v))]
    row_index = {key: i for i, key in enumerate(rows)}
    normalization_row = len(rows)
    ii, jj, vv = [], [], []

    def add(row, col, coefficient):
        if coefficient:
            ii.append(row)
            jj.append(col)
            vv.append(coefficient)

    objective = np.zeros(len(variables))
    for col, variable in enumerate(variables):
        if variable[0] == "entropy":
            mask = variable[1]
            objective[col] = sum(weight for u, v, weight in indexed_edges
                                 if bool(mask & u) != bool(mask & v))
            add(normalization_row, col, int(bool(mask & terminal) and bool((full ^ mask) & terminal)))
            for v in range(n):
                without_v = mask if not mask & (1 << v) else full ^ mask
                add(row_index[v, without_v], col, 1)
        elif variable[0] in ("ree", "ree_positive"):
            partition = variable[1]
            mask = sum(partition)
            owner = {1 << v: i for i, block in enumerate(partition)
                     for v in range(n) if block & (1 << v)}
            sign = 1 if variable[0] == "ree_positive" else -1
            objective[col] = sign * sum(weight for u, v, weight in indexed_edges
                                        if u in owner and v in owner and owner[u] != owner[v])
            terminal_blocks = sum(bool(block & terminal) for block in partition)
            add(normalization_row, col, sign * int((mask & terminal) == terminal and terminal_blocks >= 2))
            for v in range(n):
                if sign == 1:
                    if not mask & (1 << v):
                        add(row_index[v, mask], col, -1)
                    continue
                if not mask & (1 << v):
                    continue
                measured_block = partition[owner[1 << v]]
                add(row_index[v, full ^ measured_block], col, -1)
                complement = full ^ mask
                if complement:
                    add(row_index[v, complement], col, 1)
        else:
            _, v, lower, upper = variable
            add(row_index[v, upper], col, -1)
            if lower:
                add(row_index[v, lower], col, 1)
    matrix = coo_matrix((vv, (ii, jj)), shape=(len(rows) + 1, len(variables))).tocsc()
    rhs = np.zeros(len(rows) + 1)
    rhs[-1] = 1
    bounds = [(None, None)] * len(cuts) + [(0, None)] * (len(variables) - len(cuts))
    result = linprog(objective, A_eq=matrix, b_eq=rhs, bounds=bounds,
                     method="highs", options={"dual_feasibility_tolerance": 1e-8,
                                               "primal_feasibility_tolerance": 1e-8})
    report = {"status": int(result.status), "message": result.message,
              "variables": len(variables), "constraints": len(rows) + 1,
              "entropy_terms": len(cuts), "ree_terms": len(partial_partitions),
              "positive_ree_terms": len(partial_partitions) if positive_ree else 0,
              "ree_family": "all grouped marginals" if grouped_ree else "individual-party marginals",
              "flow_variables": len(variables) - flow_start,
              "numpy": np.__version__, "scipy": scipy.__version__}
    if not result.success:
        report["elapsed_seconds"] = perf_counter() - started
        return report
    rational = [Fraction(float(x)).limit_denominator(1000000) if abs(x) > 1e-9 else Fraction(0)
                for x in result.x]
    exact_rows = [Fraction(0) for _ in range(len(rows) + 1)]
    for row, col, coefficient in zip(ii, jj, vv):
        exact_rows[row] += coefficient * rational[col]
    residuals = [exact_rows[i] - Fraction(int(rhs[i])) for i in range(len(rhs))]
    exact_feasible = all(value == 0 for value in residuals) and all(x >= 0 for x in rational[len(cuts):])
    exact_objective = sum(Fraction(int(c)) * x for c, x in zip(objective, rational))
    terms = []
    flows = []
    for variable, value in zip(variables, rational):
        if not value:
            continue
        if variable[0] == "entropy":
            terms.append({"type": variable[0], "set": labels(variable[1]),
                          "mask": variable[1], "coefficient": str(value)})
        elif variable[0] in ("ree", "ree_positive"):
            terms.append({"type": variable[0], "partition": [labels(mask) for mask in variable[1]],
                          "masks": list(variable[1]), "coefficient": str(value)})
        else:
            _, v, lower, upper = variable
            flows.append({"instrument_site": SITES[v], "lower": labels(lower),
                          "upper": labels(upper), "coefficient": str(value)})
    # HiGHS dual variables give a checkable barrier for this potential cone.
    dual = [Fraction(float(x)).limit_denominator(1000000) if abs(x) > 1e-9 else Fraction(0)
            for x in result.eqlin.marginals]
    dual_columns = [Fraction(0) for _ in variables]
    for row, col, coefficient in zip(ii, jj, vv):
        dual_columns[col] += coefficient * dual[row]
    reduced = [Fraction(int(c)) - z for c, z in zip(objective, dual_columns)]
    exact_dual_feasible = all(x == 0 for x in reduced[:len(cuts)]) and all(x >= 0 for x in reduced[len(cuts):])
    dual_rows = [{"instrument_site": SITES[v], "set": labels(mask), "mask": mask,
                  "value": str(dual[i])}
                 for i, (v, mask) in enumerate(rows) if dual[i]]
    report.update({"objective": float(result.fun), "exact_objective": str(exact_objective),
                   "rational_primal_verified": exact_feasible,
                   "rational_dual_verified": exact_dual_feasible,
                   "exact_dual_objective": str(dual[-1]),
                   "exact_optimality_verified": exact_feasible and exact_dual_feasible and exact_objective == dual[-1],
                   "max_numeric_equality_residual": float(np.max(np.abs(matrix @ result.x - rhs))),
                   "potential_terms": terms, "instrument_flows": flows,
                   "dual_subset_values": dual_rows,
                   "elapsed_seconds": perf_counter() - started})
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--grouped-ree", action="store_true", help="Use every grouped marginal, not only individual-party REE marginals.")
    parser.add_argument("--positive-ree", action="store_true", help="Also include positive unregularized REE terms with Donald-identity helper charges.")
    args = parser.parse_args()
    report = json.dumps(solve(args.grouped_ree, args.positive_ree), indent=2) + "\n"
    if args.output is not None:
        args.output.write_text(report)
    print(report, end="")
