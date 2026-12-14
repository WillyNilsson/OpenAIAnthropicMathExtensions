#!/usr/bin/env python3
"""Exact Taylor coefficients and nonflat-phase certificate for a GHZ family.

Standard library only. The analytic implication from these coefficients to
the failure of uniform rational-filter bounds is proved in
RATIONAL_FILTER_NO_GO.md and the accompanying Mellin note.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as F
import json
from pathlib import Path
from time import perf_counter

from verify_scalar_multiplier_certificate import eye, matmul, transpose


def kronecker_vectors(a, b):
    return [x * y for x in a for y in b]


def basis_column_coefficients(rotation, column, dimension):
    """Coefficients of theta^0, theta^1, theta^2, not derivatives."""
    assert len(rotation) == 1
    i, j, sign = rotation[0]
    coefficients = [[F(int(x == column)) for x in range(dimension)],
                    [F(0)] * dimension, [F(0)] * dimension]
    if column == i:
        coefficients[1][j] = 2 * sign
        coefficients[2][i] = -2
    if column == j:
        coefficients[1][i] = -2 * sign
        coefficients[2][j] = -2
    return coefficients


def verify(certificate):
    started = perf_counter()
    d = certificate["dimension"]
    assert d == 4
    n = d * d
    # (1-theta^2)^2 + (2theta)^2 = (1+theta^2)^2.
    assert [1, -2 + 4, 1] == [1, 2, 1]
    tcoeff = [[[F(0) for _ in range(n)] for _ in range(n)] for _ in range(3)]
    for r in range(d):
        for s in range(d):
            w = (r + s) % d
            uc = basis_column_coefficients(certificate["rotations"][0][s], w, d)
            vc = basis_column_coefficients(certificate["rotations"][1][r], w, d)
            kc = []
            for order in range(3):
                terms = [kronecker_vectors(uc[j], vc[order - j]) for j in range(order + 1)]
                kc.append([sum((term[x] for term in terms), F(0)) for x in range(n)])
            for order in range(3):
                for i in range(n):
                    for j in range(n):
                        tcoeff[order][i][j] += sum((kc[k][i] * kc[order-k][j] for k in range(order+1)), F(0)) / d
    t0, t1, t2 = tcoeff
    high = [d * w + w for w in range(d)]
    low = [x for x in range(n) if x not in high]
    projector = [[F(int(i == j and i in high)) for j in range(n)] for i in range(n)]
    assert t0 == projector
    assert all(t1[i][j] == 0 for i in high for j in high)
    assert all(t1[i][j] == 0 for i in low for j in low)
    assert all(t == transpose(t) for t in tcoeff)
    a = [[t2[i][j] for j in high] for i in high]
    b = [[t1[i][j] for j in low] for i in high]
    bb = matmul(b, transpose(b))
    generator = [[-a[i][j] - bb[i][j] for j in range(d)] for i in range(d)]
    expected = [[F(5), F(-1, 2), F(-1, 2), F(0)],
                [F(-1, 2), F(3), F(0), F(0)],
                [F(-1, 2), F(0), F(9, 4), F(0)],
                [F(0), F(0), F(0), F(11, 4)]]
    assert generator == expected
    # G is real symmetric. For F4[:,1]=(1,i,-1,-i)/2,
    # d/dt |(exp(-itG)F4)[0,1]|^2 at zero is this rational expression.
    derivative = (generator[0][1] - generator[0][3]) / 2
    assert derivative == F(-1, 4)
    norm_bound = max(sum(abs(value) for value in row) for row in generator)
    assert norm_bound == 6
    second_derivative_bound = 4 * norm_bound ** 2
    assert second_derivative_bound == 144
    phase_time = F(1, 512)
    probability_upper = F(1, 4) + phase_time * derivative + second_derivative_bound * phase_time ** 2 / 2
    assert probability_upper == F(1, 4) - F(7, 32768)
    assert probability_upper < F(1, 4)
    return {"status": "exact rotation-limit certificate passed",
            "arithmetic": "Python standard-library fractions.Fraction; coefficient and inequality checks exact",
            "rotation_parameter": "c(theta)=(1-theta^2)/(1+theta^2), s(theta)=2theta/(1+theta^2)",
            "expansion_convention": "T(theta)=T0+theta*T1+theta^2*T2+O(theta^3)",
            "T0_is_diagonal_support_projector": True,
            "P_T1_P_and_Q_T1_Q_zero": True,
            "effective_generator_minus_T2_PP_minus_T1_PQ_T1_QP": [[str(value) for value in row] for row in generator],
            "phase_probability_derivative": str(derivative),
            "generator_operator_norm_upper_bound": str(norm_bound),
            "phase_probability_second_derivative_upper_bound": str(second_derivative_bound),
            "fixed_phase_time": str(phase_time),
            "phase_probability_upper_bound": str(probability_upper),
            "flat_probability": "1/4",
            "nonflat_probability_deficit_at_least": "7/32768",
            "scope": "Exact local certificate for the written small-angle complex-power obstruction; no capacity value is inferred.",
            "elapsed_seconds": perf_counter() - started}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=Path(__file__).with_name("scalar_multiplier_certificate.json"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O: assertions must remain enabled.")
    result = verify(json.loads(args.certificate.read_text()))
    report = json.dumps(result, indent=2, allow_nan=False) + "\n"
    if args.output is not None:
        args.output.write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()
