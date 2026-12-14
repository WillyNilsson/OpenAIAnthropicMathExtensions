#!/usr/bin/env python3
"""Verify a compatible scalar-multiplier obstruction with exact arithmetic.

Standard library only. Every numerical inequality used for the base
counterexample is checked with fractions.Fraction; no numerical eigensolver
is used. The associated proof explains the projector residual estimate and
tensor amplification. This checker does not test the rational-filter
hypothesis and does not compute a reliable network capacity.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as F
import json
from pathlib import Path
from time import perf_counter


def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), F(0))


def transpose(a):
    return [list(row) for row in zip(*a)]


def matmul(a, b):
    bt = transpose(b)
    return [[dot(row, column) for column in bt] for row in a]


def matvec(a, x):
    return [dot(row, x) for row in a]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def ldl_inertia(a):
    """Exact symmetric elimination, valid when every scalar pivot is nonzero."""
    n = len(a)
    assert a == transpose(a)
    lower = eye(n)
    diagonal = []
    for j in range(n):
        pivot = a[j][j] - sum((lower[j][k] ** 2 * diagonal[k] for k in range(j)), F(0))
        if pivot == 0:
            raise AssertionError("Zero exact LDL pivot: certificate needs a different threshold.")
        diagonal.append(pivot)
        for i in range(j + 1, n):
            lower[i][j] = (a[i][j] - sum((lower[i][k] * lower[j][k] * diagonal[k] for k in range(j)), F(0))) / pivot
    # Verify the factorization itself rather than merely trusting the pivot signs.
    reconstructed = matmul([[lower[i][j] * diagonal[j] for j in range(n)] for i in range(n)], transpose(lower))
    assert reconstructed == a
    return {"positive": sum(x > 0 for x in diagonal),
            "negative": sum(x < 0 for x in diagonal), "zero": 0}


def controlled_bases(certificate):
    d = certificate["dimension"]
    cosine = F(*certificate["rotation_cosine"])
    sine = F(*certificate["rotation_sine_magnitude"])
    assert cosine ** 2 + sine ** 2 == 1
    sides = []
    for side in certificate["rotations"]:
        bases = []
        for operations in side:
            basis = eye(d)
            for i, j, sign in operations:
                assert i != j and 0 <= i < d and 0 <= j < d and sign in (-1, 1)
                rotation = eye(d)
                rotation[i][i] = rotation[j][j] = cosine
                rotation[i][j] = -sign * sine
                rotation[j][i] = sign * sine
                basis = matmul(rotation, basis)
            assert matmul(transpose(basis), basis) == eye(d)
            bases.append(basis)
        assert len(bases) == d
        sides.append(bases)
    assert len(sides) == 2
    return sides


def exact_objects(certificate):
    d = certificate["dimension"]
    assert d == 4
    us, vs = controlled_bases(certificate)
    kappas, family_b, family_c = [], [], []
    for r in range(d):
        for s in range(d):
            w = (r + s) % d
            u = [us[s][x][w] for x in range(d)]
            v = [vs[r][x][w] for x in range(d)]
            kappas.append([a * b for a in u for b in v])
            family_b.append([u[x] if y == s else F(0) for x in range(d) for y in range(d)])
            family_c.append([v[y] if x == r else F(0) for x in range(d) for y in range(d)])
    for family in (family_b, family_c):
        assert [[dot(a, b) for b in family] for a in family] == eye(d * d)
    mw = [[value / d for value in row] for row in transpose(kappas)]
    assert sum((value ** 2 for row in mw for value in row), F(0)) == 1
    t = [[d * value for value in row] for row in matmul(mw, transpose(mw))]
    assert t == transpose(t)
    assert sum((t[i][i] for i in range(d * d)), F(0)) == d
    return mw, t


def verify(certificate):
    started = perf_counter()
    d = certificate["dimension"]
    mw, t = exact_objects(certificate)
    n = d * d
    ident = eye(n)
    contraction_inertia = ldl_inertia([[ident[i][j] - t[i][j] for j in range(n)] for i in range(n)])
    assert contraction_inertia == {"positive": n, "negative": 0, "zero": 0}
    threshold = F(*certificate["spectral_threshold"])
    assert 0 < threshold < 1
    top_inertia = ldl_inertia([[t[i][j] - threshold * ident[i][j] for j in range(n)] for i in range(n)])
    assert top_inertia == {"positive": 1, "negative": n - 1, "zero": 0}

    denominator = certificate["vector_denominator"]
    def vector(key, length):
        values = [F(value, denominator) for value in certificate[key]]
        assert len(values) == length and dot(values, values) > 0
        return values

    q = vector("approximate_top_eigenvector_numerators", n)
    qnorm_squared = dot(q, q)
    tq = matvec(t, q)
    rayleigh = dot(q, tq) / qnorm_squared
    assert rayleigh > threshold
    residual = [a - rayleigh * b for a, b in zip(tq, q)]
    residual_squared = dot(residual, residual) / qnorm_squared
    projector_error_squared_bound = residual_squared / (rayleigh - threshold) ** 2
    allowed_error = F(*certificate["projector_error_upper_bound"])
    assert 0 < projector_error_squared_bound < allowed_error ** 2

    # For Q=qq^T/(q^Tq), the crossed flattening of T Q Gamma is,
    # up to zero rows/columns and permutations, C tensor reshape(Tq)/(q^Tq).
    coefficient = [dot(q, column) for column in transpose(mw)]
    cmat = [coefficient[d * i:d * (i + 1)] for i in range(d)]
    tqmat = [tq[d * i:d * (i + 1)] for i in range(d)]
    lc = vector("coefficient_left_numerators", d)
    rc = vector("coefficient_right_numerators", d)
    lt = vector("Tq_left_numerators", d)
    rt = vector("Tq_right_numerators", d)
    bilinear = dot(lc, matvec(cmat, rc)) * dot(lt, matvec(tqmat, rt)) / qnorm_squared
    test_norm_squared = dot(lc, lc) * dot(rc, rc) * dot(lt, lt) * dot(rt, rt)
    amplitude_squared = bilinear ** 2 / test_norm_squared
    amplitude_lower = F(*certificate["bilinear_amplitude_lower_bound"])
    assert amplitude_squared > amplitude_lower ** 2

    ratio_lower = d * (amplitude_lower - allowed_error)
    asserted = F(*certificate["asserted_ratio_lower_bound"])
    assert ratio_lower > asserted > 1
    return {
        "status": "exact rational certificate passed",
        "arithmetic": "Python standard-library fractions.Fraction; every verification inequality exact",
        "dimension_D": d, "GHZ_dimension_K": d * d,
        "complete_B_C_orthonormality": "verified exactly",
        "Gamma_normalization": "verified exactly",
        "T_Gram_positivity": "exact construction T = D M_W M_W^T",
        "I_minus_T_inertia": contraction_inertia,
        "T_minus_threshold_inertia": top_inertia,
        "threshold": str(threshold),
        "rayleigh_above_threshold": True,
        "projector_error_strict_upper_bound": str(allowed_error),
        "bilinear_amplitude_strict_lower_bound": str(amplitude_lower),
        "multiplier_ratio_strict_lower_bound": str(ratio_lower),
        "asserted_amplification_base": str(asserted),
        "tensor_power_dimensions": "D_m = 4^m, K_m = 16^m",
        "scope": "Refutes any dimension-independent constant for arbitrary bounded scalar spectral multipliers. This certificate alone does not address the rational filter; its uniform polynomial bound is separately ruled out in RATIONAL_FILTER_NO_GO.md.",
        "elapsed_seconds": perf_counter() - started,
    }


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
