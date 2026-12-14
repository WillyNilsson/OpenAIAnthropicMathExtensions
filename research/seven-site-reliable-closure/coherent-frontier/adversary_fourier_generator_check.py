#!/usr/bin/env python3
"""Exact Gaussian-rational certificate for the dimensional filter obstruction.

No numerical eigenvalues or matrix exponentials are used.  The certificate
checks a compatible Cayley family, its second-order high-cluster generator,
and the exact rank-four Fourier phase endpoint.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import json
from pathlib import Path


@dataclass(frozen=True)
class C:
    re: Q = Q(0)
    im: Q = Q(0)

    def __post_init__(self):
        object.__setattr__(self, "re", Q(self.re))
        object.__setattr__(self, "im", Q(self.im))

    @staticmethod
    def coerce(x):
        return x if isinstance(x, C) else C(x)

    def __add__(self, x):
        x = C.coerce(x)
        return C(self.re + x.re, self.im + x.im)

    __radd__ = __add__

    def __neg__(self):
        return C(-self.re, -self.im)

    def __sub__(self, x):
        return self + (-C.coerce(x))

    def __rsub__(self, x):
        return C.coerce(x) - self

    def __mul__(self, x):
        x = C.coerce(x)
        return C(self.re*x.re - self.im*x.im,
                 self.re*x.im + self.im*x.re)

    __rmul__ = __mul__

    def conj(self):
        return C(self.re, -self.im)

    def abs2(self):
        return self.re*self.re + self.im*self.im

    def __truediv__(self, x):
        x = C.coerce(x)
        return self * x.conj() * C(1 / x.abs2())

    def __str__(self):
        if not self.im:
            return str(self.re)
        return f"({self.re})+({self.im})i"


Z, ONE, I = C(), C(1), C(0, 1)
ROOTS = [ONE, I, -ONE, -I]


def zeros(n, m=None):
    return [[Z for _ in range(m if m is not None else n)] for _ in range(n)]


def eye(n):
    return [[C(int(i == j)) for j in range(n)] for i in range(n)]


def dag(a):
    return [[x.conj() for x in col] for col in zip(*a)]


def add(a, b):
    return [[x+y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def scale(a, c):
    return [[c*x for x in row] for row in a]


def mm(a, b):
    bt = list(zip(*b))
    return [[sum((x*y for x, y in zip(row, col)), Z) for col in bt]
            for row in a]


def inverse(a):
    n = len(a)
    aug = [list(row) + list(e) for row, e in zip(a, eye(n))]
    for j in range(n):
        pivot = next(i for i in range(j, n) if aug[i][j] != Z)
        aug[j], aug[pivot] = aug[pivot], aug[j]
        p = aug[j][j]
        aug[j] = [x / p for x in aug[j]]
        for i in range(n):
            if i != j:
                c = aug[i][j]
                aug[i] = [x-c*y for x, y in zip(aug[i], aug[j])]
    assert [row[:n] for row in aug] == eye(n)
    result = [row[n:] for row in aug]
    assert mm(a, result) == mm(result, a) == eye(n)
    return result


def kron_vec(a, b):
    return [x*y for x in a for y in b]


def vecadd(a, b):
    return [x+y for x, y in zip(a, b)]


def column(a, j):
    return [row[j] for row in a]


def outer(a, b):
    return [[x*y.conj() for y in b] for x in a]


def tangents():
    # Each tuple is (v,w,frequency,A coefficient,B coefficient).
    pairs = [
        (1, 0, 1, C(Q(1,2)), C(Q(1,2), Q(-1,2))),
        (3, 0, 1, C(Q(1,2)), C(Q(1,2), Q(1,2))),
        (2, 1, 1, C(Q(1,2)), C(Q(1,2), Q(1,2))),
        (3, 2, 1, C(Q(1,2)), C(Q(1,2), Q(-1,2))),
        (2, 0, 2, C(Q(1,2)), C(Q(1,2))),
        (3, 1, 1, C(1), C(0)),
    ]
    aa, bb = [zeros(4) for _ in range(4)], [zeros(4) for _ in range(4)]
    for v, w, m, ac, bc in pairs:
        for s in range(4):
            x = ac * ROOTS[(m*s) % 4]
            aa[s][v][w] += x
            aa[s][w][v] -= x.conj()
        for r in range(4):
            x = bc * ROOTS[(m*r) % 4]
            bb[r][v][w] += x
            bb[r][w][v] -= x.conj()
    for family in [aa, bb]:
        assert all(dag(a) == scale(a, -1) for a in family)
        assert all(sum((a[i][j] for a in family), Z) == Z
                   for i in range(4) for j in range(4))
    return aa, bb, pairs


def cayley(a, theta):
    minus = add(eye(4), scale(a, -theta/2))
    plus = add(eye(4), scale(a, theta/2))
    u = mm(plus, inverse(minus))
    assert mm(dag(u), u) == mm(u, dag(u)) == eye(4)
    return u


def verify():
    aa, bb, pairs = tangents()
    coeff_a = [[eye(4), a, scale(mm(a,a), Q(1,2))] for a in aa]
    coeff_b = [[eye(4), b, scale(mm(b,b), Q(1,2))] for b in bb]
    tc = [zeros(16) for _ in range(3)]
    for r in range(4):
        for s in range(4):
            w = (r+s) % 4
            kc = []
            for n in range(3):
                out = [Z]*16
                for j in range(n+1):
                    out = vecadd(out, kron_vec(column(coeff_a[s][j], w),
                                              column(coeff_b[r][n-j], w)))
                kc.append(out)
            for n in range(3):
                for j in range(n+1):
                    tc[n] = add(tc[n], scale(outer(kc[j], kc[n-j]), Q(1,4)))
    high = [5*w for w in range(4)]
    projector = [[C(int(i == j and i in high)) for j in range(16)]
                 for i in range(16)]
    assert tc[0] == projector
    assert tc[1] == zeros(16)
    assert all(t == dag(t) for t in tc)
    G = [[-tc[2][i][j] for j in high] for i in high]
    fourier = [[ROOTS[(u*k) % 4] / 2 for k in range(4)] for u in range(4)]
    assert mm(dag(fourier), fourier) == eye(4)
    H = [[C(x.re) for x in row] for row in fourier]
    J = [[C(x.im) for x in row] for row in fourier]
    assert G == add(scale(eye(4), Q(5,2)), scale(H, -1))
    H2 = mm(H, H)
    assert mm(H2, H) == H
    assert J == add(eye(4), scale(H2, -1))
    # exp(i*pi*H/2)=I-H^2+iH=i*F4^*.  This exact polynomial identity
    # fixes the phase endpoint without evaluating pi or an exponential.
    endpoint = add(J, scale(H, I))
    assert endpoint == scale(dag(fourier), I)
    assert mm(endpoint, fourier) == scale(eye(4), I)
    assert mm(dag(endpoint), endpoint) == eye(4)
    latin_overlap = sum((endpoint[w][w] for w in range(4)), Z) / 4
    assert latin_overlap.abs2() == Q(1,8)

    # The crossed matrix of endpoint acting on the Latin W support has
    # four 4-by-4 circulant blocks, entries endpoint[u,r+s]/4.
    X = zeros(16)
    for u in range(4):
        for r in range(4):
            for s in range(4):
                X[4*u+r][4*u+s] = endpoint[u][(r+s) % 4] / 4
    gram = mm(X, dag(X))
    assert sum((gram[i][i] for i in range(16)), Z) == ONE
    assert mm(gram, gram) == scale(gram, Q(1,4))
    # Gram positive by construction; trace one and G^2=G/4 certify
    # precisely four nonzero eigenvalues, all 1/4.
    rho_U = [[sum((endpoint[u][(r+s)%4]*endpoint[u][(rp+s)%4].conj()
                   for s in range(4) for u in range(4)), Z)/16
              for rp in range(4)] for r in range(4)]
    rho_V = [[sum((endpoint[u][(r+s)%4]*endpoint[u][(r+sp)%4].conj()
                   for r in range(4) for u in range(4)), Z)/16
              for sp in range(4)] for s in range(4)]
    rho_W = [[sum((endpoint[u][(r+s)%4]*endpoint[up][(r+s)%4].conj()
                   for r in range(4) for s in range(4)), Z)/16
              for up in range(4)] for u in range(4)]
    assert rho_U == rho_V == rho_W == scale(eye(4), Q(1,4))

    # A finite nonzero Cayley parameter gives exact complex-rational
    # unitaries and therefore exact complete B/C codeword families.
    theta = Q(1,10)
    us, vs = [cayley(a, theta) for a in aa], [cayley(b, theta) for b in bb]
    bfam, cfam = [], []
    for r in range(4):
        for s in range(4):
            w = (r+s) % 4
            bfam.append([us[s][q][w] if bs == s else Z
                         for bs in range(4) for q in range(4)])
            cfam.append([vs[r][p][w] if cr == r else Z
                         for p in range(4) for cr in range(4)])
    assert mm(bfam, dag(bfam)) == eye(16)
    assert mm(cfam, dag(cfam)) == eye(16)
    return {
        "status": "all exact Gaussian-rational checks passed",
        "arithmetic": "Python standard-library fractions.Fraction pairs",
        "dimension": 4, "target_dimension": 16,
        "tangent_pair_data": [
            {"v": v, "w": w, "frequency": m, "A": str(ac), "B": str(bc)}
            for v,w,m,ac,bc in pairs],
        "tangents_antihermitian_and_mean_zero": True,
        "T0_is_rank_four_projector": True,
        "T1_is_identically_zero": True,
        "effective_generator": [[str(x) for x in row] for row in G],
        "effective_generator_identity": "G=(5/2)I-Re(F4)",
        "fourier_real_part_cubic_identity": "H^3=H",
        "fourier_imaginary_part_identity": "Im(F4)=I-H^2",
        "phase_endpoint_identity": "exp(i*pi*H/2)=i*F4^*",
        "crossed_gram_identity": "(X X*)^2=(X X*)/4",
        "crossed_gram_trace": "1",
        "crossed_nonzero_squared_singular_values": {"1/4": 4},
        "endpoint_squared_overlap_with_original_Latin_state": "1/8",
        "endpoint_U_V_W_and_L_ranks": [4,4,4,4],
        "finite_cayley_parameter": str(theta),
        "finite_cayley_B_and_C_families_exactly_orthonormal": True,
        "analytic_consequence": "uniform dimension exponent delta must be at least 1/2-1/p",
        "unrestricted_helper_overlap_counterexample_claimed": False,
        "unrestricted_capacity_claimed": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_suffix(".json"))
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O: assertions must remain enabled.")
    result = verify()
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"],
                      "generator": result["effective_generator"],
                      "crossed_spectrum": result["crossed_nonzero_squared_singular_values"],
                      "output": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()
