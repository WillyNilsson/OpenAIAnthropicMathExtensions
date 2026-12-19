#!/usr/bin/env python3
"""Exact finite sanity checks for the generalized modular-rank obstruction.

Original test code by ChatGPT under Willy Nilsson's direction.
No Alpöge–Anonymous–Claude source is copied into this program.
The mathematical proof is in notes/modular_rank_extension.md.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial
from pathlib import Path
import json
import random
import sympy as sp


def matrix(a):
    return sp.Matrix([[sp.Rational(x.numerator, x.denominator) if isinstance(x, F)
                       else sp.Rational(x) for x in row] for row in a])


def frac(x):
    return F(int(sp.numer(x)), int(sp.denom(x)))


def floor(x: F) -> int:
    return x.numerator // x.denominator


def nearest(x: F) -> int:
    return floor(x + F(1, 2))


def check(a, R, q, *, detail=False):
    n = len(a)
    assert n > 0 and q >= 2
    a = [[F(x) for x in row] for row in a]
    Rm, Am = matrix(R), matrix(a)
    detR = int(Rm.det())
    residue = detR % q
    d = min(residue, q-residue)
    assert d > 0
    Z = [[nearest(F(R[i][j], q)-a[i][j]) for j in range(n)] for i in range(n)]
    E = [[F(R[i][j], q)-a[i][j]-Z[i][j] for j in range(n)] for i in range(n)]
    eps = max(abs(x) for row in E for x in row)
    B = max(abs(x) for row in a for x in row)
    r = Am.rank()
    det_scaled = int((Rm - q*matrix(Z)).det())
    det_perturbed = abs(frac((Am+matrix(E)).det()))
    lower = F(d, q**n)
    upper = factorial(n)*sum(F(comb(n,k))*B**k*eps**(n-k) for k in range(r+1))
    assert det_scaled % q == residue
    assert abs(det_scaled) >= d
    assert det_perturbed == F(abs(det_scaled), q**n)
    assert lower <= det_perturbed <= upper
    terms = []
    for k in range(n+1):
        for S in combinations(range(n), k):
            SS=set(S)
            mixed=matrix([a[i] if i in SS else E[i] for i in range(n)])
            value=frac(mixed.det())
            if k>r:
                assert value == 0
            assert abs(value) <= factorial(n)*B**k*eps**(n-k)
            terms.append(value)
    assert sum(terms) == frac((Am+matrix(E)).det())
    out={"n":n,"q":q,"rank":int(r),"B":str(B),"epsilon":str(eps),
         "residue_distance":d,"determinant_lower":str(lower),
         "determinant_actual":str(det_perturbed),"rank_expansion_upper":str(upper)}
    return out


def identity(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def main():
    rng=random.Random(20261215)
    cases=0
    examples=[]
    for q in (2,3,4,5,8):
        for M in (1,2,7,31,1000):
            block=[[F(1,q),F(M)], [F(1,q*q*M),F(1,q)]]
            result=check(block,identity(2),q)
            assert result["rank"]==1
            assert result["epsilon"]==str(F(1,q*q*M))
            examples.append(result)
            cases+=1
            if M in (2,31):
                A=[[F(0) for _ in range(4)] for _ in range(4)]
                for off in (0,2):
                    for i in range(2):
                        for j in range(2):
                            A[off+i][off+j]=block[i][j]
                result=check(A,identity(4),q)
                assert result["rank"]==2
                cases+=1
    for n in (1,2,3,4):
        for _ in range(24):
            q=rng.randrange(2,9)
            while True:
                R=[[rng.randrange(-2,3) for _ in range(n)] for _ in range(n)]
                if int(matrix(R).det())%q:
                    break
            rank_budget=rng.randrange(n+1)
            U=[[F(rng.randrange(-4,5),rng.randrange(1,6)) for _ in range(rank_budget)] for _ in range(n)]
            V=[[F(rng.randrange(-4,5),rng.randrange(1,6)) for _ in range(n)] for _ in range(rank_budget)]
            A=[[sum(U[i][k]*V[k][j] for k in range(rank_budget)) for j in range(n)] for i in range(n)]
            check(A,R,q)
            cases+=1
        for q in (2,3,5):
            R=identity(n)
            for eps in (F(0),F(1,64*n),F(1,1000*n)):
                A=[[F(R[i][j],q)+rng.randrange(-3,4)+eps*rng.choice((-1,0,1)) for j in range(n)] for i in range(n)]
                check(A,R,q)
                cases+=1
    receipt={"status":"all exact checks passed","cases":cases,
             "seed":20261215,"arithmetic":"Fraction and SymPy exact rational arithmetic",
             "checked":["determinant residue bound","rank-sensitive determinant upper bound",
                        "row multilinearity expansion","rank-one magnitude-necessity family"],
             "limits":"Finite checks validate code and examples, not a replacement for the general proof.",
             "rank_one_examples":examples}
    out=Path(__file__).with_name('modular_rank_checks.json')
    out.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({"status":receipt['status'],"cases":cases,"output":str(out)}))


if __name__=='__main__':
    main()
