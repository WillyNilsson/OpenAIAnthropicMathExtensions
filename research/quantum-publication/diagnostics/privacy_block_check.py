#!/usr/bin/env python3
"""Exact check of the specified Rutkowski arXiv-v2 substitution.

This verifies the negative partial-transpose direction for that displayed
substitution, not a claim about all constructions or the journal's final text.
Only Python's standard library is used.
"""
from fractions import Fraction as Q
import json
import sys

if sys.flags.optimize:
    raise SystemExit("Run with assertions enabled")
from pathlib import Path


def index(L, n, ak, ash, bk, bsh):
    return ((ak*n+ash)*L+bk)*n+bsh


def build(L, n):
    size = (L*n)**2
    rho = [[Q(0) for _ in range(size)] for _ in range(size)]
    p, q = Q(n, n+L-1), Q(L-1, n+L-1)
    # gamma_0 = Phi_L on keys tensor I/n^2 on shields.
    for ash in range(n):
        for bsh in range(n):
            for i in range(L):
                for j in range(L):
                    rho[index(L,n,i,ash,i,bsh)][index(L,n,j,ash,j,bsh)] += p/(L*n*n)
    # Each gamma_ij has symmetric wrong-key vector and shield
    # b=(1/n)sum_x |xx><xx|; its mixture weight is q/binom(L,2).
    pairs = L*(L-1)//2
    for x in range(n):
        for i in range(L):
            for j in range(i+1,L):
                positions = [index(L,n,i,x,j,x), index(L,n,j,x,i,x)]
                for row in positions:
                    for col in positions:
                        rho[row][col] += q/(2*pairs*n)
    return rho, p, q


def partial_transpose(rho, L, n):
    d = L*n
    return [[rho[(i//d)*d+j%d][(j//d)*d+i%d]
             for j in range(d*d)] for i in range(d*d)]


def check(L, n):
    rho, p, q = build(L,n)
    size=len(rho)
    assert sum(rho[i][i] for i in range(size)) == 1
    assert all(rho[i][j] == rho[j][i] for i in range(size) for j in range(size))
    pt=partial_transpose(rho,L,n)
    assert partial_transpose(pt,L,n) == rho
    # v=|0,1> is in ker b. Embed (v,-v) in the two wrong-key
    # sectors. Work with its unnormalized rational coordinates.
    row1=index(L,n,0,0,1,1)
    row2=index(L,n,1,0,0,1)
    rayleigh=(pt[row1][row1]+pt[row2][row2]-pt[row1][row2]-pt[row2][row1])/2
    predicted=-p/(L*n*n)
    assert rayleigh == predicted < 0
    return {'key_dimension':L,'local_shield_dimension':n,
            'p':str(p),'q':str(q),
            'displayed_A4_rayleigh':str(-p/(n*n)),
            'normalized_full_state_PT_rayleigh':str(rayleigh)}


report={'status':'PASS','arithmetic':'fractions.Fraction',
        'scope':'Negative partial-transpose witness for the specified arXiv:1410.0378v2 Appendix B substitution; no blanket claim about other constructions or journal corrections.',
        'cases':[check(L,n) for L in (2,3,4) for n in (2,3)]}
print(json.dumps(report,indent=2))
