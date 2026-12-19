"""Finite diagnostics for Rare returns across different scales. Python 3.10+ and SymPy.
All comparisons involving recurrence signs and linear dependence are exact.
These diagnostics do not establish asymptotic statements.
"""
from fractions import Fraction
from itertools import product, combinations
from math import comb, factorial, prod
import json
from pathlib import Path
import random

import sympy as sp

rng = random.Random(382)
out = {}


def multi(d, r):
    if not r:
        yield (d,)
    else:
        for i in range(d + 1):
            for tail in multi(d - i, r - 1):
                yield (i,) + tail


def quotient_checks():
    # A row in the ordinary monomial basis, a column in the error basis.
    # After projecting to a subset of rows, T_i != 0 just rescales rows and
    # columns. Thus T_i = 1 gives the exact generic pivot set for these tests.
    seen = 0
    for r, max_d in [(1, 5), (2, 3), (3, 2)]:
        ws = [Fraction(1)] + [Fraction(-2*i, r*(r+1)) for i in range(1, r+1)]
        def weight(v):
            return sum(x*y for x,y in zip(ws, v))
        for d in range(1, max_d+1):
            full = sorted(multi(d, r), key=lambda v: (weight(v), v))
            def coeff(c, a):
                if any(c[i]>a[i] for i in range(1,r+1)):
                    return 0
                return prod(comb(a[i],c[i]) * (-1)**(a[i]-c[i]) for i in range(1,r+1))
            mat = sp.Matrix([[coeff(c, a) for a in full] for c in full])
            assert abs(mat.det())==1
            L = len(full)
            for s in range(1,L+1):
                for rows in combinations(range(L), s):
                    piv = mat.extract(rows, range(L)).rref()[1]
                    selected = {full[j] for j in piv}
                    assert len(selected)==s
                    for a in selected:
                        if a[0]:
                            for j in range(1,r+1):
                                b = list(a)
                                b[0] -= 1
                                b[j] += 1
                                assert tuple(b) in selected
                    w = sum(weight(v) for v in selected)
                    assert (w < 0 if s<L else w == 0)
                    seen += 1
    out['quotients_tested'] = seen
    print('Lemma 2 coordinate quotients passed',seen)


def general_quotients():
    # Use the rational function field in T to include noncoordinate quotients.
    from sympy.polys.matrices import DomainMatrix
    seen = 0
    for r, d in [(1,3),(1,4),(2,2),(3,1)]:
        T = sp.symbols('t0:'+str(r))
        ws = [Fraction(1)] + [Fraction(-2*i, r*(r+1)) for i in range(1, r+1)]
        def weight(v):
            return sum(x*y for x,y in zip(ws, v))
        full = sorted(multi(d, r), key=lambda v: (weight(v), v))
        def coeff(c, a):
            if any(c[i]>a[i] for i in range(1,r+1)):
                return 0
            return prod(comb(a[i],c[i]) * (-T[i-1])**(a[i]-c[i]) for i in range(1,r+1))
        M = sp.Matrix([[coeff(c, a) for a in full] for c in full])
        L = len(full)
        for s in range(1,L):
            for _ in range(6):
                q = sp.eye(s).row_join(sp.Matrix(s,L-s,lambda i,j: rng.randint(-3,3)))
                q = q[:,rng.sample(range(L),L)]
                pivots=DomainMatrix.from_Matrix(q*M).to_field().rref()[1]
                selected={full[j] for j in pivots}
                assert len(selected)==s
                assert sum(weight(v) for v in selected)<0
                for a in selected:
                    if a[0]:
                        for j in range(1,r+1):
                            v=list(a)
                            v[0]-=1
                            v[j]+=1
                            assert tuple(v) in selected
                seen += 1
    out['general_quotients_tested'] = seen
    print('Lemma 2 seeded symbolic quotients passed',seen)


def products():
    count = 0
    for d in range(2,7):
        a = 3
        def P(t):
            return a*t**d + 2*t**(d-1) - t + 5
        def difference(t,h,k):
            return sum((-1)**(k-j)*comb(k,j)*P(t+j*h) for j in range(k+1))
        for _ in range(60):
            fs = [rng.randrange(20) for _ in range(d)]
            t, h = rng.randrange(1,1000), rng.randrange(1,50)
            mix = sum((-1)**(d-sum(bits))*P(t+sum(x*y for x,y in zip(bits,fs)))
                      for bits in product([0,1],repeat=d))
            assert mix == factorial(d)*a*prod(fs)
            assert difference(t,h,d) == factorial(d)*a*h**d
            assert difference(t+fs[0],h,d-1)-difference(t,h,d-1) == factorial(d)*a*h**(d-1)*fs[0]
            count += 1
    out['mixed_differences_tested'] = count
    print('Sections 22 and 32 finite difference tests passed',count)


def mul(z, w):
    a,b = z
    c,d = w
    return (a*c-b*d, a*d+b*c)


def zpow(z, n):
    res = (1,0)
    while n:
        if n%2:
            res=mul(res,z)
        n //= 2
        if n:
            z=mul(z,z)
    return res


def marker(n):
    v = 5**n
    inner = 1025*v - 2*n*(v-zpow((3,4),n)[0])
    assert inner%2 == 1
    return inner << (2*n)


def hits_and_pairs():
    n, q = 110351, 61
    u, v = marker(n), marker(n+q)
    assert u>0 and v>0
    assert (v+n+q)-v-(u+n)+u == q
    out['four_terms'] = [n,n+q,q]
    print('Section 7 positive markers and exact four-term output passed',n,n+q,q)
    z = w = (1,0)
    a = b = 1
    hits=[[],[],[]]
    N=3000
    for n in range(1,N+1):
        a *= 5
        b *= 13
        z = mul(z,(3,4))
        w = mul(w,(5,12))
        num = z[0]*b + w[0]*a - a*b
        vals = [1025*a - 2*n*(a-z[0]), 1025*b - 2*n*(b-w[0]), (a*b)**2-2*n*num**2]
        for j, v in enumerate(vals):
            assert v%2==1
            assert (v>0) == ((v<<(2*n))+n>0)
            if v>0 and n>=1000:
                hits[j].append(n)
    out['hits_in_1000_to_3000'] = {name:len(H) for H,name in zip(hits,['first','second','curve'])}
    print('Sections 23 and 30 late hits in the sample',list(map(len,hits)))
    def diffs(H):
        return {x-y:(x,y) for x in H for y in H}
    def outputs(A,B):
        F,G = diffs(A), diffs(B)
        examples = {}
        for h in range(1,31):
            for k in sorted(F, key=lambda x:(abs(x),x)):
                if h-k in G:
                    a,b = F[k]
                    c,d = G[h-k]
                    assert a-b+c-d==h
                    examples[str(h)]=[a,b,c,d]
                    break
        return examples
    for name,i,j in [('linear_union',0,1),('curve',2,2)]:
        out[name] = outputs(hits[i], hits[j])
        print('Representations among 1 to 30 using sampled index differences',name,len(out[name]))
        assert len(out[name])>0


if __name__ == '__main__':
    quotient_checks()
    products()
    general_quotients()
    hits_and_pairs()
    Path('examples.json').write_text(json.dumps(out, indent=2, sort_keys=True)+'\n')
