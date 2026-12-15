#!/usr/bin/env python3
"""Exact small-instance check of the ORIGINAL bounded-real to signed-cycle adapter.

No Alpöge source is copied. The source theorem is an external mathematical input;
this program tests the bit-plane compiler and its rounding bound, not that theorem.
Only Python's standard library is needed.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json, random

def pow2(e):
    return F(2**e) if e>=0 else F(1,2**(-e))

def contraction(tables,x,A,B):
    return sum(tables[0][x[0],a,c]*tables[1][x[1],a,d]*
               tables[2][x[2],b,d]*tables[3][x[3],b,c]
               for a,b,c,d in product(range(A),range(A),range(B),range(B)))

def quantize(tables,r):
    scale=2**r
    return [{i:F(int(v*scale),scale) for i,v in t.items()} for t in tables]

def bitplanes(tables,r,s):
    """Signed binary expansion at exponents -r,...,s, rounding toward zero."""
    planes=[]
    for t in tables:
        local=[]
        for e in range(-r,s+1):
            plane={i:(1 if v>=0 else -1)*((abs(int(v*2**r))>>(e+r))&1) for i,v in t.items()}
            if any(plane.values()):local.append((e,plane))
        planes.append(local)
    return planes

def compiled_value(planes,x,A,B):
    fractional=F(0);integer=0;count=0
    for selected in product(*planes):
        exponent=sum(t[0] for t in selected)
        val=contraction([t[1] for t in selected],x,A,B)
        if exponent<=0:
            fractional+=F(val,2**(-exponent));count+=1
        else:
            integer+=val*2**exponent
    return fractional,integer,count

def main():
    rng=random.Random(20261215);records=[];total=0
    # Full external-index check at N=1; sampled external-index checks at N=2,3.
    for N,p,r,s in [(1,0,2,1),(1,1,2,1),(2,0,3,1),(2,1,3,1),(2,2,3,1),(3,1,2,0)]:
        M=2**N;A=2**p;B=2**(N-p);bound=F(2**s)
        indices=list(product(range(M),range(A),range(B)))
        tables=[{i:F(rng.randint(-2**s*7,2**s*7),7) for i in indices} for _ in range(4)]
        # Ensure zero, both signs, and exact endpoint values are represented.
        for j,t in enumerate(tables):t[indices[j%len(indices)]]=[F(0),bound,-bound,F(1,7)][j]
        rounded=quantize(tables,r);planes=bitplanes(tables,r,s)
        xs=list(product(range(M),repeat=4)) if N==1 else [tuple(rng.randrange(M) for _ in range(4)) for _ in range(5)]
        max_error=F(0);signed_terms=0;integer_seen=False
        for x in xs:
            truth=contraction(tables,x,A,B);q=contraction(rounded,x,A,B)
            fractional,integer,count=compiled_value(planes,x,A,B)
            assert fractional+integer==q
            error=abs(truth-q)
            upper=4*M*M*bound**3*F(1,2**r)
            assert error<=upper
            assert count<=(r+s+1)**4
            max_error=max(max_error,error);signed_terms=max(signed_terms,count);integer_seen|=integer!=0;total+=1
        records.append({'N':N,'p':p,'fractional_bits':r,'magnitude_exponent':s,'external_tuples_checked':len(xs),
            'signed_terms':signed_terms,'allowed_terms':(r+s+1)**4,'integer_part_seen':integer_seen,
            'max_error_exact':str(max_error),'proven_uniform_error_bound':str(upper)})
    result={'status':'pass','exact_compiler_equalities_checked':total,'cases':records,
        'scope':'Exact finite checks of our compiler plus its error bound. This is not a check of the upstream tensor lower bound or an exhaustive asymptotic verification.'}
    out=Path(__file__).resolve().parents[1]/'data/dyadic_cycle_checks.json'
    out.write_text(json.dumps(result,indent=2));print(json.dumps(result,indent=2))

if __name__=='__main__':main()
