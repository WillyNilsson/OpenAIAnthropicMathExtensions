#!/usr/bin/env python3
"""Exact count-law evaluation of the parity-extreme type construction.

Pair law Q=diag(q), target r, singleton law q. The tilt gives diag(r),
so this stresses the diagonal-atom/lattice proof. Symmetrized count
probabilities are computed by finite sums, not sampled.
"""
from pathlib import Path
import itertools, json, math
import numpy as np
from scipy.special import gammaln, logsumexp, xlogy

def compositions(n,b):
    if b==1:
        yield (n,);return
    for i in range(n+1):
        for r in compositions(n-i,b-1):yield (i,)+r

def multi_log(counts,p):
    return gammaln(counts.sum(axis=-1)+1)-gammaln(counts+1).sum(axis=-1)+xlogy(counts,p).sum(axis=-1)

def evaluate(n,r,q):
    b=len(r);S=np.flatnonzero(r>0)
    small=np.array(list(compositions(n,len(S))),dtype=int)
    k=np.zeros((len(small),b),dtype=int);k[:,S]=small
    logP=multi_log(k,r)
    f=b+(n-b)%2;N=(n-f)//2
    logQ=np.full(len(k),-np.inf)
    for a0 in compositions(f,b):
        a=np.array(a0)
        residual=k-a
        valid=np.all(residual>=0,axis=1)&np.all(residual%2==0,axis=1)
        l=np.maximum(residual//2,0)
        pair=multi_log(l,q)
        single=float(multi_log(a,q))
        logQ=np.logaddexp(logQ,np.where(valid,pair+single,-np.inf))
    mixed=np.logaddexp(logQ,multi_log(k,q))-math.log(2)
    P=np.exp(logP)
    total=P.sum()
    D=float(np.dot(P/total,logP-mixed))
    J=.5*float(xlogy(r,r/q).sum())
    holes=float(P[~np.all(k%2==0,axis=1)].sum()) if n%2==0 else None
    return {"n":n,"singletons":f,"J":J,"relative_entropy":D,"remainder_D_minus_nJ":D-n*J,
            "target_mass_check":float(total),"pair_only_zero_support_target_mass":holes,
            "constructed_zero_support_target_mass":float(P[~np.isfinite(logQ)].sum())}

def main():
    q=np.array([.2,.3,.5])
    result={"scope":"Finite exact sums in the parity-extreme abstract pair-law construction; not a proof of the quantum type theorem.",
            "pair_law":"diag(q)","q":q.tolist(),"cases":[]}
    for r in [np.array([.5,.3,.2]),np.array([.7,.3,0.]),np.array([1.,0.,0.])]:
        rows=[evaluate(n,r,q) for n in [15,16,31,32,63,64,127,128,255,256,511,512]]
        assert max(abs(x["target_mass_check"]-1) for x in rows)<5e-11
        assert all(x["constructed_zero_support_target_mass"]==0 for x in rows)
        result["cases"].append({"r":r.tolist(),"rows":rows})
    Path(__file__).with_suffix(".json").write_text(json.dumps(result,indent=2)+"\n")
    for case in result["cases"]:
        print("r =",case["r"])
        for x in case["rows"]:
            print(x["n"],"remainder =",x["remainder_D_minus_nJ"],"unfilled target mass =",x["constructed_zero_support_target_mass"])

if __name__=="__main__":main()
