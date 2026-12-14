#!/usr/bin/env python3
"""Finite diagnostics for a proposed crossed-cut functional-calculus bound.

This does not optimize LOCC or certify a rate. It checks actual locally
unitary encoded GHZ states and records numerical counterexamples to candidate
matrix inequalities, if found. All entropy and network claims are separate.
"""
import argparse
import json
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
from scipy.linalg import svdvals, expm


def haar(rng, n):
    q, r = np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))
    phases = np.diag(r)
    return q * (phases / np.abs(phases)).conj()


def flatten(state, d, left):
    rest = [i for i in range(6) if i not in left]
    return state.reshape((d,)*6).transpose(list(left)+rest).reshape(d**len(left),-1)


def unflatten(mat, d, left):
    order = list(left)+[i for i in range(6) if i not in left]
    return mat.reshape((d,)*6).transpose(np.argsort(order)).reshape(-1)


def encoded(rng, d, perturbation=None):
    k=d*d
    if perturbation is None:
        u=[haar(rng,k) for _ in range(3)]
    else:
        u=[np.zeros((k,k),complex) for _ in range(3)]
        for r in range(d):
            for s in range(d):
                i=r*d+s; w=(r+s)%d
                for a,row in enumerate([i,s*d+w,w*d+r]):u[a][row,i]=1
        for a in range(3):
            h=rng.normal(size=(k,k))+1j*rng.normal(size=(k,k))
            h=(h+h.conj().T)/(2*np.sqrt(k))
            u[a]=expm(1j*perturbation*h)@u[a]
    return np.einsum('ai,bi,ci->abc',*u,optimize=True).reshape(-1)/np.sqrt(k),u


def probe(d, seed, trials, perturbation=None):
    rng=np.random.default_rng(seed)
    rows=[]
    for trial in range(trials):
        state,us=encoded(rng,d,perturbation)
        mw=flatten(state,d,[3,4])
        rho=mw@mw.conj().T
        ev,vec=np.linalg.eigh(d*rho)
        ev=np.maximum(ev,0)
        coeff=vec.conj().T@mw
        pieces=np.array([flatten(unflatten(np.outer(vec[:,j],coeff[j]),d,[3,4]),d,[0,3,5]) for j in range(d*d)])
        original=pieces.sum(axis=0)
        first=np.einsum('j,jab->ab',ev,pieces)
        baseline=float(svdvals(first)[0]*d)
        assert baseline<=1+1e-10
        rational=[]
        for eps in [.3,.1,.03,.01,.003,.001]:
            filt=ev/(ev+eps)
            op=float(svdvals(np.einsum('j,jab->ab',filt,pieces))[0])
            rational.append({'epsilon':eps,'opnorm':op,'candidate_epsilon_times_D_opnorm':eps*d*op})
        best=0.0
        for _ in range(3):
            h=np.exp(2j*np.pi*rng.random(d*d))
            for step in range(12):
                mat=np.einsum('j,jab->ab',ev*h,pieces)
                uu,ss,vh=np.linalg.svd(mat,full_matrices=False)
                aa=uu[:,0]; bb=vh.conj().T[:,0]
                overlaps=np.einsum('a,jab,b->j',aa.conj(),pieces,bb)
                h=np.exp(-1j*np.angle(overlaps))
                best=max(best,float(np.sum(ev*np.abs(overlaps)))*d)
        rows.append({'dimension':d,'trial':trial,'latin_perturbation':perturbation,'normalization_error':float(abs(np.vdot(state,state)-1)),
                     'T_min':float(ev[0]),'T_max':float(ev[-1]),'D_times_first_power_opnorm':baseline,
                     'D_times_optimized_phase_opnorm':best,'rational_filters':rational})
    return rows


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output');ap.add_argument('--trials',type=int,default=5);ap.add_argument('--latin',action='store_true')
    args=ap.parse_args()
    rows=[]
    for d in [2,3,4]:
        for perturbation in ([1.,.3,.1,.03,.01] if args.latin else [None]):
            rows.extend(probe(d,20261214+d,args.trials,perturbation))
    result={'scope':'Finite crossed-cut matrix checks only; no LOCC optimum or asymptotic theorem.',
            'seed_rule':'20261214 + dimension','rows':rows,
            'max_phase_ratio':max(r['D_times_optimized_phase_opnorm'] for r in rows),
            'max_rational_ratio':max(t['candidate_epsilon_times_D_opnorm'] for r in rows for t in r['rational_filters'])}
    out=json.dumps(result,indent=2)
    if args.output:
        from pathlib import Path
        p=Path(args.output);p.parent.mkdir(parents=True,exist_ok=True);p.write_text(out+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='rows'}))


if __name__=='__main__': main()
