#!/usr/bin/env python3
"""Bounded search beyond controlled product bases; no numerical proof claim."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import time

import numpy as np
from scipy.linalg import expm

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import audit_coherent_entropy_search as old


def domino(angles):
    e=np.eye(3)
    cols=[np.kron(e[:,1],e[:,1])]
    for theta,(side,fixed,i,j) in zip(angles,[(1,0,0,1),(1,2,1,2),(0,2,0,1),(0,0,1,2)]):
        v=np.cos(theta)*e[:,i]+np.sin(theta)*e[:,j]
        w=-np.sin(theta)*e[:,i]+np.cos(theta)*e[:,j]
        cols.extend([np.kron(e[:,fixed],x) if side else np.kron(x,e[:,fixed]) for x in (v,w)])
    u=np.array(cols,dtype=complex).T
    assert np.linalg.norm(u.conj().T@u-np.eye(9))<1e-12
    return u


def swapped(u):
    return u.reshape(3,3,9).transpose(1,0,2).reshape(9,9)


def optimize_a(a,b,c,iterations):
    us=[a,b,c]
    f,sw,sl,ks=old.evaluate(us,3)
    for it in range(iterations):
        k=ks[0]; norm=np.linalg.norm(k)**2
        if norm<1e-17: break
        step=.4
        accepted=False
        for _ in range(22):
            cand=[expm(-1j*step*k)@us[0],b,c]
            nf,nsw,nsl,_=old.evaluate(cand,3,gradient=False)
            if nf<=f-1e-5*step*norm:
                accepted=True; break
            step*=.5
        if not accepted: break
        change=f-nf;us=cand
        f,sw,sl,ks=old.evaluate(us,3)
        if change<1e-12:break
    return us[0],dict(objective=f,S_L=sl,S_W=sw,slack=f-4*np.log2(3),iterations=it+1,A_gradient_squared=float(np.linalg.norm(ks[0])**2))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--samples',type=int,default=1200)
    p.add_argument('--candidates',type=int,default=16)
    p.add_argument('--starts',type=int,default=3)
    p.add_argument('--iterations',type=int,default=350)
    p.add_argument('--seed',type=int,default=2026121421)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    rng=np.random.default_rng(args.seed);beg=time.monotonic()
    basic=domino(np.full(4,np.pi/4))
    candidates=[]
    for trial in range(args.samples):
        ba=np.full(4,np.pi/4) if trial%3 else rng.uniform(.05,np.pi/2-.05,4)
        ca=ba.copy() if trial%2 else ba+rng.normal(scale=.25,size=4)
        b=domino(ba);c=swapped(domino(ca))
        perm=np.arange(9)
        if trial%4==0:perm=rng.permutation(9)
        else:
            for _ in range(1+trial%4):
                i,j=rng.choice(9,2,replace=False);perm[i],perm[j]=perm[j],perm[i]
        c=c[:,perm]
        f,sw,sl,_=old.evaluate([np.eye(9),b,c],3,gradient=False)
        candidates.append(dict(trial=trial,f=f,sw=sw,b=b,c=c,ba=ba,ca=ca,perm=perm))
    # Both low initial objective and high pair correlation are informative.
    picks=sorted(candidates,key=lambda x:x['f'])[:args.candidates//2]
    picked={x['trial'] for x in picks}
    for x in sorted(candidates,key=lambda x:x['sw']):
        if x['trial'] not in picked:
            picks.append(x);picked.add(x['trial'])
        if len(picks)>=args.candidates:break
    rows=[];best=None
    for item in picks:
        for start in range(args.starts):
            a=np.eye(9,dtype=complex) if start==0 else old.haar(9,rng)
            a,row=optimize_a(a,item['b'],item['c'],args.iterations)
            row.update(trial=item['trial'],start=start,B_angles=item['ba'].tolist(),C_angles=item['ca'].tolist(),C_permutation=item['perm'].tolist())
            rows.append(row)
            if best is None or row['slack']<best['slack']:
                best=row
                np.savez(args.output.with_suffix('.npz'),A=a,B=item['b'],C=item['c'])
            print(json.dumps({k:row[k] for k in ('trial','start','slack','S_L','S_W','iterations')}),flush=True)
    baseline=[]
    for name,c in [('same',basic),('swapped',swapped(basic))]:
        a,row=optimize_a(np.eye(9,dtype=complex),basic,c,args.iterations)
        row['case']=name;baseline.append(row)
    report=dict(scope='Finite search over qutrit domino product bases with arbitrary A; no global-optimality or capacity claim.',seed=args.seed,samples=args.samples,candidates=len(picks),starts=args.starts,iteration_cap=args.iterations,elapsed_seconds=time.monotonic()-beg,best=best,rows=rows,baselines=baseline)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'best':best,'elapsed_seconds':report['elapsed_seconds']}),flush=True)


if __name__=='__main__':main()
