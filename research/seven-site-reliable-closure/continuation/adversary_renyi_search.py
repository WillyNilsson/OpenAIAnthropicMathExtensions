#!/usr/bin/env python3
"""Targeted actual-GHZ Renyi diagnostics; finite optimizations are not proofs."""
from __future__ import annotations
import argparse,json,sys,time
from pathlib import Path
import numpy as np
from scipy.linalg import expm

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from audit_coherent_entropy_search import state,latin_seed,factor_seed,perturb,haar

def entropy_action(psi,keep,alpha):
    order=tuple(keep)+tuple(i for i in range(6) if i not in keep)
    mat=psi.transpose(order).reshape(psi.shape[0]**len(keep),-1)
    rho=mat@mat.conj().T
    if alpha==2:
        moment=float(np.real(np.vdot(rho,rho)))
        ent=-np.log2(moment)
        grad=-2*rho/(np.log(2)*moment)
    else:
        eig,vec=np.linalg.eigh((rho+rho.conj().T)/2)
        eig=np.maximum(eig,0)
        if alpha==1:
            ent=-sum(eig[eig>1e-14]*np.log2(eig[eig>1e-14]))
            weights=-np.log2(np.maximum(eig,1e-14))
        else:
            moment=sum(eig**alpha)
            ent=np.log2(moment)/(1-alpha)
            weights=alpha*eig**(alpha-1)/((1-alpha)*np.log(2)*moment)
        grad=(vec*weights)@vec.conj().T
    action=(grad@mat).reshape((psi.shape[0],)*6).transpose(np.argsort(order))
    return float(ent),action

def evaluate(us,d,alpha,gradient=True):
    psi=state(us,d)
    sl,al=entropy_action(psi,(0,3,5),alpha)
    sw,aw=entropy_action(psi,(3,4),alpha)
    ks=[]
    if gradient:
        x=psi.reshape((d*d,)*3);y=(al+2*aw).reshape((d*d,)*3)
        for site in range(3):
            order=(site,)+tuple(i for i in range(3) if i!=site)
            xx=x.transpose(order).reshape(d*d,-1); yy=y.transpose(order).reshape(d*d,-1)
            z=yy@xx.conj().T
            k=-1j*(z-z.conj().T);ks.append((k+k.conj().T)/2)
    return sl+2*sw,sl,sw,ks

def optimize(us,d,alpha,iterations):
    f,sl,sw,ks=evaluate(us,d,alpha)
    for step in range(iterations):
        norm=sum(np.linalg.norm(k)**2 for k in ks)
        if norm<1e-17:break
        size=.2;accepted=False
        for _ in range(20):
            cand=[expm(-1j*size*k)@u for k,u in zip(ks,us)]
            nf,nsl,nsw,_=evaluate(cand,d,alpha,False)
            if nf<=f-1e-5*size*norm:accepted=True;break
            size/=2
        if not accepted:break
        change=f-nf;us=cand
        f,sl,sw,ks=evaluate(us,d,alpha)
        if change<1e-13:break
    return us,dict(dimension=d,alpha=alpha,S_L=sl,S_W=sw,slack=f-4*np.log2(d),steps=step+1)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--dimensions',type=int,nargs='+',default=[2,3,4]);ap.add_argument('--alpha',type=float,default=2);ap.add_argument('--iterations',type=int,default=160);ap.add_argument('--output',type=Path)
    args=ap.parse_args();rng=np.random.default_rng(2026121409);rows=[];begin=time.monotonic()
    for d in args.dimensions:
        us=perturb(latin_seed(d),.4,rng)
        f,sl,sw,ks=evaluate(us,d,args.alpha)
        eps=1e-6
        nf,*_=evaluate([expm(-1j*eps*k)@u for k,u in zip(ks,us)],d,args.alpha,False)
        predicted=-sum(np.linalg.norm(k)**2 for k in ks)
        assert abs((nf-f)/eps-predicted)<1e-3*max(1,abs(predicted))
        for name,seed in [('latin',latin_seed(d)),('factor',factor_seed(d))]:
            for scale in [.03,.2,.7]:
                us,row=optimize(perturb(seed,scale,rng),d,args.alpha,args.iterations)
                row.update(seed_kind=name,scale=scale);rows.append(row);print(json.dumps(row),flush=True)
                if row['slack'] < -1e-6:
                    destination=Path(__file__).with_name(f'adversary_renyi_witness_D{d}_alpha{args.alpha:g}.npz')
                    np.savez(destination,A=us[0],B=us[1],C=us[2])
                    row['witness']=destination.name
    result=dict(scope='Targeted actual GHZ unitary optimization; no global minimum certificate.',seed=2026121409,elapsed_seconds=time.monotonic()-begin,rows=rows)
    if args.output:args.output.write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':main()
