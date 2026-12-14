#!/usr/bin/env python3
"""Structured partial-swap and paired-rotation tests beyond controlled B/C.

All three families are verified unitary. A is optimized while B/C remain
in the displayed structural family. A positive attained slack is not a
certificate of the global inequality.
"""
from __future__ import annotations

import argparse,json,sys,time
from pathlib import Path
import numpy as np
from scipy.linalg import expm

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import audit_coherent_entropy_search as old


def swap(d):
    return np.eye(d*d).reshape(d,d,d*d).transpose(1,0,2).reshape(d*d,d*d)


def partial_swap(d,t):
    return np.cos(t)*np.eye(d*d)+1j*np.sin(t)*swap(d)


def paired_rotation(d,t,phases):
    u=np.eye(d*d,dtype=complex);i=0
    for r in range(d):
        for s in range(r+1,d):
            x,y=r*d+s,s*d+r
            c,ss=np.cos(t),np.sin(t);z=np.exp(1j*phases[i]);i+=1
            u[x,x]=u[y,y]=c;u[x,y]=z*ss;u[y,x]=-z.conjugate()*ss
    return u


def optimize_a(a,b,c,d,iterations):
    us=[a,b,c];f,sw,sl,ks=old.evaluate(us,d)
    for it in range(iterations):
        k=ks[0];norm=np.linalg.norm(k)**2
        if norm<1e-16:break
        step=.35;accepted=False
        for _ in range(24):
            cand=[expm(-1j*step*k)@us[0],b,c]
            nf,nsw,nsl,_=old.evaluate(cand,d,gradient=False)
            if nf<=f-1e-5*step*norm:
                accepted=True;break
            step*=.5
        if not accepted:break
        change=f-nf;us=cand
        f,sw,sl,ks=old.evaluate(us,d)
        if change<1e-12:break
    return us[0],dict(S_L=sl,S_W=sw,slack=f-4*np.log2(d),iterations=it+1,
                      A_gradient_squared=float(np.linalg.norm(ks[0])**2))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dimensions',type=int,nargs='+',default=[2,3,4])
    parser.add_argument('--iterations',type=int,default=300)
    parser.add_argument('--seed',type=int,default=2026121501)
    args=parser.parse_args();rng=np.random.default_rng(args.seed);rows=[];best=None
    started=time.monotonic();root=Path(__file__).parent
    angles=[(.1,1.47),(.3,1.27),(.5,1.07),(.785,.785),(.3,.3),(.5,.8)]
    for d in args.dimensions:
        seed=old.factor_seed(d)
        for family in ['partial_swap','paired_real','paired_correlated','paired_independent']:
            for tb,tc in angles:
                count=d*(d-1)//2
                phases=np.zeros(count) if family=='paired_real' else rng.uniform(-np.pi,np.pi,count)
                phases_c=phases if family=='paired_correlated' else rng.uniform(-np.pi,np.pi,count)
                if family=='partial_swap':
                    b=partial_swap(d,tb)@seed[1];c=partial_swap(d,tc)@seed[2]
                else:
                    b=paired_rotation(d,tb,phases)@seed[1]
                    c=paired_rotation(d,tc,phases_c if family!='paired_real' else phases)@seed[2]
                for u in [b,c]:
                    assert np.linalg.norm(u.conj().T@u-np.eye(d*d))<1e-12
                for start in range(3):
                    a=np.eye(d*d,dtype=complex) if start==0 else (swap(d) if start==1 else old.haar(d*d,rng))
                    a,row=optimize_a(a,b,c,d,args.iterations)
                    row.update(D=d,family=family,theta_B=tb,theta_C=tc,start=start)
                    rows.append(row)
                    if best is None or row['slack']<best['slack']:
                        best=row
                        np.savez(root/'entropy_symmetric_best.npz',A=a,B=b,C=c)
                    if row['slack'] < -1e-7:
                        print('NEGATIVE',json.dumps(row),flush=True)
                    if start==2:print(json.dumps(row),flush=True)
                report=dict(scope='Bounded structured search; no global-optimality claim.',seed=args.seed,
                            elapsed_seconds=time.monotonic()-started,best=best,rows=rows)
                (root/'entropy_symmetric_results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'best':best,'cases':len(rows),'elapsed_seconds':time.monotonic()-started}),flush=True)


if __name__=='__main__':main()
