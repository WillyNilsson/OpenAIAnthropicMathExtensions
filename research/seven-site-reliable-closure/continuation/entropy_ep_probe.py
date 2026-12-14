#!/usr/bin/env python3
"""Probe a possible E_P >= I bound for separable two-qubit states.

Every reported S(AA') is the entropy of an actual purification; it is an
upper bound on E_P. A negative S(AA')-I refutes the proposed general bound.
Positive results prove nothing. This is separate from the GHZ problem.
"""
from __future__ import annotations

import json
from pathlib import Path
import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize


def entropy(rho):
    eig=np.linalg.eigvalsh((rho+rho.conj().T)/2)
    eig=eig[eig>1e-14]
    return float(-eig@np.log2(eig))


def marginals(rho):
    t=rho.reshape(2,2,2,2)
    return np.einsum('abcb->ac',t),np.einsum('abad->bd',t)


def haar(n,rng):
    q,r=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))
    return q*np.exp(-1j*np.angle(np.diag(r)))


def generator(x):
    h=np.diag(x[:4]).astype(complex);off=4
    for i in range(4):
        for j in range(i+1,4):
            h[i,j]=x[off]+1j*x[off+1];h[j,i]=h[i,j].conjugate();off+=2
    return h


def value(x,purifier,base):
    z=purifier@(expm(1j*generator(x))@base).T
    m=z.reshape(2,2,2,2).transpose(0,2,1,3).reshape(4,4)
    return entropy(m@m.conj().T)


def main():
    rng=np.random.default_rng(2026121431);rows=[];best=None
    output=Path(__file__).with_name('entropy_ep_probe_results.json')
    for trial in range(64):
        count=2 if trial<32 else 4
        vs=[]
        for _ in range(count):
            a=rng.normal(size=2)+1j*rng.normal(size=2);a/=np.linalg.norm(a)
            b=rng.normal(size=2)+1j*rng.normal(size=2);b/=np.linalg.norm(b)
            vs.append(np.kron(a,b))
        p=rng.dirichlet(np.ones(count))
        rho=sum(pi*np.outer(v,v.conj()) for pi,v in zip(p,vs))
        ev,evec=np.linalg.eigh(rho);purifier=evec*np.sqrt(np.maximum(ev,0))
        ra,rb=marginals(rho);mi=entropy(ra)+entropy(rb)-entropy(rho)
        for start in range(2):
            base=haar(4,rng)
            result=minimize(value,np.zeros(16),args=(purifier,base),method='BFGS',options={'gtol':1e-6,'maxiter':200})
            row={'trial':trial,'rank_bound':count,'start':start,'S_AC':float(result.fun),'I_AB':mi,'slack':float(result.fun-mi),'iterations':result.nit,'converged':bool(result.success)}
            rows.append(row)
            if best is None or row['slack']<best['slack']:
                best=row
                np.savez(output.with_suffix('.npz'),rho=rho,purification=purifier@(expm(1j*generator(result.x))@base).T,product_vectors=np.array(vs),probabilities=p)
                print(json.dumps(best),flush=True)
            if row['slack'] < -1e-5:
                output.write_text(json.dumps({'best':best,'rows':rows},indent=2)+'\n')
                return
    output.write_text(json.dumps({'best':best,'rows':rows},indent=2)+'\n')


if __name__=='__main__':main()
