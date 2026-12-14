#!/usr/bin/env python3
"""Independent finite-dimensional checks of the exact one-control identity.

These floating-point checks are sanity checks for the written proof; they
are not a replacement for it and do not test unrestricted entropy claims.
"""
from __future__ import annotations

import json
from pathlib import Path
import numpy as np


def entropy(rho):
    p=np.linalg.eigvalsh((rho+rho.conj().T)/2)
    if p.min() < -1e-10: raise AssertionError('nonpositive density matrix')
    p=p[p>1e-13]
    return float(-p@np.log2(p))


def reduce_pure(psi,dims,keep):
    rem=[i for i in range(len(dims)) if i not in keep]
    m=psi.reshape(dims).transpose(list(keep)+rem).reshape(int(np.prod([dims[i] for i in keep])),-1)
    return m@m.conj().T


def haar(n,rng):
    q,r=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))
    return q*np.exp(-1j*np.angle(np.diag(r)))


def check(dims,labels,p,a,b,c,case):
    k=len(p)
    psi=sum(np.sqrt(p[i])*np.kron(np.kron(a[:,i],b[:,i]),c[:,i]) for i in range(k))
    assert abs(np.linalg.norm(psi)-1)<1e-12
    ent=lambda keep:entropy(reduce_pure(psi,dims,keep))
    h=float(-p@np.log2(p));sl=ent([0,3,5]);sw=ent([3,4])
    sbq=ent([3]);scp=ent([4]);syl=ent([3,5])
    aa=[reduce_pure(a[:,i],dims[:2],[1]) for i in range(k)]
    cc=[reduce_pure(c[:,i],dims[4:],[0]) for i in range(k)]
    ea=sum(p[i]*entropy(aa[i]) for i in range(k))
    ec=sum(p[i]*entropy(cc[i]) for i in range(k))
    g=0.;j=sl-syl
    for s in sorted({s for s,t in labels}):
        inds=[i for i,(si,t) in enumerate(labels) if si==s]
        ps=sum(p[i] for i in inds)
        tau=sum((p[i]/ps)*np.kron(aa[i],cc[i]) for i in inds)
        cp=sum((p[i]/ps)*cc[i] for i in inds)
        g+=ps*(entropy(tau)-entropy(cp))
        conditional=np.zeros_like(psi).reshape(dims)
        conditional[:,:,s,:,:,:]=psi.reshape(dims)[:,:,s,:,:,:]/np.sqrt(ps)
        j+=ps*(entropy(reduce_pure(conditional,dims,[3,5]))-entropy(reduce_pure(conditional,dims,[0,3,5])))
    g-=ea
    qb=ent([3,4])+ent([2,4])-ent([4])-ent([2,3,4])
    qc=ent([3,4])+ent([3,5])-ent([3])-ent([3,4,5])
    lhs=sl+2*sw-h-sbq-scp-ea
    residual=lhs-g-j-qb-qc
    assert abs(residual)<1e-10,(case,residual)
    assert min(g,j,qb,qc,lhs)>-1e-10,(case,g,j,qb,qc,lhs)
    return dict(case=case,dimensions=dims,K=k,H_p=h,S_L=sl,S_W=sw,e_A=ea,e_C=ec,
                strengthened_slack=lhs,conditional_entropy_gap=g,decoding_gap=j,
                B_cmi=qb,C_cmi=qc,identity_residual=residual)


def main():
    rng=np.random.default_rng(2026121432);rows=[]
    configurations=[(2,2,2,2,2,2),(3,3,3,3,3,3),(3,3,2,3,2,3),(2,3,3,2,3,2)]
    for dims in configurations:
        ar,ass,bs,bq,cp,cr=dims
        available=[(s,t) for s in range(bs) for t in range(bq)]
        for trial in range(8):
            k=min(ar*ass,cp*cr,len(available))
            if trial%3: k=max(1,k-trial%3)
            inds=sorted(rng.choice(len(available),k,replace=False))
            labels=[available[i] for i in inds]
            p=np.full(k,1/k) if trial%2==0 else rng.dirichlet(np.ones(k))
            a=haar(ar*ass,rng)[:,:k];c=haar(cp*cr,rng)[:,:k]
            us={s:haar(bq,rng) for s in range(bs)}
            b=np.array([np.kron(np.eye(bs)[:,s],us[s][:,t]) for s,t in labels]).T
            rows.append(check(dims,labels,p,a,b,c,f'{dims}-{trial}'))
    report=dict(scope='Floating-point checks of a written exact identity; no numerical proof claim.',
                seed=2026121432,cases=len(rows),
                max_identity_error=max(abs(r['identity_residual']) for r in rows),
                minimum_cmi=min(min(r[x] for x in ('conditional_entropy_gap','decoding_gap','B_cmi','C_cmi')) for r in rows),
                rows=rows)
    output=Path(__file__).with_name('entropy_one_control_results.json')
    output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='rows'}))


if __name__=='__main__':main()
