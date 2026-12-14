#!/usr/bin/env python3
"""Verify the explicit partial-SWAP spectra against actual six-port states."""
from __future__ import annotations
import json,sys
from pathlib import Path
import numpy as np
from entropy_symmetric_search import partial_swap

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import audit_coherent_entropy_search as old


def formula(d,angles):
    a,b,c=angles
    ca,cb,cc=np.cos(angles);sa,sb,sc=np.sin(angles)
    u=np.array([ca*cb*cc-1j*sa*sb*sc,
                1j*sa*cb*cc-ca*sb*sc,
                1j*ca*sb*cc-sa*cb*sc,
                1j*ca*cb*sc-sa*sb*cc])
    w=abs(u)**2;v=sum(u[1:])
    l=[abs(u[0]+v/d)**2]+[abs(v/d)**2]*(d-1)
    for wi in w[1:]:l.extend([wi/d**2]*(d*(d-1)))
    l.extend([0.]*(d**3-len(l)))
    q=sb**2*cc**2+cb**2*sc**2
    ww=[q/d+(1-q)/d**2]*d+[(1-q)/d**2]*(d*(d-1))
    return np.sort(l),np.sort(ww),w,q


def spectrum(psi,keep):
    rem=tuple(i for i in range(6) if i not in keep)
    d=psi.shape[0];m=psi.transpose(keep+rem).reshape(d**len(keep),-1)
    return np.sort(np.maximum(np.linalg.eigvalsh(m@m.conj().T),0))


def entropy(p):
    p=p[p>1e-14];return float(-p@np.log2(p))


def main():
    rows=[];rng=np.random.default_rng(2026121503)
    angles=[(0,0,0),(0,np.pi/2,0),(.3,.3,.3),(-.4,.4,0),(.1,.4,1.1)]
    angles.extend(tuple(a) for a in rng.uniform(-np.pi,np.pi,(7,3)))
    for d in [2,3,4]:
        for ts in angles:
            us=[partial_swap(d,t)@u for t,u in zip(ts,old.factor_seed(d))]
            psi=old.state(us,d);actual_l=spectrum(psi,(0,3,5));actual_w=spectrum(psi,(3,4))
            predicted_l,predicted_w,w,q=formula(d,ts)
            err=max(np.max(abs(actual_l-predicted_l)),np.max(abs(actual_w-predicted_w)))
            assert err<1e-12
            slack=entropy(actual_l)+2*entropy(actual_w)-4*np.log2(d)
            lower=2*(w[1]-(1-w[0])/d)*np.log2(d)
            assert slack>=lower-1e-11
            rows.append(dict(D=d,angles=list(ts),spectral_error=float(err),slack=slack,proved_lower_bound=lower))
    result=dict(scope='Numerical check of exact algebraic spectral formulas; the entropy estimate has a written proof.',
                seed=2026121503,cases=len(rows),max_spectral_error=max(r['spectral_error'] for r in rows),rows=rows)
    Path(__file__).with_name('entropy_partial_swap_results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='rows'}))


if __name__=='__main__':main()
