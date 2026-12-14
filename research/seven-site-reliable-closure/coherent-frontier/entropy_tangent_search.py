#!/usr/bin/env python3
"""Second-variation test at the nonflat D=4 mode-sharing equality state.

Project local-unitary tangent directions onto the common kernel of the
first-order rank-creating blocks for L and W. Search the finite Hessian
there. Any negative direction must then be checked at actual unitary
states; an inconclusive/nonnegative Hessian is not a global proof.
"""
from __future__ import annotations

import json,sys,time
from pathlib import Path
import numpy as np
from scipy.linalg import expm
from entropy_mode_rotation_search import mode_seed

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import audit_coherent_entropy_search as old


def basis_matrices(meta,coefs,m=16):
    hs=[np.zeros((m,m),complex) for _ in range(3)]
    for (site,i,j,kind),v in zip(meta,coefs):
        if kind=='diag':hs[site][i,i]+=v
        elif kind=='real':
            hs[site][i,j]+=v/np.sqrt(2);hs[site][j,i]+=v/np.sqrt(2)
        else:
            hs[site][i,j]+=-1j*v/np.sqrt(2);hs[site][j,i]+=1j*v/np.sqrt(2)
    return hs


def gradient_coords(meta,us,ks):
    enc=[u.conj().T@k@u for u,k in zip(us,ks)]
    out=[]
    for site,i,j,kind in meta:
        if kind=='diag':out.append(-enc[site][i,i].real)
        elif kind=='real':out.append(-np.sqrt(2)*enc[site][i,j].real)
        else:out.append(np.sqrt(2)*enc[site][i,j].imag)
    return np.array(out)


def main():
    root=Path(__file__).parent;beg=time.monotonic();us=mode_seed();d=4;m=16
    psi=old.state(us,d);perms=[np.argmax(abs(u),axis=0) for u in us]
    meta=[(0,i,i,'diag') for i in range(m)]
    for site in range(3):
        for i in range(m):
            for j in range(i+1,m):
                meta.extend([(site,i,j,'real'),(site,i,j,'imag')])
    n=len(meta);S=np.zeros((n,m**3),complex);supports=[]
    for g,(site,i,j,kind) in enumerate(meta):
        terms=[]
        if kind=='diag':
            coords=[p[i] for p in perms];idx=np.ravel_multi_index(tuple(coords),(m,m,m))
            terms=[(idx,-1j/np.sqrt(m))]
        else:
            # H_ij contributes to the input label j, and vice versa.
            for dest,source in [(i,j),(j,i)]:
                coords=[p[source] for p in perms];coords[site]=perms[site][dest]
                idx=np.ravel_multi_index(tuple(coords),(m,m,m))
                h=1/np.sqrt(2) if kind=='real' else (-1j if dest==i else 1j)/np.sqrt(2)
                terms.append((idx,-1j*h/np.sqrt(m)))
        for idx,value in terms:S[g,idx]=value
        supports.append(terms)
    assert np.max(abs(np.real(S@S.conj().T)-np.eye(n)/m))<1e-14
    gram=np.zeros((n,n));ranks={}
    for name,keep,weight in [('L',(0,3,5),1),('W',(3,4),2)]:
        perm=keep+tuple(i for i in range(6) if i not in keep)
        shape=(d**len(keep),d**(6-len(keep)))
        base=psi.transpose(perm).reshape(shape)
        left,sv,right=np.linalg.svd(base,full_matrices=False)
        rank=int(np.count_nonzero(sv>1e-10));ranks[name]=rank
        left=left[:,:rank];right=right[:rank].conj().T
        x=S.reshape((n,)+(d,)*6).transpose((0,)+tuple(i+1 for i in perm)).reshape((n,)+shape)
        leak=x-np.einsum('ir,grj->gij',left,np.einsum('ri,gij->grj',left.conj().T,x,optimize=True),optimize=True)
        leak-=np.einsum('gir,rj->gij',np.einsum('gij,jr->gir',leak,right,optimize=True),right.conj().T,optimize=True)
        leak=leak.reshape(n,-1)
        order=np.arange(m**3).reshape((d,)*6).transpose(perm).reshape(-1)
        inverse=np.argsort(order)
        for g,terms in enumerate(supports):
            gram[g]+=weight*np.real(sum(value.conjugate()*leak[:,inverse[idx]] for idx,value in terms))
    gram=(gram+gram.T)/2
    ev,q=np.linalg.eigh(gram);null=q[:,ev<1e-10];r=null.shape[1]
    f0,sw0,sl0,ks0=old.evaluate(us,d)
    print(json.dumps({'tangent_dimension':n,'leak_nullity':r,'ranks':ranks,'base_slack':f0-8,
                      'max_base_gradient':float(np.max(abs(gradient_coords(meta,us,ks0)))),
                      'smallest_nonzero_leak_eigenvalue':float(ev[ev>=1e-10].min())}),flush=True)
    results=[]
    for eps in [3e-4,1e-4]:
        hess=np.zeros((r,r))
        for j in range(r):
            hs=basis_matrices(meta,null[:,j])
            plus=[u@expm(-1j*eps*h) for u,h in zip(us,hs)]
            minus=[u@expm(1j*eps*h) for u,h in zip(us,hs)]
            kp=old.evaluate(plus,d)[3];km=old.evaluate(minus,d)[3]
            # Reference generators are on the right, so project in the
            # current right coordinates; [H_j,H_i] contributes only base gradient.
            gp=gradient_coords(meta,plus,kp);gm=gradient_coords(meta,minus,km)
            hess[:,j]=null.T@(gp-gm)/(2*eps)
        asym=float(np.linalg.norm(hess-hess.T))
        hess=(hess+hess.T)/2
        vals,vecs=np.linalg.eigh(hess)
        coefs=null@vecs[:,0];hs=basis_matrices(meta,coefs)
        checks=[]
        for step in [.1,.03,.01,.003,.001]:
            cand=[u@expm(-1j*step*h) for u,h in zip(us,hs)]
            f,sw,sl,_=old.evaluate(cand,d,gradient=False)
            checks.append(dict(step=step,S_L=sl,S_W=sw,slack=f-8))
            if f<8-1e-8:np.savez(root/'entropy_tangent_negative.npz',A=cand[0],B=cand[1],C=cand[2])
        row=dict(epsilon=eps,asymmetry_norm=asym,minimum_hessian_eigenvalue=float(vals[0]),
                 lowest_eigenvalues=vals[:20].tolist(),checks=checks)
        results.append(row);print(json.dumps(row),flush=True)
        np.savez(root/'entropy_tangent_direction.npz',H_A=hs[0],H_B=hs[1],H_C=hs[2])
    report=dict(scope='Numerical tangent-kernel/Hessian diagnostic at one structured equality state; no local or global proof.',
                D=d,tangent_dimension=n,leak_nullity=r,ranks=ranks,
                leak_spectrum=ev.tolist(),results=results,elapsed_seconds=time.monotonic()-beg)
    (root/'entropy_tangent_results.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':main()
