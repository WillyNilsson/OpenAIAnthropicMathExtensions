#!/usr/bin/env python3
"""Check the crossed Gram identity with a nonempty common complement.
Complex mixed inputs, 2/3 laboratories, heterogeneous dimensions, separated
two-site blocks, and non-Hermitian residual local matrices are included.
This is finite floating-point algebra, not the asymptotic theorem.
"""
from pathlib import Path
import itertools, json, math
import numpy as np
from contextlib import nullcontext
try:
    from threadpoolctl import threadpool_limits
except ImportError:
    def threadpool_limits(limits=None):
        return nullcontext()

def tensor_power(a, n):
    out = np.ones((1, 1), dtype=complex)
    for _ in range(n):
        out = np.kron(out, a)
    return out

def psd_power(a, p):
    w, u = np.linalg.eigh((a + a.conj().T) / 2)
    if p < 0 and w.min() <= 0:
        raise ValueError("An inverse power requires positive definiteness")
    return (u * np.maximum(w, 0) ** p) @ u.conj().T

def covariance(d, k):
    dim = d**k
    tuples = list(itertools.product(range(d), repeat=k))
    index = {x: j for j, x in enumerate(tuples)}
    total = np.zeros((dim, dim))
    for p in itertools.permutations(range(k)):
        seen = set()
        cycles = 0
        for i in range(k):
            if i not in seen:
                cycles += 1
                j = i
                while j not in seen:
                    seen.add(j)
                    j = p[j]
        for col, x in enumerate(tuples):
            row = index[tuple(x[p[j]] for j in range(k))]
            total[row, col] += d**cycles
    c = math.comb(k + d*d - 1, d*d - 1)
    return total / (math.factorial(k) * c), c

def insertion(t, n, sites):
    """Map z to z_sites tensor t_complement, then group rows and ancillas."""
    d, r = t.shape
    k = len(sites)
    other = [j for j in range(n) if j not in sites]
    out = np.zeros((d**n, r**n, d**k * r**k), dtype=complex)
    for a in itertools.product(range(d), repeat=n):
        pa = np.ravel_multi_index(a, (d,) * n)
        za = np.ravel_multi_index(tuple(a[j] for j in sites), (d,) * k)
        for e in itertools.product(range(r), repeat=n):
            pe = np.ravel_multi_index(e, (r,) * n)
            ze = np.ravel_multi_index(tuple(e[j] for j in sites), (r,) * k)
            weight = np.prod([t[a[j], e[j]] for j in other])
            out[pa, pe, za * r**k + ze] = weight
    return out

def block_permutation(x, d, n, sites, others):
    order = list(sites) + list(others)
    axes = order + [n + j for j in order]
    z = x.reshape((d,) * (2*n)).transpose(axes)
    k = len(sites)
    return z.reshape(d**k, d**(n-k), d**k, d**(n-k))

rng=np.random.default_rng(2026121408)

def kron_all(xs):
    a=np.ones((1,1),complex)
    for x in xs:a=np.kron(a,x)
    return a

def labs_to_columns(x,dims,n):
    m=len(dims);shape=tuple(d for d in dims for _ in range(n))
    ax=[i*n+c for c in range(n) for i in range(m)]
    return x.reshape(shape*2).transpose(ax+[n*m+j for j in ax]).reshape(x.shape)

def block_array(x,d,n,S,S2):
    rest=[j for j in range(n) if j not in S and j not in S2]
    order=list(S)+list(S2)+rest;k=len(S)
    q,t=d**k,d**(n-2*k)
    return x.reshape((d,)*2*n).transpose(order+[n+j for j in order]).reshape(q,q,t,q,q,t)

def main():
    report={"scope":"Finite complex matrix identities with nonempty complement only","cases":[]}
    with threadpool_limits(limits=1):
        for dims,n,S,S2,r in [
            ((2,2),3,(0,),(2,),3),
            ((2,2),4,(0,),(3,),2),
            ((2,2),5,(0,3),(1,4),1),
            ((2,2,2),3,(0,),(2,),1),
            ((2,3),3,(0,),(1,),1),
            ((2,3),3,(0,),(2,),2)]:
            k=len(S);D=math.prod(dims)
            for trial in range(6):
                T=rng.normal(size=(D,r))+1j*rng.normal(size=(D,r));T/=np.linalg.norm(T)
                O=T@T.conj().T
                Xs=[];Gs=[];Js=[]
                for d in dims:
                    g=rng.normal(size=(d**n,d**n))+1j*rng.normal(size=(d**n,d**n))
                    x=g.conj().T@g;x/=np.linalg.norm(x)
                    Xs.append(x);Gs.append(psd_power(x,.5))
                    cov,_=covariance(d,k);Js.append(psd_power(cov,-.5))
                G=labs_to_columns(kron_all(Gs),dims,n)
                X=labs_to_columns(kron_all(Xs),dims,n)
                J=labs_to_columns(kron_all(Js),dims,k)
                Jp=np.kron(J,np.eye(r**k))
                ES=insertion(T,n,S);ES2=insertion(T,n,S2)
                VS=np.einsum('ab,bcq->acq',G,ES).reshape(D**n*r**n,-1)
                VS2=np.einsum('ab,bcq->acq',G,ES2).reshape(D**n*r**n,-1)
                actual=np.trace(Jp@VS.conj().T@VS2)
                xa=block_array(X,D,n,S,S2)
                Z=np.einsum('da,abucdv->bucv',J,xa).reshape(D**(n-k),D**(n-k))
                Op=tensor_power(O,n-k)
                expected=np.trace(Op@Z)
                Zs=[];norm_error=0.;nonhermiticity=0.
                for d,xi,ji in zip(dims,Xs,Js):
                    xx=block_array(xi,d,n,S,S2)
                    zi=np.einsum('da,abucdv->bucv',ji,xx).reshape(d**(n-k),d**(n-k))
                    Zs.append(zi)
                    W=xx.transpose(0,4,1,2,3,5).reshape(d**(2*k),-1)
                    margin=W@W.conj().T
                    val=np.vdot(ji.ravel(),margin@ji.ravel()).real
                    norm_error=max(norm_error,abs(val-np.linalg.norm(zi)**2))
                    nonhermiticity=max(nonhermiticity,np.linalg.norm(zi-zi.conj().T)/np.linalg.norm(zi))
                factored=labs_to_columns(kron_all(Zs),dims,n-k)
                rest=[j for j in range(n) if j not in S]
                xd=block_permutation(X,D,n,S,rest)
                zd=np.einsum('ca,abcd->bd',J,xd)
                diag_expected=r**k*np.trace(Op@zd)
                diag_actual=np.trace(Jp@VS.conj().T@VS)
                row={"dims":dims,"n":n,"S":S,"S2":S2,"purifier":r,
                     "cross_error":float(abs(actual-expected)),
                     "diagonal_error":float(abs(diag_actual-diag_expected)),
                     "factorization_error":float(np.linalg.norm(Z-factored)),
                     "local_norm_identity_error":float(norm_error),
                     "residual_nonhermiticity":float(nonhermiticity),
                     "wrong_conjugation_error":float(abs(actual-np.trace(Op.conj()@Z)))}
                assert max(row["cross_error"],row["diagonal_error"],row["factorization_error"],row["local_norm_identity_error"])<2e-10
                report["cases"].append(row)
    report["max_correct_error"]=max(max(r[k] for k in ("cross_error","diagonal_error","factorization_error","local_norm_identity_error")) for r in report["cases"])
    report["max_wrong_conjugation_error"]=max(r["wrong_conjugation_error"] for r in report["cases"])
    report["max_residual_nonhermiticity"]=max(r["residual_nonhermiticity"] for r in report["cases"])
    Path(__file__).with_suffix(".json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:v for k,v in report.items() if k!="cases"},indent=2))

if __name__=="__main__":main()
