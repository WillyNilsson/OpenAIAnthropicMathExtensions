"""Focused numerical diagnostics for Lemma 83 and the centered insertion algebra.
This script tests finite operator identities; it does not prove asymptotic bounds.
It does not import observation-thresholds/check.py.
"""
from pathlib import Path
from itertools import permutations, product
import json
import numpy as np

rng=np.random.default_rng(20261214)
def comp(p,q):
    return tuple(p[q[i]] for i in range(len(p)))
def inv(p):
    z=[0]*len(p)
    for i,x in enumerate(p): z[x]=i
    return tuple(z)
def length(p):
    seen=set(); cycles=0
    for i in range(len(p)):
        if i not in seen:
            cycles+=1; q=i
            while q not in seen:
                seen.add(q); q=p[q]
    return len(p)-cycles
def swap(m,i,j):
    p=list(range(m)); p[i],p[j]=p[j],p[i]
    return tuple(p)
def tensor_power(A,m):
    out=np.ones((1,1),complex)
    for _ in range(m): out=np.kron(out,A)
    return out
def one_slot(A,m,i):
    out=np.ones((1,1),complex)
    for j in range(m): out=np.kron(out,A if i==j else np.eye(2))
    return out
def two_slot(A,m,i,j):
    states=list(product(range(2),repeat=m)); ids={s:k for k,s in enumerate(states)}
    out=np.zeros((2**m,2**m),complex)
    for col,s in enumerate(states):
        for a,b in product(range(2),repeat=2):
            t=list(s); t[i]=a; t[j]=b
            out[ids[tuple(t)],col]=A[2*a+b,2*s[i]+s[j]]
    return out
def reps(m):
    ps=list(permutations(range(m))); ids={p:i for i,p in enumerate(ps)}
    states=list(product(range(2),repeat=m)); sid={s:i for i,s in enumerate(states)}
    reg={}; side={}
    for p in ps:
        reg[p]=np.zeros((len(ps),len(ps)))
        for j,q in enumerate(ps): reg[p][ids[comp(p,q)],j]=1
        side[p]=np.zeros((2**m,2**m))
        for j,q in enumerate(states):
            out=[0]*m
            for k,x in enumerate(q): out[p[k]]=x
            side[p][sid[tuple(out)],j]=1
    return ps,reg,side
def grams(A,Omega,g):
    arr=np.array(A)
    ao=arr@Omega
    gram=arr.reshape(len(A),-1).conj()@ao.reshape(len(A),-1).T/g
    means=np.trace(ao,axis1=1,axis2=2)/g
    return gram,means

F=np.array([[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]],complex)
raw=rng.normal(size=(4,4))+1j*rng.normal(size=(4,4))
T=(raw+raw.conj().T)/2
T=(T+F@T@F)/2
T/=np.linalg.norm(T,2)
assert np.allclose(T,F@T@F)

d=1e-12
R0=np.diag([1-d,d]).astype(complex)
K0=np.array([[.3j,1e6],[1,-.2j]],complex)
raw=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2))
U,_=np.linalg.qr(raw)
R1=U@np.diag([.8,.2])@U.conj().T
K1=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2))
K1-=np.real(np.trace(R1@K1))*np.eye(2)
R2=np.diag([1,0]).astype(complex)
K2=np.array([[.3j,1e6],[1,-.2j]],complex)
cases=[("ill_conditioned",R0,K0),("rotated_noncommuting",R1,K1),("rank_deficient",R2,K2)]
out=[]
for case,R,K in cases:
    assert np.linalg.norm(R@K-K@R)>0.1
    mu=np.trace(R@K)
    v=float(np.real(np.trace(R@K.conj().T@K)))
    assert abs(mu.real)<1e-12
    ps,reg,side=reps(3); g=len(ps)
    D={p:np.kron(reg[p],side[p]) for p in ps}
    Rm=tensor_power(R,3); Rfull=np.kron(np.eye(g),Rm)
    slot=[one_slot(K,3,i) for i in range(3)]
    pair=[(i,j) for i in range(3) for j in range(i+1,3)]
    V=[two_slot(T,3,i,j)@side[swap(3,i,j)] for i,j in pair]
    for L in (1,2,7):
        weights={p:L**(-length(p)) for p in ps}
        Omega=sum(weights[p]*D[p] for p in ps)@Rfull
        assert abs(np.trace(Omega)/g-1)<1e-12
        assert np.linalg.norm(Omega-Omega.conj().T)<1e-12
        assert np.linalg.eigvalsh(Omega).min()>-1e-11
        labels=[(i,a) for i in range(3) for a in ps]
        A=[np.kron(np.eye(g),slot[i])@D[a] for i,a in labels]
        actual,means=grams(A,Omega,g)
        expected=np.array([[weights[comp(inv(a),b)]*(v if i==j else abs(mu)**2)
                            for j,b in labels] for i,a in labels])
        expected_means=np.array([weights[a]*mu for i,a in labels])
        err1=float(np.max(np.abs(actual-expected)))
        errmean=float(np.max(np.abs(means-expected_means)))
        assert err1<3e-10*max(1,v),(case,L,err1,v)
        assert errmean<3e-10*max(1,abs(mu))
        labels2=[(i,a) for i in range(3) for a in ps]
        B=[np.kron(np.eye(g),V[i])@D[a] for i,a in labels2]
        actual2,means2=grams(B,Omega,g)
        weighted=np.array([[np.trace(Rm@V[i].conj().T@V[j]) for j in range(3)] for i in range(3)])
        expected2=np.array([[weights[comp(inv(a),b)]*weighted[i,j]
                             for j,b in labels2] for i,a in labels2])
        err2=float(np.max(np.abs(actual2-expected2)))
        assert err2<1e-11,(case,L,err2)
        assert np.max(np.abs(weighted))<=1+1e-12
        out.append({"case":case,"m":3,"L":L,"K_gram_entries":len(labels)**2,
                    "two_slot_gram_entries":len(labels2)**2,
                    "max_K_identity_error":err1,"max_K_mean_error":errmean,
                    "max_two_slot_identity_error":err2})

# Explicit disjoint-support contraction through both representations at m=4.
disjoint=[]
ps,reg,side=reps(4); g=len(ps); a=swap(4,0,1); b=swap(4,2,3)
for case,R,K in cases:
    Rm=tensor_power(R,4); k0=one_slot(K,4,0); k2=one_slot(K,4,2)
    mu=np.trace(R@K)
    for L in (1,2,7):
        # Trace in regular algebra is evaluated by actual 24x24 matrices.
        value=0j
        for delta in ps:
            trreg=np.trace(reg[a].T@reg[b]@reg[delta])/g
            if trreg:
                value+=L**(-length(delta))*trreg*np.trace(
                    side[a].T@k0.conj().T@k2@side[b]@side[delta]@Rm)
        means_product=L**(-length(a)-length(b))*abs(mu)**2
        covariance=value-means_product
        assert abs(covariance)<1e-11,(case,L,covariance)
        disjoint.append({"case":case,"m":4,"L":L,"absolute_covariance":float(abs(covariance))})

result={
 "source_commit":"ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3",
 "scope":"Finite numerical diagnostics of exact monomial identities underlying Lemma 83 and its two-slot centered insertion extension.",
 "numpy_version":np.__version__,
 "cases":out,"disjoint_checks":disjoint,
 "K_gram_entries_tested":sum(x["K_gram_entries"] for x in out),
 "two_slot_gram_entries_tested":sum(x["two_slot_gram_entries"] for x in out),
 "noncommuting_stress":{
   "R":"diag(1-10^-12,10^-12)",
   "K":"[[0.3i,10^6],[1,-0.2i]]",
   "tr_R_KstarK":float(np.real(np.trace(R0@K0.conj().T@K0))),
   "tr_R_KKstar":float(np.real(np.trace(R0@K0@K0.conj().T))),
   "interpretation":"These differ by about 12 orders of magnitude. The correct K* K ordering is essential; the tested identities use it."
 },
 "limit":"Numerical tests supplement the exact algebraic derivation; no universal asymptotic proof follows from the test count."
}
path=Path(__file__).with_name("lemma83-diagnostics.json")
path.write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({k:v for k,v in result.items() if k not in ("cases","disjoint_checks")},indent=2))
print("Maximum errors:",max(x["max_K_identity_error"] for x in out),
      max(x["max_two_slot_identity_error"] for x in out),
      max(x["absolute_covariance"] for x in disjoint))
