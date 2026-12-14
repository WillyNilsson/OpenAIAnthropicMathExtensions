#!/usr/bin/env python3
"""Adversarial finite diagnostics, not a proof of universal multiplicativity.

Run: python work/final_tensor_diagnostics.py
Outputs are numerical lower bounds unless an analytic benchmark is stated.
The real-field example is a negative control with an exact known violation.
"""
from pathlib import Path
import itertools, json, math, time
import numpy as np
from contextlib import nullcontext
try:
    from threadpoolctl import threadpool_limits
except ImportError:
    def threadpool_limits(limits=None):
        return nullcontext()

OUT = Path(__file__).with_suffix(".json")
rng = np.random.default_rng(2026121407)


def hs_coeff(omega, dims):
    m=len(dims)
    return omega.reshape(tuple(dims)*2).transpose(
        tuple(j for i in range(m) for j in (i,m+i))).reshape(tuple(d*d for d in dims))


def group_power(omega, dims, n=2):
    out=np.ones((1,1), dtype=complex)
    for _ in range(n):
        out=np.kron(out,omega)
    m=len(dims)
    axes=[c*m+i for i in range(m) for c in range(n)]
    axes += [n*m+c*m+i for i in range(m) for c in range(n)]
    return out.reshape(tuple(dims)*2*n).transpose(axes).reshape(out.shape)


def partial_contract(F, factors, i):
    z=F
    for j in reversed(range(len(factors))):
        if j != i:
            z=np.tensordot(z,factors[j].T.ravel(),axes=(j,0))
    return z.reshape(factors[i].shape)


def random_psd(d, real=False):
    a=rng.normal(size=(d,d))
    if not real: a=a+1j*rng.normal(size=(d,d))
    x=a@a.conj().T
    return x/np.linalg.norm(x)


def b_lower(omega, dims, restarts=12, maxiter=90, starts=(), real=False):
    F=hs_coeff(omega,dims)
    initials=[list(x) for x in starts]
    initials += [[np.eye(d)/math.sqrt(d) for d in dims]]
    initials += [[random_psd(d,real) for d in dims] for _ in range(restarts)]
    best=-1.; bestX=None
    for X in initials:
        old=-1.
        for _ in range(maxiter):
            for i,d in enumerate(dims):
                z=partial_contract(F,X,i)
                z=(z+z.conj().T)/2
                if real: z=z.real
                if np.linalg.eigvalsh(z).min() < -1e-8*np.linalg.norm(z):
                    raise AssertionError("A positive-coordinate update lost positivity")
                nz=np.linalg.norm(z)
                if nz: X[i]=z/nz
            value=float(np.trace(partial_contract(F,X,0)@X[0]).real)
            if value-old < 1e-11*max(1.,abs(value)): break
            old=value
        if value>best:
            best=value; bestX=[x.copy() for x in X]
    return best,bestX


def graph_state(n,edges):
    v=np.empty(2**n)
    for k,bits in enumerate(itertools.product((0,1),repeat=n)):
        v[k]=(-1)**sum(bits[i]*bits[j] for i,j in edges)
    return v/math.sqrt(2**n)


def random_sign_state(n):
    v=rng.choice((-1.,1.),size=2**n)
    return v/np.linalg.norm(v)


def reduce_to(rho,d,n,S):
    S=list(S); R=[i for i in range(n) if i not in S]
    ds,dr=d**len(S),d**len(R)
    z=rho.reshape((d,)*2*n).transpose(S+R+[n+i for i in S]+[n+i for i in R])
    return np.einsum('arbr->ab',z.reshape(ds,dr,ds,dr))


def embed_on(rho,d,n,S):
    S=list(S);R=[i for i in range(n) if i not in S]
    order=S+R
    inverse=np.argsort(order)
    z=np.kron(rho,np.eye(d**len(R))).reshape((d,)*2*n)
    return z.transpose(list(inverse)+list(n+inverse)).reshape(d**n,d**n)


def werner_effective(x,d,n,z):
    rho=np.outer(x,x.conj())
    out=np.zeros_like(rho)
    for mask in range(1<<n):
        S=[i for i in range(n) if mask>>i&1]
        out += (-z)**len(S)*embed_on(reduce_to(rho,d,n,S),d,n,S)
    return (out+out.conj().T)/2


def werner_lower(d,n,z,restarts=5,maxiter=70):
    D=d**n
    x=np.zeros(D);x[0]=1
    y=np.zeros(D);y[np.ravel_multi_index((1,)*n,(d,)*n)]=1
    initial=[(x,y)]
    if n%2==0:
        q=np.eye(d).ravel()/math.sqrt(d)
        bell=np.ones(1)
        for _ in range(n//2):bell=np.kron(bell,q)
        initial.append((bell,bell))
    for _ in range(restarts):
        x=rng.normal(size=D)+1j*rng.normal(size=D);x/=np.linalg.norm(x)
        y=rng.normal(size=D)+1j*rng.normal(size=D);y/=np.linalg.norm(y)
        initial.append((x,y))
    best=-1.
    for x,y in initial:
        old=-1.
        for _ in range(maxiter):
            _,vec=np.linalg.eigh(werner_effective(y,d,n,z));x=vec[:,-1]
            val,vec=np.linalg.eigh(werner_effective(x,d,n,z));y=vec[:,-1]
            value=float(val[-1])
            if value-old < 2e-11:break
            old=value
        best=max(best,value)
    return best


def main():
    report={"scope":"Adversarial finite diagnostics only. Numerical optimizations are lower bounds.",
            "seed":2026121407,"positive_tensor":[],"werner_analytic_benchmark":[]}
    start=time.time()
    with threadpool_limits(limits=1):
        # A known violation when the field is wrongly restricted to real matrices.
        v=np.array([1,1j]);t=np.kron(np.kron(v,v),v).real
        omega=np.outer(t,t);om2=group_power(omega,(2,2,2))
        J=np.array([[0.,-1.],[1.,0.]])
        P=(np.eye(4)-np.kron(J,J))/2
        br,Xr=b_lower(omega,(2,2,2),real=True,restarts=4)
        br2,_=b_lower(om2,(4,4,4),real=True,restarts=4,starts=[[P/math.sqrt(2)]*3])
        bc,Xc=b_lower(omega,(2,2,2),restarts=6)
        bc2,_=b_lower(om2,(4,4,4),restarts=6,starts=[[np.kron(x,x) for x in Xc]])
        report["field_negative_control"]={"real_one":br,"real_two":br2,"exact_real_one":math.sqrt(2),
           "explicit_real_two_lower":2*math.sqrt(2),"complex_one":bc,"complex_two":bc2,
           "expected_complex_one":2,"expected_complex_two":4}
        assert abs(br-math.sqrt(2))<1e-8 and br2>br*br+0.5
        assert abs(bc-2)<1e-8 and abs(bc2-4)<1e-8
        print("field negative control",report["field_negative_control"],flush=True)

        cases=[]
        for n in (4,5):
            cases.append((f"cycle_graph_{n}",(2,)*n,graph_state(n,[(i,(i+1)%n) for i in range(n)])))
        for j in range(8):
            cases.append((f"random_real_sign_4_{j}",(2,)*4,random_sign_state(4)))
        for j in range(4):
            t=rng.normal(size=16)+1j*rng.normal(size=16);t/=np.linalg.norm(t)
            cases.append((f"random_complex_pure_4_{j}",(2,)*4,t))
        for name,dims,t in cases:
            omega=np.outer(t,t.conj())
            one,X=b_lower(omega,dims,restarts=24,maxiter=100)
            squared=group_power(omega,dims)
            two,_=b_lower(squared,tuple(d*d for d in dims),restarts=5 if len(dims)==5 else 10,
                          maxiter=80,starts=[[np.kron(x,x) for x in X]])
            row={"name":name,"one_lower":one,"two_lower":two,"ratio_to_squared_one_lower":two/one**2}
            report["positive_tensor"].append(row)
            print("positive tensor",row,flush=True)
            OUT.write_text(json.dumps(report,indent=2)+"\n")

        for d,n,z in [(3,4,.5),(3,4,2/3),(3,4,.75),(3,4,.9),(3,4,1.),
                      (3,3,.75),(3,3,1.),(4,3,.5),(4,3,1.)]:
            one=1.
            exact_two=max(1.,1.-2*z/d+z*z)
            conjectured_upper=exact_two**(n/2)
            lower=werner_lower(d,n,z)
            row={"d":d,"copies":n,"z":z,"analytic_two_copy":exact_two,
                 "repetition_upper_under_audit":conjectured_upper,"numerical_lower":lower,
                 "lower_to_upper_ratio":lower/conjectured_upper}
            report["werner_analytic_benchmark"].append(row)
            print("Werner analytic benchmark",row,flush=True)
            OUT.write_text(json.dumps(report,indent=2)+"\n")
    report["seconds"]=time.time()-start
    report["candidate_positive_tensor_violations"]=[r for r in report["positive_tensor"] if r["ratio_to_squared_one_lower"]>1+1e-6]
    report["analytic_benchmark_violations"]=[r for r in report["werner_analytic_benchmark"] if r["lower_to_upper_ratio"]>1+1e-7]
    OUT.write_text(json.dumps(report,indent=2)+"\n")
    print("complete",report["seconds"],"seconds",flush=True)

if __name__=="__main__":main()
