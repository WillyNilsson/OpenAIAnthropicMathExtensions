import numpy as np, itertools, json, time
rng = np.random.default_rng(763461)

def apply_axis(T, X, ax):
    return np.moveaxis(np.tensordot(X, T, axes=(1, ax)), 0, ax)

def objective(T, xs):
    S=T
    for a,X in enumerate(xs): S=apply_axis(S,X,a)
    return np.vdot(T,S).real

def optimize(T, starts=30, seed=None):
    ds=T.shape; m=len(ds); best=-1; factors=None
    for run in range(starts):
        if run==0 and seed is not None: xs=[X.copy() for X in seed]
        elif run==0: xs=[np.eye(d)/np.sqrt(d) for d in ds]
        else:
            xs=[]
            for d in ds:
                c=1 if run%2 else d
                A=rng.normal(size=(d,c))+1j*rng.normal(size=(d,c))
                X=A@A.conj().T; xs.append(X/np.linalg.norm(X))
        last=-1
        for iteration in range(120):
            for a,d in enumerate(ds):
                S=T
                for b,X in enumerate(xs):
                    if b!=a: S=apply_axis(S,X,b)
                S=np.moveaxis(S,a,0).reshape(d,-1)
                U=np.moveaxis(T,a,0).reshape(d,-1)
                M=S@U.conj().T
                M=(M+M.conj().T)/2
                xs[a]=M/np.linalg.norm(M)
            val=objective(T,xs)
            if val-last<1e-12: break
            last=val
        if val>best: best=val; factors=xs
    return best,factors

def tensor_group(T,U):
    m=T.ndim; return np.tensordot(T,U,axes=0).transpose(list(itertools.chain.from_iterable((a,a+m) for a in range(m)))).reshape(tuple(a*b for a,b in zip(T.shape,U.shape)))

start=time.time(); best_ratio=1.0; rows=[]
for m,d,cases in [(3,2,100),(4,2,60),(3,3,40),(5,2,15)]:
    for case in range(cases):
        T=rng.normal(size=(d,)*m)
        if case%2: T=T+1j*rng.normal(size=T.shape)
        T=T/np.linalg.norm(T)
        b1,xs=optimize(T,starts=20)
        T2=tensor_group(T,T)
        b2,ys=optimize(T2,starts=10,seed=[np.kron(X,X) for X in xs])
        ratio=b2/(b1*b1)
        rows.append(dict(m=m,d=d,case=case,b1=float(b1),b2=float(b2),ratio=float(ratio)))
        if ratio>best_ratio+1e-8:
            best_ratio=ratio
            print('record',rows[-1],flush=True)
            np.savez('/workspace/scratch/ec5bde2533fa/audit-tensor/probe/candidate.npz',T=T,b1=b1,b2=b2,xs=np.array(xs),ys=np.array(ys))
        if case%10==0: print('progress',m,d,case,'best',best_ratio,'seconds',time.time()-start,flush=True)
        if time.time()-start>420: break
    if time.time()-start>420: break
with open('/workspace/scratch/ec5bde2533fa/audit-tensor/probe/results.json','w') as f: json.dump(rows,f,indent=2)
print('finished',len(rows),'best',best_ratio,'seconds',time.time()-start,flush=True)
