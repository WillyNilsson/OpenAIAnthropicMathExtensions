"""Optional NumPy checks of the local signs, cut comparisons and W example.

Run with python tools/test_assistance.py. Each auxiliary projection is
computed from the original marginal for that cut. Only the helper basis
is used to obtain the output states. For tractable dimensions we use
all signs and the exact largest norm ratio over all signs. This probes
the contraction step with a smaller bound than the general moment proof.
"""
from itertools import product
from math import prod
import numpy as np


def check(ok, claim):
    if not ok:
        raise AssertionError(claim)


def mat(v,X):
    X = list(X)
    Y = [i for i in range(v.ndim) if i not in X]
    return v.transpose(X+Y).reshape(prod(v.shape[i] for i in X),-1)


def cuts(n):
    for bits in product((False,True),repeat=n-2):
        yield (0,)+tuple(i+1 for i,b in enumerate(bits) if b)


def signs(v):
    # The next helper is at position 1. Its slice vectors are orthogonal
    # after changing to its conditional eigenbasis.
    H = mat(v,[1])
    d = H.shape[0]
    _,unitary = np.linalg.eigh(H@H.conj().T)
    slices = (unitary.conj().T@H).reshape((d,v.shape[0])+v.shape[2:])
    S = np.array(list(product((-1,1),repeat=d)))
    check(np.all(S.T@S==len(S)*np.eye(d)),"tight frame")
    states = np.tensordot(S,slices,axes=(1,0))
    check(max(abs(np.linalg.norm(x)-1) for x in states)<1e-10,"normalized branches")
    return S,slices,states


def projection(rho,t):
    e,z = np.linalg.eigh(rho)
    small = z[:,e<=t]
    return small@small.conj().T,e[e>t].sum()


def compare(v,t,counts):
    S,slices,states = signs(v)
    for X in cuts(v.ndim-1):
        Ms = np.stack([mat(x,X) for x in slices])
        left = sum(m@m.conj().T for m in Ms)
        right = sum(m.conj().T@m for m in Ms)
        P,a = projection(left,t)
        Q,b = projection(right,t)
        N = P@Ms@Q
        R = Ms-N
        residual = np.linalg.norm(R)**2
        check(residual<=a+b+1e-9,"two predecessors")
        check(np.linalg.eigvalsh(sum(x@x.conj().T for x in N)).max()<=t+1e-9,"row")
        check(np.linalg.eigvalsh(sum(x.conj().T@x for x in N)).max()<=t+1e-9,"column")
        good = np.tensordot(S,N,axes=(1,0))
        op = np.linalg.svd(good,compute_uv=False)[:,0]**2
        for m in range(1,6):
            check(np.mean(op**m)<=2*(np.pi*m)**m*t**(m-1)+1e-9,"moment")
        tau = 4*max(t,op.max())
        witnessed = []
        costs = []
        for new,x in zip(states,good):
            M = mat(new,X)
            e = np.linalg.svd(M,compute_uv=False)**2
            y = e[e>tau].sum()
            cost = np.linalg.norm(M-x)**2
            check(y<=4*cost+1e-8,"heavy space")
            witnessed.append(y)
            costs.append(cost)
        check(abs(np.mean(costs)-residual)<1e-9,"same physical signs")
        check(np.mean(witnessed)<=4*(a+b)+1e-8,"averaged bound")
        counts[0]+=1
        counts[1]+=int(1e-6<np.mean(witnessed)<1-1e-6)
        counts[2]+=int(residual<1e-10)
    if v.ndim>3:
        for new in states:
            compare(new,t,counts)


def w_example():
    W = np.zeros((2,2,2))
    W[0,0,1] = W[0,1,0] = W[1,0,0] = 1/np.sqrt(3)
    w = np.tensordot(W,W,axes=0).transpose(0,3,2,5,1,4).reshape(4,2,2,4)
    check(abs(np.linalg.norm(w)-1)<1e-12,"two W states")
    # Build full log-marginal operators by permuting their input indices.
    operators = []
    means = []
    for X in cuts(4):
        M = mat(w,X)
        e,u = np.linalg.eigh(M@M.T)
        keep = e>1e-9
        H = (u[:,keep]*(-np.log2(e[keep])))@u[:,keep].T
        order = mat(np.arange(w.size).reshape(w.shape),X).ravel()
        op = np.kron(H,np.eye(M.shape[1]))
        inv = np.argsort(order)
        L = op[np.ix_(inv,inv)]
        mu = w.ravel()@L@w.ravel()
        means.append(mu)
        operators.append(L-mu*np.eye(w.size))
    check(np.max(abs(np.array(means)-2*(np.log2(3)-2/3)))<1e-11,"four equal means")
    fluctuations = np.stack([x@w.ravel() for x in operators])
    cov = fluctuations@fluctuations.T
    expected = np.array([[4-3*(i^j).bit_count() for i in range(4)] for j in range(4)])/9
    check(np.max(abs(cov-expected))<1e-11,"joint covariance")
    comm = [x@y-y@x for x in operators for y in operators]
    check(max(np.linalg.norm(a) for a in comm)>0.1,"noncommutation")
    check(max(abs(w.ravel()@a@w.ravel()) for a in comm)<1e-12,"weak commutation")
    print("Two W states, covariance multiplied by nine")
    print(np.rint(9*cov).astype(int))
    return w


def derivative_check():
    """Away from a tie, the crossed commutator need not have zero mean."""
    rng = np.random.default_rng(128493)
    v = rng.normal(size=(2,2,2,2))+1j*rng.normal(size=(2,2,2,2))
    v /= np.linalg.norm(v)
    def energy(x,I):
        M = mat(x,I)
        e,u = np.linalg.eigh(M@M.conj().T)
        check(e.min()>1e-8,"full support for derivative test")
        return (u*(-np.log2(e)))@u.conj().T
    def act(x,I,H):
        perm = list(I)+[j for j in range(4) if j not in I]
        return (H@mat(x,I)).reshape(v.shape).transpose(np.argsort(perm))
    X,Y=(0,1),(0,2)
    L,J = energy(v,X),energy(v,Y)
    measured = 2*np.vdot(1j*act(v,X,L),act(v,Y,J)).real
    check(abs(measured)>1e-5,"negative control")
    e,u = np.linalg.eigh(L)
    def shifted(t):
        rotation = (u*np.exp(1j*t*e))@u.conj().T
        a = mat(act(v,X,rotation),Y)
        p = np.linalg.svd(a,compute_uv=False)**2
        return -p@np.log2(p)
    derivative = (shifted(1e-6)-shifted(-1e-6))/(2e-6)
    check(abs(measured-derivative)<1e-7,"entropy derivative")
    print("Crossed commutator test away from a minimum",measured,derivative)


def simultaneous_bases():
    """Enumerate phase-weighted sign frames in genuinely overlapping cuts."""
    rng = np.random.default_rng(763417)
    tests = 0
    for dims in [(2,2,2,2),(4,2,2,4),(2,2,3,2,2)]:
        m = dims[1:-1]
        phases = [np.exp(2j*np.pi*np.outer(np.arange(i),np.arange(i))/i) for i in m]
        signs = [np.array(list(product((-1,1),repeat=i))) for i in m]
        allS = np.ones((1,1))
        fourier = np.ones((1,1),dtype=complex)
        for a,b in zip(signs,phases):
            allS,fourier = np.kron(allS,a),np.kron(fourier,b)
        for _ in range(3):
            t = rng.normal(size=dims)+1j*rng.normal(size=dims)
            t /= np.linalg.norm(t)
            v = mat(t,range(1,t.ndim-1))
            rhs = 0
            for bits in product([0,1],repeat=len(m)):
                if any(bits):
                    X = mat(t,[i+1 for i,b in enumerate(bits) if b])
                    rhs += 2**sum(bits)*np.linalg.norm(X@X.conj().T)**2
            weights = []
            for column in fourier:
                bra = allS*column
                g = np.linalg.norm(bra@v,axis=1)**2
                check(abs(g.mean()-1)<1e-10,"uniform sign expectation")
                check(g.var()<=rhs+1e-11,"purity control of sign norm")
                weights.append(g)
                tests += 1
            check(np.max(abs(np.mean(weights,axis=0)-1))<1e-11,"all Fourier columns")
    print("Fixed columns in product bases",tests)


def opposite_test():
    """Embed a single Gaussian label vector in all orientation blocks."""
    rng = np.random.default_rng(75319)
    for n in range(1,6):
        h = rng.normal(size=(2,)*n)+1j*rng.normal(size=(2,)*n)
        h /= np.linalg.norm(h)
        # Fill physical terminal labels without using any flattening routine.
        out = np.zeros((3**n,3**n),dtype=complex)
        for x in product(range(2),repeat=n):
            for orient in product(range(2),repeat=n):
                a=b=0
                for bit,pos in zip(x,orient):
                    a,b = 3*a+pos*(bit+1),3*b+(1-pos)*(bit+1)
                out[a,b] = h[x]/np.sqrt(2**n)
        singular = np.linalg.svd(out,compute_uv=False)
        blocks=[]
        for orient in product(range(2),repeat=n):
            S=[i for i,j in enumerate(orient) if j]
            blocks.extend(np.linalg.svd(mat(h,S),compute_uv=False))
        vals=np.sort(singular)[::-1]
        count=len(blocks)
        check(np.max(abs(vals[:count]-np.sort(blocks)[::-1]/np.sqrt(2**n)))<1e-10,
              "orientation spectrum")
        check(np.count_nonzero(vals>1e-10)==count,"generic support")
        check(abs(np.dot(vals,vals)-1)<1e-12,"probability")
    print("Independent orientation spectra at block lengths 1 through 5")


def pure_helper_control():
    """For a decoupled helper, exponential branch-norm concentration can fail."""
    for d in (2,4,8):
        S = np.array(list(product((-1,1),repeat=d)))
        norm2 = S.sum(axis=1)**2/d
        if d==2:
            check(set(norm2)=={0,2},"one pure qubit")
        check(abs(norm2.var()-2*(1-1/d))<1e-12,"flat helper negative control")
    print("Pure helper negative controls at local dimensions 2, 4 and 8")


def four_site_sector():
    """A two-row Schur sector of a genuinely four-site source."""
    e = np.eye(2).ravel()/np.sqrt(2)
    M = (2*np.outer(e,e)+np.eye(4)/2)/np.sqrt(7)
    check(abs(np.linalg.norm(M)-1)<1e-10,"four-site normalization")
    for n in (2,4,6):
        half=n//2
        # The spin-zero subspace is the kernel of the raising map at weight n/2.
        center=[i for i in range(1<<n) if i.bit_count()==half]
        low=[i for i in range(1<<n) if i.bit_count()==half-1]
        raising=np.array([[float((x&y)==x) for y in center] for x in low])
        _,sv,V=np.linalg.svd(raising,full_matrices=True)
        check(min(sv)>1e-8,"weight map")
        B=V[len(low):].T
        f=B.shape[1]
        Q=np.kron(B,B)
        # Work only in the two weight subspaces. No four-party dense tensor power.
        labels=np.array([[(2*((i>>k)&1)+((j>>k)&1)) for k in range(n)]
                         for i in center for j in center])
        tensor=np.ones((len(labels),len(labels)))
        for k in range(n):
            col=labels[:,k]
            tensor*=M[col[:,None],col[None,:]]
        W=Q.T@tensor@Q
        values=np.linalg.eigvalsh(W)
        check(f=={2:1,4:2,6:5}[n] and min(values)>0,"sector rank")
        check(max(values)**2+1e-12>=(25/28)**n*(f/2**n)**2,"leading eigenvalue")
        ratio=f*f*max(values)**2/np.dot(values,values)
        print("Four-site sector",n,f*f,round(ratio,6))


def rank_envelope():
    """Construct nested spans for overlapping W cuts in uncompressed coordinates."""
    W = np.zeros((2,2,2))
    W[0,0,1] = W[0,1,0] = W[1,0,0] = 1/np.sqrt(3)
    v = np.tensordot(W,W,axes=0).transpose(0,3,2,5,1,4).reshape(4,2,2,4)
    for n in (1,2):
        a = v if n==1 else np.tensordot(v,v,axes=0).transpose(
            0,4,1,5,2,6,3,7).reshape(16,4,4,16)
        # One-copy eigenvectors and the regularized surprise on tensor powers.
        ops=[]
        for X in cuts(4):
            w = mat(v,X)
            p,E = np.linalg.eigh(w@w.T)
            tmp=np.where(p>1e-10,p,1/(n+1))
            if n==2:
                p=np.outer(tmp,tmp).ravel()
                h=E.shape[0]
                order = [v.shape[i] for i in X]
                ix = np.arange(h*h).reshape(2*order)
                order2 = [i+j*len(X) for i in range(len(X)) for j in (0,1)]
                E=np.kron(E,E)[ix.transpose(order2).ravel()]
            else:
                p=tmp
            ops.append((X,-np.log2(p),E))
        def high(x,q,j):
            X,e,U=q
            p=U[:,e>j+1e-9]
            y=p@(p.T@mat(x,X))
            order=list(X)+[i for i in range(4) if i not in X]
            return y.reshape([x.shape[i] for i in order]).transpose(np.argsort(order))
        basis=[]
        prev=np.zeros(a.size)
        steps=[]
        for j in range(5*n+1):
            t=a
            for op in reversed(ops):
                t=high(t,op,j)
            single=high(a,ops[0],j)
            for vec in (a-t,a-single):
                z=vec.ravel().copy()
                for _ in range(2):
                    for b in basis:
                        z-=np.dot(b,z)*b
                if np.linalg.norm(z)>1e-8:
                    basis.append(z/np.linalg.norm(z))
            q=sum((np.dot(b,a.ravel())*b for b in basis),start=np.zeros(a.size))
            steps.append(q-prev)
            prev=q
            check(np.linalg.norm(a.ravel()-q)<=min(np.linalg.norm(t),
                  np.linalg.norm(single))+1e-9,"two simultaneous upper tails")
        gram=np.stack(steps)@np.stack(steps).T
        check(np.max(abs(gram-np.diag(np.diag(gram))))<1e-8,"orthogonal increments")
        check(abs(np.trace(gram)-1)<1e-9,"rank envelope")
        print("Rank-envelope components",n,round(np.trace(gram),8),
              np.count_nonzero(np.diag(gram)>1e-9))


def convolve():
    """Optional exact count requested by Fable. Requires python-flint 0.9.0."""
    from flint import fmpz_poly
    from fractions import Fraction
    from pathlib import Path
    from math import sqrt
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
    from diagnostics.assistance import minima,thresholds
    for n in (300,3000):
        # For J=min(counts), track n/2-J. Only the lowest mn/6+1
        # coefficients are needed. Limit the largest result to 8001 cells.
        top = 16*n//6
        power = fmpz_poly(list(reversed(minima(n))))
        for m in (2,4,8,16):
            power = power.mul_low(power,top+1)
            p=Fraction(int(sum(power[i] for i in range(m*n//6+1))),3**(n*m))
            if m==2:
                check(p==thresholds(n)[1],"two-fold convolution")
            print("classical proxy",n,m,format(float(p),".10g"),
                  round(float(p)**(1/m),8),
                  round(float(p)*sqrt(m)/.5965080702838688**m,8),flush=True)


def atom_checks():
    """Compression laws of the four-by-five example, plus a matrix variance test."""
    from math import comb
    for correlation,expected in [(0,.5),(1/np.sqrt(2),4/9),(1,.25)]:
        probabilities=[]
        for n in (1,7,31,127,255):
            # For each Alice type, the conditional count is a sum of two binomials.
            tables=[]
            for p in [(1-correlation)/2,(1+correlation)/2]:
                table=[np.array([1.])]
                for k in range(n):
                    table.append(np.convolve(table[-1],[1-p,p]))
                tables.append(table)
            total=0.
            for k in range(n+1):
                x=np.convolve(tables[0][k],tables[1][n-k])
                total+=(comb(n,k)/2**n)*np.sqrt(x[n//2+1:].sum())
            probabilities.append(total**2)
        check(abs(probabilities[-1]-expected)<.001,"conditional Gaussian example")
        print("Compressed trace squared",round(correlation,8),[round(x,9) for x in probabilities])
    rng=np.random.default_rng(413308)
    tests=0
    for h in range(1,7):
        for r,k in ((2,9),(3,2),(4,7)):
            X=rng.normal(size=(h,r,k))+1j*rng.normal(size=(h,r,k))
            X/=np.linalg.norm(X)
            S=sum(t@t.conj().T for t in X)
            R=sum(t.conj().T@t for t in X)
            errors=[]
            for z in product((-1,1),repeat=h):
                V=np.tensordot(z,X,axes=1)
                errors.append(np.linalg.norm(V@V.conj().T-S)**2)
            check(np.mean(errors)<=2*np.linalg.norm(R)**2+1e-10,"Gram variance")
            tests+=1
    print("Signed Gram variance tests",tests)


def main():
    rng = np.random.default_rng(479171)
    counts = [0,0,0]
    w = w_example()
    derivative_check()
    atom_checks()
    pure_helper_control()
    four_site_sector()
    rank_envelope()
    simultaneous_bases()
    opposite_test()
    for t in (0.031,0.12,0.51):
        compare(w,t,counts)
    for shape in ((3,2,2,3),(4,3,2,3),(6,2,2,2,5),(16,2,16)):
        for t in (.018,.043,.155,.61,1.001):
            v = rng.normal(size=shape)+1j*rng.normal(size=shape)
            compare(v/np.linalg.norm(v),t,counts)
    for d in (24,32,48):
        h = rng.normal(size=(d,2))+1j*rng.normal(size=(d,2))
        h /= np.linalg.norm(h,axis=1)[:,None]
        v = np.zeros((d,2,d),dtype=complex)
        for i in range(d):
            v[i,:,i] = h[i]*np.sqrt(.6 if i==0 else .4/(d-1))
        compare(v,.45/(d-1),counts)
    check(counts[1]>0 and counts[2]>0,"nonvacuous and residual-free checks")
    print("Total cut comparisons, interior average masses, zero residual cases",counts)


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--convolve",action="store_true",help="also run large exact counts with python-flint")
    options=parser.parse_args()
    main()
    if options.convolve:
        convolve()
