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
            check(np.mean(op**m)<=2*(2*m*t)**(m-1)+1e-9,"moment")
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


def fidelity_curve():
    """Finite water filling, inversion, and product law at the atomic threshold."""
    def water(x,a,w=None):
        if w is None:
            w=np.ones(len(x))/len(x)
        if a>=w@(x>0):
            return (w@np.sqrt(x))**2/a
        lo,hi=min(x[x>0]),max(x)/a
        for _ in range(65):
            t=np.sqrt(lo*hi)
            if w@np.minimum(1,x/t)>a:
                lo=t
            else:
                hi=t
        f=np.minimum(1,np.sqrt(x/hi))
        check(abs(w@(f*f)-a)<1e-10*a,"water budget")
        return (w@(f*np.sqrt(x)))**2/a

    points=8192
    uniform=(np.arange(points)+.5)/points
    panels=[np.array([.5]),uniform,np.array([0.,1.])]
    laws=0
    for a in [.05,.125,.25,.5,.56,.7,.83,.97,1.,1.35,2.]:
        exp=[.5]*3 if a<=.5 else [.5,(2/3-(2-2*a)**1.5/6)**2/a,1/(4*a)] if a<=1 \
            else np.array([.5,4/9,1/4])/a
        for x,e in zip(panels,exp):
            check(abs(water(x,a)-e)<1e-6,"graph fidelity curve")
            laws+=1

    # Recover the survival function at test points in a discrete example.
    x=np.array([0.,.1,.1,.15,.4,.7,.95])
    def G(t):
        a=np.mean(np.minimum(1,x/t**2))
        return 2*np.sqrt(a*water(x,a))-t*a
    def clipped(s):
        t=np.sqrt(s)
        h=2e-5
        return s*(G(t-h)-G(t+h))/(2*h)
    for s in [.03,.08,.105,.19,.3,.49,.87,.97]:
        check(abs(clipped(s)-np.minimum(s,x).mean())<1e-8,"integrated survival")
        check(abs((clipped(s+.001)-clipped(s))/.001-np.mean(x>s))<1e-6,"inversion")
    # Tensor law for discrete X. The tilted exponent is an upper bound at
    # every block length, and is attained in the root limit.
    from math import comb
    for v in (.23,.4,.78):
        def rate(s):
            z=v**s
            return s*z*np.log2(v)/(1+z)-np.log2((1+z)/2)
        for R in [0.,rate(.5)/2,(rate(.5)+rate(1))/2,rate(1),1.]:
            lo,hi=.5,1.
            for _ in range(55):
                s=(lo+hi)/2
                if rate(s)>=R:
                    hi=s
                else:
                    lo=s
            base=2**((R+np.log2((1+v**s)/2))/s-R)
            last=0.
            for k in (1,2,4,8,16,32,64):
                atoms=v**np.arange(k+1)
                w=np.array([comb(k,i)/2**k for i in range(k+1)])
                ans=water(atoms,2**(-k*R),w)**(1/k)
                check(last-1e-9<=ans<=base+1e-9,"block root interval")
                last=ans
            check(base-last<.02,"finite product approximation")
    print("Fixed offsets",laws,"distribution recovery points",8,"product roots",3*5*7)


def atom_checks():
    """Test compressed square roots, complex rotations and signed variances."""
    from math import comb
    for correlation,expected in [(0,.5),(1/np.sqrt(2),4/9),(1,.25)]:
        probabilities=[]
        opposite=[]
        for n in (1,7,31,127,255):
            # For each Alice type, the conditional count is a sum of two binomials.
            tables=[]
            for p in [(1-correlation)/2,(1+correlation)/2]:
                table=[np.array([1.])]
                for k in range(n):
                    table.append(np.convolve(table[-1],[1-p,p]))
                tables.append(table)
            tails=[]
            for k in range(n+1):
                x=np.convolve(tables[0][k],tables[1][n-k])
                tails.append(x[n//2+1:].sum())
            w=np.array([comb(n,k)/2**n for k in range(n+1)])
            tails=np.array(tails)
            check(abs(w@tails-.5)<1e-12,"raw compressed trace at odd length")
            check(np.max(abs(tails+tails[::-1]-1))<1e-12,"complementary counts")
            probabilities.append((w@np.sqrt(tails))**2)
            opposite.append((w@(tails*tails[::-1]),(w@np.sqrt(tails*tails[::-1]))**2))
        check(abs(probabilities[-1]-expected)<.001,"conditional Gaussian example")
        print("Squared mean square root",round(correlation,8),[round(float(x),9) for x in probabilities])
        if 0<correlation<1:
            check(abs(probabilities[0]-(1+correlation)/4)<1e-12,"rooted one-copy trace")
            check(np.max(abs(np.array(opposite[-1])-[1/6,np.pi**2/64]))<.001,
                  "opposite sides")
            print("Two-sided compression at n=255",*(round(x,9) for x in opposite[-1]))
    # Rotate the Schmidt embeddings by R and its complex conjugate.
    # A missing transpose reverses the sign of the compressed covariance.
    def embedding(c):
        U=np.zeros((100,4))
        for i in range(4):
            high=(1+c*(1 if i<2 else -1))/2
            for j in range(5):
                U[20*j+5*i+j,i]=np.sqrt(high if j==0 else (1-high)/4)
        return U
    R=np.kron(np.array([[1,-1j],[1,1j]])/np.sqrt(2),np.eye(2))
    U,V=embedding(1/np.sqrt(2)),embedding(-1/np.sqrt(2))
    L,Z=U@R,V@R.conj()
    check(np.linalg.norm(U@V.T-L@Z.T)<1e-13,"Schmidt gauge")
    D=np.repeat([-1,1,1,1,1],20)
    x=L.conj().T@(D[:,None]*L)
    y=Z.conj().T@(D[:,None]*Z)
    check(abs(np.trace(x@y.T)/4+.5)<1e-13 and abs(np.trace(x@y)/4-.5)<1e-13,
          "transpose changes the covariance")
    print("Opposite sides, covariance with and without transpose",
          round(np.trace(x@y.T).real/4,6),round(np.trace(x@y).real/4,6))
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


def feedback_check():
    """Positive witness for arbitrary purifications and complex terminal maps."""
    rng=np.random.default_rng(116318)
    def draw(rows,cols):
        return rng.standard_normal((rows,cols))+1j*rng.standard_normal((rows,cols))
    def val(M,r):
        return np.sum(np.linalg.svd(M,compute_uv=False)**(2/(1+r)))**(1+r)
    def tensor(seq):
        out=np.array([[1.]])
        for a in seq:
            out=np.kron(out,a)
        return out
    def check_le(a,b):
        check(a<=b+1e-8*max(1.,a,b),"one-sided tensor bound")
    # Astra's negative control. A wrong transpose predicts an impossible 3/18.
    N=np.array([[1,1j],[1,0]])/3
    Y=np.array([[1],[-1j]])/np.sqrt(2)
    Q=N.conj().T@N+np.eye(2)/9
    check(np.allclose([val(N@Y,1),(Y.conj().T@Q@Y)[0,0],(Y.conj().T@Q.T@Y)[0,0]],
                      np.array([5,7,3])/18),"transpose negative control")
    count=0
    S=np.kron([[0,-1j],[1j,0]],[[0,-1j],[1j,0]])
    inputs=[np.eye(4)[:3]/np.sqrt(3),np.sqrt(np.diag([3.,4.,1.,0.])/8),
            np.sqrt(np.diag([1.,2.,3.,5.])/11),np.eye(4)/2]
    for k in (1,2,4,7):
        X=draw(k,4)
        inputs.append(X/np.linalg.norm(X))
    for src in inputs:
        k=len(src)
        Z=src.reshape(k,2,2)
        U,s,_=np.linalg.svd(src@S@src.T)
        D0=(U*s)@U.conj().T
        for r in (1,1.1,2,4,8):
            alpha=1/(1+r)
            for x,y in ((1.,1.),(.55,.45),(.74,.26)):
                # For random inputs also turn the filter away from the standard basis.
                R=np.eye(2) if src is inputs[0] else np.linalg.qr(draw(2,2))[0]
                G=R@np.diag([x**-.5,y**-.5])@R.conj().T
                F=G@Z
                u=np.linalg.norm(F)**2
                c=min(1.,s.sum()/(np.sqrt(x*y)*u))
                z=np.arccosh(1/c)
                a=(1+np.sqrt(max(0,1-c*c)))/2
                f=(a**alpha+(c*c/(4*a))**alpha)**(1/alpha)
                B=f*(1-(np.tanh(alpha*z)/np.tanh(z) if z>1e-8 else alpha))/c
                A=f-c*B
                check(A>=0 and B>=-1e-12,"positive tangent")
                def mat(h):
                    return np.einsum("i,ijk->jk",h,F)
                def witness(h):
                    N=mat(h)
                    return (A*(N.conj().T@N)
                        +B*(h@D0@h.conj()).real/(2*np.sqrt(x*y))*np.eye(2))
                W0=F.transpose(1,2,0).reshape(2,-1)
                W=A*W0.T@W0.conj()+B*np.kron(np.eye(2),D0)/(2*np.sqrt(x*y))
                check(abs(np.trace(W)-f*u)<1e-9*max(1,f*u),"witness trace")
                for m in (1,2,3):
                    for which in range(10):
                        hs=[draw(1,k)[0] for _ in range(m)]
                        if which==0:
                            hs[0]=np.eye(k)[0]
                        if which==1:
                            hs[-1]=np.ones(k)
                        for h in hs:
                            C=np.kron(np.eye(2),h.reshape(1,k))
                            check(np.allclose(C@W@C.conj().T,witness(h).T),"contraction orientation")
                            check_le(2*abs(np.linalg.det(mat(h))),
                                     (h@D0@h.conj()).real/np.sqrt(x*y))
                        N=tensor([mat(h) for h in hs])
                        Q=tensor([witness(h) for h in hs])
                        D=2**m
                        Y=draw(D,D-which%D)
                        T=draw(1+which%D,D)
                        bound=np.trace(Y.conj().T@Q@Y).real
                        check_le(val(N@Y,r),bound)
                        check_le(val(T@N@Y,r+1),np.linalg.norm(T)**2*bound)
                        count+=1
    print("Feedback product checks",count)


def qubit_basis(X):
    """Rows of a unitary on the helper. X[s] contains amplitudes of outcome s."""
    def defect(A):
        (a,b),(c,d)=A
        return np.array([a-d.conjugate(),b+c.conjugate()]).view(float)

    def spin(A):
        m=A@A.conj().T
        return np.array([(m[0,0]-m[1,1]).real,2*m[1,0].real,2*m[1,0].imag])

    def step(A):
        n=len(A)
        if n<2:
            return np.eye(n)
        T=np.stack([defect(z*M) for M in A for z in [1,1j]],axis=1)
        if n==2:
            r,s=(sum(spin(M) for M in B) for B in (A,A.transpose(0,2,1)))
            nr,ns=map(np.linalg.norm,(r,s))
            check(np.isclose(4*np.linalg.det(T),nr**2-ns**2,atol=2e-11),"real determinant")
            if abs(nr-ns)>1.e-10:
                M,N=A if nr>ns else A.transpose(0,2,1)
                a,b=spin(M),spin(N)
                total=a+b
                L=np.stack([a-b,spin(M+N)-total,spin(M+1j*N)-total],axis=1)
                v=np.linalg.svd((np.eye(3)-np.outer(total,total)/(total@total))@L)[2][-1]
                x,y,z=v if v[0]>=0 else -v
                u=np.sqrt((1+x)/2)
                w=(y+1j*z)/(2*u)
                return np.array([[u,w],[-w.conjugate(),u]])
        # Real null vector of the quaternion conditions. Complete its row.
        v=np.linalg.svd(T,full_matrices=True)[2][-1].copy().view(complex)
        check(np.linalg.norm(defect(np.einsum("i,ijk->jk",v,A)))<1.e-8,"magic output")
        return np.vstack([v,np.linalg.svd(v[None,:],full_matrices=True)[2][1:]])

    U=np.eye(len(X),dtype=complex)
    for k in range(len(X)-1):
        U[k:]=step(np.einsum("ij,jxy->ixy",U[k:],X))@U[k:]
    return U


def bell_assistance_check():
    """Compare the constructed projective ensemble to both marginal spectra."""
    rng=np.random.default_rng(814338)
    eps=2.e-8
    sy=np.array([[0,-1j],[1j,0]])
    flip=np.kron(sy,sy)
    counts=[0,0,0]
    def trial(X):
        X=np.array(X,dtype=complex)
        X/=np.linalg.norm(X)
        U=qubit_basis(X)
        Y=np.einsum("ij,jxy->ixy",U,X)
        def rho(Q):
            W=Q.reshape(len(Q),-1)
            return W.T@W.conj()
        def gap(Q):
            return 2*np.linalg.eigvalsh(sum(M@M.conj().T for M in Q))[0]
        r=rho(X)
        check(np.linalg.norm(r-rho(Y))<eps and
              np.linalg.norm(U@U.conj().T-np.eye(len(X)))<eps,"full density and unitary")
        p,q=gap(X),gap(X.transpose(0,2,1))
        g=np.linalg.eigvalsh(Y@Y.conj().transpose(0,2,1))
        check(abs(min(p,q)-2*g[:,0].sum())<eps,"Bell conversion")
        need=2 if abs(p-q)>eps else int(p<1-eps)
        check(np.count_nonzero(g[:,1]-g[:,0]>eps)==need,"few non-Bell rows")
        counts[need]+=1
        other=flip@r.conj()@flip
        check(abs(1-.5*np.linalg.norm(r-other,ord="nuc")-min(p,q))<eps,"spin distance")
        v,W=np.linalg.eigh(r)
        s=(W*np.sqrt(np.maximum(0,v)))@W.conj().T
        c=np.linalg.norm(s@flip@s.conj()@flip,ord="nuc")
        A=X.reshape(len(X),-1)
        check(abs(np.linalg.norm(A@flip@A.T,ord="nuc")-c)<eps,"root fidelity")
        check(min(p,q)-eps<=c<=np.sqrt(max(0,min(p,q)*(2-min(p,q))))+eps,"endpoint bounds")
        if min(v)>1.e-6:
            # Positive solution to Z rho Z = flip(rho), and its local factors.
            v,W=np.linalg.eigh(s@other@s)
            J=np.linalg.inv(s)
            Z=J@(W*np.sqrt(np.maximum(0,v)))@W.conj().T@J
            Z4=Z.reshape(2,2,2,2)
            X1=np.trace(Z4,axis1=1,axis2=3)
            X2=np.trace(Z4,axis1=0,axis2=2)
            filt=np.kron(X1/np.sqrt(np.linalg.det(X1)),X2/np.sqrt(np.linalg.det(X2)))
            check(np.allclose(filt,Z,atol=2.e-7) and abs(np.trace(r@filt)-c)<eps,
                  "local determinant-one minimizer")
    def draw(n,k):
        return rng.standard_normal((n,k))+1j*rng.standard_normal((n,k))
    I=np.eye(2)
    B=np.stack([I,sy,np.array([[0,1],[1,0]]),np.diag([1,-1])])
    for n in (1,2,3,4,7,12):
        for j in range(25):
            trial(draw(n,4).reshape(n,2,2))
            U=np.linalg.qr(draw(n,n))[0]
            Q=np.zeros((n,2,2),dtype=complex)
            Q[:min(4,n)]=B[:min(4,n)]*draw(min(4,n),1)[:,:,None]
            trial(np.einsum("ij,jxy->ixy",U,Q))
            Q[0]=draw(2,2)
            trial(np.einsum("ij,jxy->ixy",U,Q))
    trial([[[1,0],[0,0]],[[0,0],[0,1]]])
    trial([[[1,0],[0,0]],[[0,1],[0,0]]])
    trial([[[1,0],[0,0]],np.zeros((2,2))])
    print("Optimal Bell measurements by non-Bell outcome count",counts)


def alternating_check():
    """Every paired Bell outcome, and random contractions of the two helpers."""
    I=np.eye(3)
    J=[np.cross(I,i) for i in I]
    w=np.exp(2j*np.pi/3)
    ensemble=np.stack([np.roll(np.diag(w**(a*np.arange(3))),b,axis=1)/np.sqrt(3)
                       for a,b in product(range(3),repeat=2)])
    U=ensemble.reshape(9,9)
    check(np.allclose(U@U.conj().T,np.eye(9)),"joint helper basis")
    rng=np.random.default_rng(90264)
    Hs=rng.normal(size=(100,3,3))+1j*rng.normal(size=(100,3,3))
    Hs/=np.linalg.norm(Hs,axis=(1,2))[:,None,None]
    for k,H in enumerate(np.concatenate([ensemble,Hs])):
        M=sum(H[i,j]*np.kron(J[i],J[j]) for i,j in product(range(3),repeat=2))
        check(abs(abs(np.linalg.det(M))-2*abs(np.linalg.det(H))**3)<1.e-11,"skew determinant")
        z=np.linalg.svd(M,compute_uv=False)**2/4
        check(abs(z.sum()-1)<1.e-10 and 9*z.prod()**(1/9)<=.75*4**(1/9)+1.e-10,
              "G-concurrence bound")
        if k<9:
            check(np.allclose(z,np.array([4]+[1]*8)/12),"maximizing singular weights")
    print("Alternating matrix contracts",len(ensemble)+len(Hs))


def filtered_tie_check():
    """A rank-three, complex tied example from the independent reading."""
    I=np.eye(2)
    Y=np.array([[0,-1j],[1j,0]])
    Z=np.diag([1.,-1.])
    X=np.array([[0.,1.],[1.,0.]])
    def root(W):
        w,V=np.linalg.eigh(W)
        return (V*np.sqrt(w))@V.conj().T
    A=root((5*I+3*Z)/4)
    B=root((5*I+3*Y)/4)
    P=np.stack([A@M@B.T for M in (X,Y,Z)])/np.sqrt(6)
    weight=np.linalg.norm(P)**2
    check(np.isclose(weight,25/16),"filtered mixture norm")
    P/=np.sqrt(weight)
    def bloch(R):
        S=sum(M@M.conj().T for M in R)
        return np.array([np.trace(W@S).real for W in (X,Y,Z)])
    check(np.allclose(25*bloch(P),[0,4,15]) and
          np.allclose(25*bloch(P.transpose(0,2,1)),[0,15,-4]),"Bloch sign")
    U=qubit_basis(P)
    V=np.einsum("ab,bij->aij",U,P)
    s=np.linalg.svd(V,compute_uv=False)**2
    check(min(s.sum(axis=1))>0 and np.count_nonzero(s[:,0]-s[:,1]>1.e-9)==1,
          "rank-three projective optimum")
    check(abs(2*s[:,1].sum()-(1-np.sqrt(241)/25))<1.e-10,"exact Bell yield")
    w=P.reshape(3,4)
    c=np.linalg.norm(w@np.kron(Y,Y)@w.T,ord="nuc")
    check(abs(c-16/25)<1.e-10,"determinant endpoint")
    print("Filtered rank-three state",2*s[:,1].sum(),c)


def main():
    rng = np.random.default_rng(479171)
    counts = [0,0,0]
    w = w_example()
    derivative_check()
    atom_checks()
    feedback_check()
    bell_assistance_check()
    alternating_check()
    filtered_tie_check()
    fidelity_curve()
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
