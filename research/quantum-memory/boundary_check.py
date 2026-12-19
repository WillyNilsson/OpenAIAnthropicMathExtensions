"""Exact finite controls for boundary.tex. Python 3.11+ standard library.

The all-size compression statements are written mathematics. These
rational checks cover particular inequalities and identities only.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, prod, isqrt
from random import Random


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def hamming(x,y):
    return sum(a!=b for a,b in zip(x,y))


def test_paths():
    # Keep every possible center path and count its completions,
    # verifying the fourth-moment combinatorics even for repeated vertices.
    cases = cycles = 0
    for g,n in ((2,1),(2,2),(2,3),(2,4),(3,2)):
        x = tuple(product(range(g),repeat=n))
        d = {(a,b):hamming(a,b) for a,b in product(x,repeat=2)}
        for r in range(n+1):
            pairs = {a:[b for b in x if d[a,b]<=r] for a in x}
            counts = Counter()
            for a in x:
                for b in pairs[a]:
                    for c in pairs[b]:
                        for e in pairs[c]:
                            if d[e,a]>r:
                                continue
                            vertices = (a,b,c,e)
                            cost = [0]*4
                            for row in zip(*vertices):
                                freq = Counter(row)
                                if len(freq)==2 and max(freq.values())==3:
                                    cost[next(j for j,k in enumerate(row) if freq[k]==1)]+=1
                            check(max(cost[::2])+max(cost[1::2])<=r)
                            counts[a,b,c,cost[-1]] += 1
                            cycles += 1
            for (a,b,c,l),v in counts.items():
                changing = sum(len(set(u))>1 for u in zip(a,b,c))
                check(changing+l<=2*r)
                check(v<=g**(2*r)*comb(n,l))
            cases += 1
    print(f"Four-cycle count: {cases} radii and {cycles} ordered cycles over binary and ternary alphabets.")


def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def tr(a):
    return sum(row[j] for j,row in enumerate(a))


def times(a,x):
    return [[v*x for v in row] for row in a]


def plus(a,b):
    return [[x+y for x,y in zip(u,v)] for u,v in zip(a,b)]


def diag(x):
    return [[a if i==j else 0 for j in range(len(x))] for i,a in enumerate(x)]


def test_block_matrix():
    # Directly enumerate the retained four-cycle trace with real matrix
    # blocks. Compare it to both oriented bounds computed via row/column
    # sums of matrix products. PSD operator norms are bounded by row sums.
    rng = Random(213597)
    count = 0
    def trans(a):
        return list(zip(*a))
    def square(a):
        return mul(a,trans(a))
    for n,r,d,f in ((2,0,2,2),(2,1,3,3),(3,2,2,2),(3,3,4,4),
                    (2,1,2,3),(2,1,3,2),(3,2,1,3),(3,1,3,4)):
        labels = list(product(range(2),repeat=n))
        for rank in (1,2,3):
            # Rectangular cases use exact Gaussian integers via the
            # two-dimensional real representation of complex scalars.
            def block(k,q):
                rows = []
                for _ in range(len(labels)*k):
                    x,y = [],[]
                    for _ in range(rank):
                        a = rng.randrange(-q,q+1)
                        if d==f:
                            x.append(a)
                        else:
                            b = rng.randrange(-q,q+1)
                            x.extend((a,-b))
                            y.extend((b,a))
                    rows.append(x)
                    if y:
                        rows.append(y)
                return rows
            u,v = block(d,2),block(f,3)
            factor = 1 if d==f else 2
            left,right = d*factor,f*factor
            a = mul(u,trans(v))
            norm = tr(square(a))
            b = [[x if hamming(labels[i//left],labels[j//right])<=r else 0
                  for j,x in enumerate(row)] for i,row in enumerate(a)]
            p = tr(square(b))
            gram = square(b)
            fourth = tr(mul(gram,gram))
            check(norm>0 and p>0 and p**4<=factor*rank*norm**2*fourth)
            # Opposite products make identical fourth traces, but their
            # diagonal block sum bounds can be different.
            def stats(A,width):
                total = top = 0
                for l in range(0,len(A),width):
                    D = [row[l:l+width] for row in A[l:l+width]]
                    top = max(top,max(sum(map(abs,row)) for row in D))
                    total += tr(mul(D,D))
                return total,top
            rowpow,alpha = stats(gram,left)
            colpow,beta = stats(square(trans(b)),right)
            check(rowpow<=alpha*p and colpow<=beta*p)
            U = [sum(comb(n,j) for j in range(i+1)) for i in range(r+1)]
            cap = (r+1)**4*2**(2*r)*max(min(rowpow*U[i],colpow*U[r-i]) for i in range(r+1))
            check(fourth<=cap and fourth==tr(square(square(trans(b)))))
            count += 1
    print(f"Amplitude matrices: {count} rank-limited tests (12 square real and 12 rectangular Gaussian-integer), both orientations.")


def solve(G,y):
    # Rational Gaussian elimination.
    rows = [[Q(a) for a in row]+[Q(b)] for row,b in zip(G,y)]
    for j in range(len(rows)):
        i = next(i for i in range(j,len(rows)) if rows[i][j])
        rows[i],rows[j] = rows[j],rows[i]
        rows[j] = [z/rows[j][j] for z in rows[j]]
        for k in range(len(rows)):
            if k!=j:
                rows[k] = [x-rows[k][j]*z for x,z in zip(rows[k],rows[j])]
    return [row[-1] for row in rows]


def sym(A,D):
    return times(plus(mul(A,D),mul(D,A)),Q(1,2))


def slog(P,D):
    d = len(P)
    idx = [(i,j) for i in range(d) for j in range(i,d)]
    basis = [[[int((min(a,b),max(a,b))==(i,j)) for b in range(d)] for a in range(d)] for i,j in idx]
    cols = [[sym(P,A)[i][j] for i,j in idx] for A in basis]
    w = solve(list(zip(*cols)),[D[i][j] for i,j in idx])
    T = diag([0]*d)
    for a,B in zip(w,basis):
        T = plus(T,times(B,a))
    check(sym(P,T)==D)
    return T


def test_tangent():
    n = 0
    for q in (Q(1,7),Q(1,4),Q(2,7),Q(3,8)):
        p = [diag([1-q,q]),diag([q,1-q])]
        P = [times(x,Q(1,2)) for x in p]
        D = [times(plus(p[1-i],times(p[i],-1)),Q(1,2)) for i in (0,1)]
        T = [slog(a,b) for a,b in zip(P,D)]
        I = sum(tr(mul(v,mul(a,a))) for v,a in zip(P,T))
        check(I==(1-2*q)**2/(q*(1-q)))
        for i in (0,1):
            check(tr(mul(p[i],plus(T[1-i],times(T[i],-1))))==I)
        # Exact two-stage flip kernel.
        for a,b in product((Q(1,10),Q(1,30),Q(1,100)),repeat=2):
            new = q+(1-2*q)*(a+b-2*a*b)
            direct = sum(prob*((1-q) if i^j else q)
                         for i,x in enumerate((1-a,a)) for j,y in enumerate((1-b,b))
                         for prob in [x*y])
            check(direct==new)
            n += 1
    # Incomparable and nested supports are different regimes. One
    # noncommuting inclusion: |0><0| -> [[2/3,1/6],[1/6,1/3]].
    rho = diag([1,0])
    sig = [[Q(2,3),Q(1,6)],[Q(1,6),Q(1,3)]]
    check(mul(sig,rho)!=mul(rho,sig))
    vals = []
    for p in (Q(1,3),Q(1,2),Q(4,5)):
        P = times(sig,1-p)
        T = slog(P,rho)
        I = 1/p + tr(mul(P,mul(T,T)))
        check(I==1/p+tr(mul(rho,T)))
        check((I-1/p)*(1-p)==Q(11,7))
        vals.append(str(I))
        for a,b in product((Q(1,20),Q(1,30)),repeat=2):
            # Output block zero has coefficient p-a-b exactly and is pure.
            prob = (p-a)*(1-b/(p-a))
            check(prob==p-a-b)
            right = plus(plus(times(sig,1-p),times(rho,a)),times(rho,b))
            check(prob+tr(right)==1)
    print(f"Posterior derivatives: {n} binary compositions, three noncommuting costs {vals} and 12 supported kernels.")


def test_tilt():
    tests = 0
    # Test the count moment identity by convolution at rational tilt.
    for q in (Q(1,4),Q(1,3)):
        for delta in (1-2*q,Q(2,3)*(1-2*q)):
            for n in range(1,13):
                for w in range(n+1):
                    seq = [Q(1)]
                    for j in range(n):
                        p = q+delta*(j<w)
                        seq = [(1-p)*x+p*y for x,y in zip(seq+[0],[0]+seq)]
                    for t in (Q(1,2),Q(9,10),Q(47,50)):
                        check(sum(x*t**j for j,x in enumerate(seq))==
                            (1-q+q*t)**(n-w)*(1-q-delta+(q+delta)*t)**w)
                        tests += 1
    print(f"Distance test: {tests} exact binary and six-state generating functions.")


def transpose(a):
    return [list(row) for row in zip(*a)]


def outer(a,b):
    return [[x*y for y in b] for x in a]


def minus(a,b):
    return plus(a,times(b,-1))


def psd(a):
    # All real symmetric here. A zero diagonal forces its row to vanish.
    check(a==transpose(a))
    a = [[Q(z) for z in row] for row in a]
    while a:
        x = a[0][0]
        if x<0 or (not x and any(a[0])):
            return False
        a = [[u-(row[0]*t/x if x else 0) for t,u in zip(a[0][1:],row[1:])]
             for row in a[1:]]
    return True


def test_nonuniform_assistance():
    # M=2, E=4. Split a shared pure state by an isometry sending a
    # qubit and keeping its two-dimensional environment. Bell readout.
    count = 0
    for amp in ((8,4,2,1),(9,8,7,5),(21,5,4,3)):
        norm = sum(x*x for x in amp)
        q = [Q(x*x,norm) for x in amp]
        tau = diag(q*2)
        for zeta in (Q(1,2),Q(1,4),Q(1,16)):
            bands = {}
            for i,v in enumerate(q):
                j = 0
                while v<Q(1,2**(j+1)):
                    j += 1
                bands.setdefault(j if v>=zeta/4 else -1,[]).append(i)
            check(sum(q[i] for i in bands.get(-1,()))<=zeta)
            effects = []
            for bit,sgn in product(range(2),repeat=2):
                D = diag([0]*8)
                for l in range(2):
                    a = [0]*8
                    for j in range(2):
                        a[4*(j^bit)+2*l+j] = (-1)**(sgn*j)
                    D = plus(D,times(outer(a,a),Q(1,2)))
                effects.append(D)
            check([[sum(row) for row in zip(*lines)] for lines in zip(*effects)]==diag([1]*8))
            for bit,sgn in product(range(2),repeat=2):
                omega = diag([0]*8)
                for l in range(2):
                    a = [0]*8
                    for j in range(2):
                        a[4*(j^bit)+2*l+j] = amp[2*l+j]*(-1)**(sgn*j)
                    omega = plus(omega,times(outer(a,a),Q(1,norm)))
                check(tr(omega)==1 and psd(minus(times(tau,2),omega)))
                check([[sum(omega[4*j+i][4*j+k] for j in range(2))
                        for k in range(4)] for i in range(4)]==diag(q))
                pinched = diag([0]*8)
                for l,I in bands.items():
                    pi = diag([int(i%4 in I) for i in range(8)])
                    part = mul(pi,mul(omega,pi))
                    weight = sum(q[i] for i in I)
                    check(tr(part)==weight)
                    if l>=0:
                        check(len(I)<=2 or len(I)*max(q[i] for i in I)<=2*weight)
                    pinched = plus(pinched,part)
                check(psd(minus(times(pinched,len(bands)),omega)))
                probs = [tr(mul(omega,D)) for D in effects]
                check(sum(probs)==1 and all(0<=x<=1 for x in probs))
                for D,x in zip(effects,probs):
                    check(x<=len(bands)*tr(mul(pinched,D)))
                count += 1
    print(f"Prior assistance: {count} nonuniform receiver states and band cuts, dimension 4 and a qubit message.")


def test_chain_lists():
    # Phases are integers modulo 4. Each vector has two terms and
    # squared norm two before normalization. Determinants are sparse.
    labels = minors = 0

    def add(x,y):
        return x[0]+y[0],x[1]+y[1]

    def product_i(x,y):
        return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]

    def root(a):
        return ((1,0),(0,1),(-1,0),(0,-1))[a%4]

    def determinant(v,used):
        if not v:
            return 1,0
        value = (0,0)
        for i,k in v[0].items():
            if used>>i&1:
                continue
            parity = i-(used&((1<<i)-1)).bit_count()
            value = add(value,product_i(root(k+2*parity),determinant(v[1:],used|1<<i)))
        return value

    for d in range(3,14):
        bonds = [{j:0,j+1:2} for j in range(d-1)]
        def states(z):
            return bonds+[{0:0,d-1:z},{0:0,d-1:(z+2)%4}]
        A,B = states(0),states(1)
        for mask in range(1<<(d+1)):
            if mask.bit_count()>d-1:
                continue
            cut = next((j for j in range(d-1) if not mask>>j&1),d)
            for i,(v,w) in enumerate(zip(A,B)):
                if mask>>i&1:
                    check(v.keys()==w.keys())
                    check(len({(v[r]+int(r>cut)-w[r])%4 for r in v})==1)
            labels += 1
        matrices = []
        for z,V in enumerate((A,B)):
            G = [[(0,0) for _ in range(d)] for _ in range(d)]
            for j,v in enumerate(V):
                weight = 2 if j<d-1 else d-1
                for a,b in product(v,repeat=2):
                    G[a][b] = add(G[a][b],product_i((weight,0),root(v[a]-v[b])))
            matrices.append(G)
            cycle = (1,0)
            for v,w in zip(V[:-1],V[1:-1]+[V[0]]):
                i, = set(v).intersection(w)
                cycle = product_i(cycle,root(w[i]-v[i]))
            check(cycle==root(z+2*(d-1)))
            for j in range(d+1):
                det = determinant(V[:j]+V[j+1:],0)
                check((det==(0,0))==(z==0 and j==d-1))
                minors += 1
        check(matrices[0]==matrices[1])
    print(f"Chain comparison: {labels} sublists, {minors} maximal minors, both cyclic phases and identical mean states in dimensions 3 to 13.")


def chain_data(d):
    I = diag([Q(1)]*d)
    e = [I[0][j]+I[-1][j] for j in range(d)]
    V = [[x-y for x,y in zip(I[j],I[j+1])] for j in range(d-1)]+[
        e,[x-y for x,y in zip(I[0],I[-1])]]
    probs = [Q(1,2*(d-1))]*(d-1)+[Q(1,4)]*2
    tau = diag([0]*d)
    for v,p in zip(V,probs):
        tau = plus(tau,times(outer(v,v),p/2))
    J = times(outer(e,[1]*d),Q(1,2))
    L = minus(J,times(I,Q(1,4)))  # jump before dividing by sqrt(3/16)
    return I, V, probs, tau, J, L


def chain_tangent(d):
    I,V,probs,tau,J,L = chain_data(d)
    scale = Q(16,3)
    B = times(mul(transpose(L),L),scale)
    E = times(mul(L,L),scale)
    S = times(plus(minus(B,E),transpose(minus(B,E))),Q(1,2))
    check(tr(mul(tau,B))==1 and tr(mul(tau,L))==0 and mul(J,J)==J)
    # Independent optimum for a real ensemble. Solve the normal equations
    # C = Y tau symmetric and Y+Y^T=2S. Y includes the skew correction.
    C = slog(tau,mul(tau,mul(S,tau)))
    gamma = tr(mul(C,B))
    check(tr(C)==tr(mul(C,L))==0 and gamma==tr(mul(C,S))>0)
    Y = [solve(tau,row) for row in C]  # C times inverse(tau)
    check(mul(Y,tau)==C and plus(Y,transpose(Y))==times(S,2))
    check(gamma==tr(mul(C,transpose(Y))))
    for v in V:
        check(tr(mul(Y,outer(v,v)))==0)
    f = [min(i,d-1-i) for i in range(d)]
    T = [[0 if not b else (scale/2 if not a else scale*b/(a+b)) for b in f] for a in f]
    check(plus(T,transpose(T))==times(S,2))
    check(gamma<=tr(mul(mul(T,tau),transpose(T))))
    # Differentiate the ray residual at the real phase. The imaginary
    # correction to the jump is an unconstrained real matrix times i.
    # Remove I,J by two gauge conditions to make the solve nonsingular.
    basis = [(a,b) for a,b in product(range(d),repeat=2) if (a,b) not in ((0,0),(0,1))]
    H = diag([Q(0)]*len(basis))
    g = [Q(0)]*len(basis)
    constant = Q(0)
    for l,(v,p) in enumerate(zip(V,probs)):
        P = minus(I,times(outer(v,v),Q(1,2)))
        W = [[P[i][a]*v[b] for a,b in basis] for i in range(d)]
        w = (0 if l<d-1 else (1 if l==d-1 else -1))
        mu = Q(3,4) if l==d-1 else -Q(1,4)
        rhs = [row[-1]*w for row in mul(P,minus(L,times(I,mu)))]
        H = plus(H,times(mul(transpose(W),W),p/2))
        g = [x+p*sum(y*z for y,z in zip(col,rhs))/2 for x,col in zip(g,zip(*W))]
        constant += p*sum(x*x for x in rhs)/2
    coef = solve(H,g)
    cost = scale*(constant-sum(x*y for x,y in zip(g,coef)))
    check(cost==Q(4,3*d*((d-1)**2+2)),d,cost)
    return gamma


def test_chain_cost():
    values = [chain_tangent(d) for d in range(3,9)]
    print("Chain tangents: 6 exact variational solves for both coefficients, d=3..8. Gamma(3)="+str(values[0])+".")


def test_chain_angle():
    # Directly bracket the least nontrivial support loss for an actual
    # complex phase using positive order on all d^2 complex variables.
    checked = 0
    for d in (3,4,5):
        _,V,probs,tau,_,_ = chain_data(d)
        s = 2*d*d
        R = diag([Q(0)]*s)
        for t in (0,1):
            for i,j,k in product(range(d),repeat=3):
                R[2*(i*d+j)+t][2*(i*d+k)+t] = tau[j][k]
        W = R
        for t in (0,1):
            v = [tau[i][j]*int(l==t) for i,j,l in product(range(d),range(d),range(2))]
            W = minus(W,outer(v,v))
        for x in (Q(1,100),Q(1,1000)):
            c,h = (1-x*x)/(1+x*x),2*x/(1+x*x)
            check(c*c+h*h==1)
            loss = R
            for z,(u,p) in enumerate(zip(V,probs)):
                v = [(a,Q(0)) for a in u]
                if z>=d-1:
                    v[-1] = (u[-1]*c,u[-1]*h)
                re,im = [],[]
                for (a,b),(e,f) in product(v,repeat=2):
                    # conjugate(v_i) * v_j, with both quadratures of X_ij.
                    r,t = (a*e+b*f)/2,(a*f-b*e)/2
                    re.extend((r,-t))
                    im.extend((t,r))
                loss = minus(loss,times(plus(outer(re,re),outer(im,im)),p))
            target = 16*x*x/(3*d*((d-1)**2+2))  # phi = 2 arctan x
            check(psd(minus(loss,times(W,target*Q(99,100)))))
            check(not psd(minus(loss,times(W,target*Q(101,100)))))
            checked += 1
    print(f"Shrinking phase: {checked} nonzero rational-circle phases bracketed by full matrix tests within 1% of the leading expression in twice the half-angle tangent.")


def test_oracle():
    # k separate copies of every edge, compared with N=kd copies
    # reduced modulo d. Compute distances at phi=pi/2 by integer sqrt.
    count = draws = 0
    for d,k in product(range(3,8),range(1,5)):
        n = d*k
        law = Counter()
        fibers = {}
        for r in product(range(k+1),repeat=d):
            T = sum(r)
            wt = prod(comb(k,x) for x in r)
            law[T] += wt
            a = tuple(x-y for x,y in zip(r,r[1:]))
            fibers.setdefault(a,Counter())[T] += wt
            draws += 1
        check(all(law[i]==comb(n,i) for i in range(n+1)))
        oracle = [Counter() for _ in range(d)]
        for t,x in law.items():
            oracle[t%d][t] = x
        def stats(C):
            residues = {j%d for j in C}
            check(len(residues)==1)
            rem, = residues
            z = [0]*4
            for t,wt in C.items():
                z[((t-rem)//d)%4] += wt
            return rem,sum(z),z[0]-z[2],z[1]-z[3]
        merged = [[0,0,0] for _ in range(d)]
        def scaled(C):
            _,w,a,b = stats(C)
            return isqrt(10**20*(w*w-a*a-b*b))
        for C in fibers.values():
            j,w,a,b = stats(C)
            merged[j] = [x+y for x,y in zip(merged[j],(w,a,b))]
        check(merged==[list(stats(C)[1:]) for C in oracle])
        coarse = sum(scaled(C) for C in oracle)
        detailed = sum(scaled(C) for C in fibers.values())
        # The coarse oracle always helps. For these sizes even the
        # lower enclosure beats the finer upper enclosure for k>1.
        # For k=1 only the two extreme counts are coherent, in both laws.
        check(0<detailed<=coarse<=10**10*(1<<n))
        check(detailed==coarse if k==1 else detailed+len(fibers)<=coarse)
        count += 1
    print(f"Root comparison: {draws} edge-count tuples in {count} cases. Binomial marginals, residue phase amplitudes and certified distance order.")


def modular_rank(rows):
    # Sparse elimination modulo 97. The reduction i -> 22 (mod 97)
    # gives a lower bound on each complex rank of the integral equations.
    piv = {}
    for row in rows:
        a = {x:y%97 for x,y in row.items() if y%97}
        while a:
            j = min(a)
            if j not in piv:
                inv = pow(a[j],-1,97)
                piv[j] = {x:y*inv%97 for x,y in a.items()}
                break
            v = a[j]
            for x,y in piv[j].items():
                s = (a.get(x,0)-v*y)%97
                if s:
                    a[x] = s
                else:
                    a.pop(x,None)
    return len(piv)


def test_connected():
    from itertools import combinations
    total = ranks = turns = 0
    check((22*22+1)%97==0)
    for d in range(3,8):
        D = 3*d-2
        A = list(range(d))
        B = list(range(d,2*d))
        C = [d]+list(range(2*d,D))+[2*d-1]
        level = {x:j for path in (A,B,C) for j,x in enumerate(path)}
        def bonds(path):
            return [{a:0,b:2} for a,b in zip(path,path[1:])]
        def ends(path,z):
            return [{path[0]:0,path[-1]:z},{path[0]:0,path[-1]:(z+2)%4}]
        def family(x):
            return (bonds(A)+ends(A,1)+bonds(B)+bonds(C)+ends(B,x)
                    +[{A[1]:0,B[1]:0,C[1]:2}])
        V,U = family(1),family(0)
        check(len(V)==len(U)==3*d+2)
        for k in range(d):
            for lst in combinations(range(len(V)),k):
                total += 1
                if not any(j in lst for j in (len(V)-3,len(V)-2)):
                    continue
                chosen = {level[next(iter(V[j]))] for j in lst if d+1<=j<len(V)-3}
                cut = next(j for j in range(d-1) if j not in chosen)
                g = [0 if i<d else int(level[i]>cut)-int(1>cut) for i in range(D)]
                for j in lst:
                    check(len({(g[x]+U[j][x]-V[j][x])%4 for x in V[j]})==1)
        for active,H in enumerate((U,V)):
            # Full condition Xv parallel to v. The rays need no normalization.
            rows = []
            for v in H:
                c = {j:pow(22,t,97) for j,t in v.items()}
                i = next(iter(c))
                for a in range(D):
                    if a!=i:
                        rows.append({**{a*D+x:c[i]*y for x,y in c.items()},
                                     **{i*D+x:-c.get(a,0)*y for x,y in c.items()}})
            check(D*D-modular_rank(rows)==2-active)
            if not active:
                # The B-plus oblique projection, multiplied by two.
                for j,v in enumerate(H):
                    if j==len(H)-3:
                        check(v=={B[0]:0,B[-1]:0})
                    else:
                        check(sum((1 if t==0 else -1) for i,t in v.items() if i>=d)==0)
            ranks += 1
            for h in range(d):
                # Units of pi/(2d), phase pi/2. Every gauged input
                # is constant or consumes at most one phase qubit.
                alpha = 4*h-1
                g = [(level[i] if active or i<d else 1)*alpha for i in range(D)]
                for j,v in enumerate(H):
                    phase = [(g[i]+t*d)%(4*d) for i,t in v.items()]
                    if j==len(H)-1:
                        check(phase==[alpha%(4*d),alpha%(4*d),(alpha+2*d)%(4*d)])
                    else:
                        sign = int(j in (d,len(H)-2))
                        end = j in (d-1,d,len(H)-3,len(H)-2)
                        step = alpha if active or j<=d else 0
                        expected = (sign*2*d-step) if end else (2*d+step)
                        check((phase[1]-phase[0]-expected)%(4*d)==0,d,j,h,active)
                    turns += 1
    print(f"Connected designs: {total} sublists, {ranks} modular rank bounds with witnesses, {turns} individual root simulations.")


def test_posterior_synthesis():
    # A finite nonuniform book, then a different book. The posterior
    # replacement contracts total variation. Full-book average is uniform.
    count = 0
    for n in range(1,6):
        X = list(range(1<<n))
        for p,q in ((Q(1,10),Q(1,4)),(Q(1,4),Q(1,5))):
            def law(a,b,r):
                d = (a^b).bit_count()
                return r**d*(1-r)**(n-d)
            for book in (X,X[::2],X[:1]+X[1::2]):
                # Y and Z have the same kernel given U. Values in the
                # following two arrays are weights of the book indices
                # under ideal sampling and the implemented posterior.
                source = [sum(law(y,u,p) for u in book)/len(book) for y in X]
                a = [Q(1,len(book)) for u in book]
                b = [sum(law(y,u,p)/mass for y,mass in zip(X,source))/(len(book)*len(X))
                     for u in book]
                check(sum(a)==sum(b)==1)
                charge = sum(abs(v-Q(1,len(X))) for v in source)
                check(sum(abs(u-v) for u,v in zip(a,b))<=charge)
                # Reweight the joint Markov chain by the exact likelihood.
                # Here keep one output test, the unnormalized mass of X=Z.
                ideal = Q(0)
                actual = Q(0)
                r = q+p*(1-2*q)
                for y,s in zip(X,source):
                    mass = sum(law(y,u,p)*law(y,u,r) for u in book)/len(book)
                    ideal += mass
                    actual += mass/(s*len(X))
                check(abs(ideal-actual)<=charge)
                check(ideal==(1-q-2*(1-2*q)*p*(1-p))**n)
                if len(book)==len(X):
                    check(not charge)
                count += 1
    print(f"Posterior coding: {count} small books, input mass, likelihood reweighting and collision probability.")


def test_qubit_seed():
    # Real unnormalized diagonal filter (a,b) on one qubit. Expand
    # before and after the Pauli basis change and trace over axes.
    tests = 0
    for a,b in ((1,1),(3,2),(4,1),(3,1)):
        p = Q((a-b)**2,2*(a*a+b*b))
        for n in range(1,9):
            amps = [a**(n-j.bit_count())*b**j.bit_count() for j in range(1<<n)]
            norm = sum(w*w for w in amps)
            check(norm==(a*a+b*b)**n)
            for r in range(n+1):
                retain = [u if j.bit_count()<=r else 0 for j,u in enumerate(amps)]
                norm2 = sum(v*v for v in retain)
                check(norm2==sum(comb(n,k)*a**(2*(n-k))*b**(2*k) for k in range(r+1)))
                # Exact Walsh transform of all retained diagonal entries.
                v = retain[:]
                h = 1
                while h<len(v):
                    for i in range(0,len(v),2*h):
                        for j in range(i,i+h):
                            v[j],v[j+h] = v[j]+v[j+h],v[j]-v[j+h]
                    h *= 2
                check(sum(t*t for t in v)==(1<<n)*norm2)
                if r==n:
                    for j,t in enumerate(v):
                        check(Q(t*t,(1<<n)*norm2)==p**j.bit_count()*(1-p)**(n-j.bit_count()))
                # u=1/3 in the normalized Schatten bound corresponds
                # to exponent (1-u)/(1+u)=1/2. Square to compare.
                W = sum(t*t*3**(n-j.bit_count()) for j,t in enumerate(v))
                rank = sum(bool(t) for t in retain)
                check(Q(W,3**n*(1<<n)*norm2)**2<=Q(rank,1<<n))
                tests += 1
    print(f"Pauli expansion: {tests} finite diagonal seeds, Parseval and one rank-sensitive tilt each.")


def test_weighted_fourth():
    # Noncommuting basis in an unequal product density. Exact linear
    # combinations at degree one, with independent checks of centering.
    count = 0
    A = [[0,1],[0,0]]
    B = [[0,0],[1,0]]
    I = diag([1,1])
    def kron(a,b):
        return [[x*y for x in ra for y in rb] for ra in a for rb in b]
    def tp(a,b):
        return mul(list(zip(*a)),b)
    for p in (Q(1,3),Q(1,2),Q(9,10)):
        W = diag([p,1-p])
        L = [I,A,B,diag([1-p,-p])]
        for j,k in product(range(4),repeat=2):
            check((tr(mul(W,tp(L[j],L[k])))!=0)==(j==k))
        for i,j in product((1,2,3),repeat=2):
            for r in (Q(-2),Q(1),Q(3,2)):
                s = kron(W,W)
                X,Y = kron(L[i],I),kron(I,L[j])
                F = plus(kron(I,I),plus(times(X,r),Y))
                H = tp(F,F)
                second = tr(mul(s,H))
                check(second==1+r*r*tr(mul(W,tp(L[i],L[i])))+tr(mul(W,tp(L[j],L[j]))))
                fourth = tr(mul(s,mul(H,H)))
                bound = 16*16/min(p,1-p)**2
                check(second**2<=fourth<=bound*second**2)
                count += 1
    print(f"Low-degree moment: {count} weighted noncommuting examples, centered basis and fourth-power bounds.")


if __name__ == "__main__":
    test_paths()
    test_block_matrix()
    test_tangent()
    test_tilt()
    test_posterior_synthesis()
    test_qubit_seed()
    test_weighted_fourth()
    test_nonuniform_assistance()
    test_chain_lists()
    test_chain_cost()
    test_chain_angle()
    test_oracle()
    test_connected()
