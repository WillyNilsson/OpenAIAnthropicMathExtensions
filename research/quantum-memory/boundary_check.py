"""Exact finite controls for boundary.tex. Python 3.11+ standard library.

The all-size compression statements are written mathematics. These
rational checks cover particular inequalities and identities only.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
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
    for n,r,d in ((2,0,2),(2,1,3),(3,2,2),(3,3,4)):
        labels = list(product(range(2),repeat=n))
        for rank in (1,2,3):
            u = [[rng.randrange(-2,3) for _ in range(rank)] for _ in range(len(labels)*d)]
            v = [[rng.randrange(-3,4) for _ in range(rank)] for _ in range(len(labels)*d)]
            a = mul(u,trans(v))
            norm = tr(square(a))
            b = [[x if hamming(labels[i//d],labels[j//d])<=r else 0
                  for j,x in enumerate(row)] for i,row in enumerate(a)]
            p = tr(square(b))
            gram = square(b)
            fourth = tr(mul(gram,gram))
            check(norm>0 and p>0 and p**4<=rank*norm**2*fourth)
            # Opposite products make identical fourth traces, but their
            # diagonal block sum bounds can be different.
            def stats(A):
                total = top = 0
                for l in range(0,len(A),d):
                    D = [row[l:l+d] for row in A[l:l+d]]
                    top = max(top,max(sum(map(abs,row)) for row in D))
                    total += tr(mul(D,D))
                return total,top
            rowpow,alpha = stats(gram)
            colpow,beta = stats(square(trans(b)))
            check(rowpow<=alpha*p and colpow<=beta*p)
            U = [sum(comb(n,j) for j in range(i+1)) for i in range(r+1)]
            cap = (r+1)**4*2**(2*r)*max(min(rowpow*U[i],colpow*U[r-i]) for i in range(r+1))
            check(fourth<=cap and fourth==tr(square(square(trans(b)))))
            count += 1
    print(f"Amplitude matrices: {count} rank-limited block tests with both orientations.")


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
