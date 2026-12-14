"""Finite rational checks for limit.tex. Run with Python 3.11+.

Includes oriented cycles, overlap and memory tests, and an exact sign code.
No numerical Haar quadrature or floating point eigenvectors are used.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product, permutations
from math import comb, factorial, prod


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def falling(n, k):
    return comb(n,k)*factorial(k)


def merge_word_size(perm):
    seen = set()
    length = 0
    for i in range(len(perm)):
        if i not in seen:
            seen.add(i)
            j = perm[i]
            while j != i:
                seen.add(j)
                length += 1
                j = perm[j]
    return length


@cache
def paired(word, down_up, up_down):
    """Wick recursion. A down-up pair and an up-down pair need not agree."""
    if not word:
        return Q(1)
    return sum((down_up if word[0] == 0 else up_down)
               *paired(word[1:j]+word[j+1:],down_up,up_down)
               for j in range(1,len(word)) if word[j] != word[0])


def ladder(word, mean):
    """Exact thermal trace of a word in b (0) and b* (1) by number basis.

    Balanced paths visit each edge equally often up and down, cancelling
    all square roots. The trace of the resulting polynomial in k follows
    from finite differences and E[binom(k,j)] = mean**j.
    """
    if 2*sum(word) != len(word):
        return Q(0)
    values = []
    for initial in range(len(word)//2+1):
        k, weight = initial, 1
        for bit in reversed(word):
            if bit:
                k += 1
            else:
                weight *= k
                k -= 1
        check(weight >= 0 and k == initial)
        values.append(weight)
    result, j = Q(0), 0
    while values:
        result += values[0]*mean**j
        j += 1
        values = [b-a for a,b in zip(values,values[1:])]
    return result


def test_ladder():
    cases = 0
    for lam in (Q(1,5), Q(1,2), Q(7,8)):
        mean = lam/(1-lam)
        for h in range(11):
            for word in product(range(2),repeat=h):
                check(ladder(word,mean) == paired(word,mean+1,mean))
                cases += 1
        check(ladder((0,1),mean)-ladder((1,0),mean) == 1)
    print(f"Thermal trace: {cases} ordered words agree with independent number-basis evaluation.")


def regular_moment(word,p):
    """All overlap patterns of transpositions with side E_01 or E_10
    on each of the two sites. Enumerate ordered slots and divide by two
    per cycle. Each pattern on v slots has (m)_v embeddings.
    """
    q = 1-p
    table = Counter()
    def recurse(depth,perm,first,last):
        v = len(perm)
        if depth == len(word):
            if first != last:
                return
            length = merge_word_size(perm)
            # K normalized by sqrt(m*(m-1)/2). Take m=L -> infinity.
            check(v-len(word)-length <= 0)
            table[v,length] += p**first.count(0)*q**first.count(1)
            return
        op = word[depth]
        for a in range(v+1):
            for b in range(max(v,a+1)+1):
                if a==b:
                    continue
                new = max(v,a+1,b+1)
                g = list(perm)+list(range(v,new))
                g[a],g[b] = g[b],g[a]
                f = first + [op]*(new-v)
                z = last + [op]*(new-v)
                if z[a] != op or z[b] != op:
                    continue
                z[a],z[b] = 1-op,1-op
                if sum(x!=y for x,y in zip(f,z)) <= 2*(len(word)-depth-1):
                    recurse(depth+1,g,f,z)
    recurse(0,[],[],[])
    return table


def direct_moment(word,p,m,L):
    """Act on every side bit string and track the permutation of C slots."""
    n = comb(m,2)
    result = Q(0)
    for bits in product(range(2),repeat=m):
        terms = {(bits,tuple(range(m))):1}
        for s in reversed(word):
            future = Counter()
            for (a,perm),mult in terms.items():
                for j in range(m):
                    for k in range(j):
                        if a[k] == a[j] == 1-s:
                            b = list(a)
                            b[k],b[j] = s,s
                            u = list(perm)
                            u[j],u[k] = u[k],u[j]
                            future[tuple(b),tuple(u)] += mult
            terms = future
        for (z,perm),mult in terms.items():
            if z == bits:
                result += mult*p**bits.count(0)*(1-p)**bits.count(1)/L**merge_word_size(perm)
    return result/n**(len(word)//2)


def test_patterns():
    count = finite = 0
    for h in [2,4,6]:
        for word in product(range(2),repeat=h):
            p = Q(2,3)
            x = regular_moment(word,p)
            limit = sum(v for (j,k),v in x.items() if j-h-k==0)*Q(2**(h//2),2**h)
            check(limit == paired(word,p*p,(1-p)**2),word,x)
            count += 1
            for m,L in [(3,2),(5,3),(5,8)]:
                raw = sum(v*falling(m,j)/L**k for (j,k),v in x.items())/2**h
                check(raw/comb(m,2)**(h//2)==direct_moment(word,p,m,L),word,m,L)
                finite += 1
    print(f"Group test: {count} noncommuting moment limits, {finite} full finite bit-string comparisons.")


def test_phase():
    # A primitive 2r-th phase. Summing over uniform labels kills every
    # nonconstant charge of magnitude < r. Phase difference is pi/r.
    cases = 0
    for r in range(2,11):
        for j in range(1,r+1):
            for charge in range(-j,j+1):
                out = []
                for hypothesis in (0,1):
                    counts = Counter((charge*(hypothesis+2*k))%(2*r) for k in range(r))
                    support = sorted(counts)
                    if len(support)>1:
                        # Verify the full regular polygon with equal multiplicities.
                        step = 2*r//len(support)
                        check(support == list(range(support[0],2*r,step)))
                        check(len(set(counts.values()))==1)
                        out.append(0)
                    else:
                        check(support[0] in (0,r))
                        out.append(r if support[0]==0 else -r)
                check((out[0]!=out[1]) == (abs(charge)==r))
                cases += 1
    anchors = [(1,Q(1),Q(0)),(2,Q(0),Q(1)),(3,Q(-1,3),Q(-2,3))]
    rows = [tuple(sum(a**j*x[k] for a,*x in anchors) for k in range(2)) for j in (1,2,3)]
    check(rows==[(0,0),(-2,-2),(-8,-10)])
    check(rows[1][0]*rows[2][1]-rows[1][1]*rows[2][0]==4)
    print(f"Phase example: {cases} polygon sums and anchor determinant 4.")


def test_units():
    """Conjugate every thermal basis by a rational Householder reflection."""
    def mm(a,b):
        return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
    def outer(u,v):
        return [[x*y for y in v] for x in u]
    def trace(a):
        return sum(a[i][i] for i in range(len(a)))
    def scale(a,s):
        return [[s*x for x in row] for row in a]
    count = 0
    for lam in [Q(1,4),Q(1,2),Q(3,4)]:
        for d in range(2,8):
            p = [lam**k*(1-lam)/(1-lam**d) for k in range(d)]
            w = list(range(1,d+1))
            norm = sum(x*x for x in w)
            V = [[(i==j)-Q(2*x*y,norm) for j,y in enumerate(w)] for i,x in enumerate(w)]
            # V is real symmetric and orthogonal, so V diag(p) V has the
            # following expression using V's rows as the new basis vectors.
            B = mm(V,[scale([row],p[i])[0] for i,row in enumerate(V)])
            check(trace(B)==1)
            U = [outer(V[0],row) for row in V]
            for k,l in product(range(d),repeat=2):
                check(mm(U[l],B) == scale(mm(B,U[l]),lam**l))
                prepared = scale(mm(mm(list(zip(*U[k])),B),U[l]),1/p[0])
                unit = mm(list(zip(*U[k])),U[l])
                check(prepared == outer(V[k],V[l]))
                check(trace(prepared) == (k==l))
                check(prepared == scale(mm(unit,B),1/p[l]))
                check((prepared == scale(mm(unit,B),1/p[k])) == (k==l))
                count += 1
    print(f"Reverse channel: {count} rotated matrix units and off-diagonal orientation controls.")


def test_oriented_cycles():
    """r=3, genuinely oriented side matrix and correlated E,F weight."""
    G = list(permutations(range(3)))
    one = (0,1,2)
    gamma = (1,2,0)
    rev = (0,2,1)
    def mul(g,h):
        return tuple(g[h[i]] for i in range(3))
    def inv(g):
        return tuple(g.index(j) for j in range(3))
    def act(g,x):
        return tuple(x[j] for j in inv(g))
    def orbit(u,v):
        return {(act(g,u),act(g,v)) for g in (one,gamma,inv(gamma))}
    A = orbit((0,0,1),(1,0,1))
    Ad = {(v,u) for u,v in A}
    flip = lambda a:{(act(rev,u),act(rev,v)) for u,v in a}
    sharp = flip(Ad)
    check(flip(A)!=A and len(A)==3)
    # R_EF block diagonal on F. Qubit marginal diag(2,1)/3.
    blocks = (((6,1),(1,2)),((8,1),(1,3)),((2,-2),(-2,3)))
    check(all(b[0][0]*b[1][1]>b[0][1]**2 for b in blocks))
    check(all(sum(b[i][j] for b in blocks)==(16 if i==j==0 else 8 if i==j else 0)
              for i,j in product(range(2),repeat=2)))
    bits = list(product(range(3),repeat=3))
    def weight(x):
        return Q(2**x.count(0),27)
    # The right multiplication and J orientation cannot be interchanged.
    check(all(2*weight(v)==weight(u) for u,v in A))
    def pair(a,d):
        return sum(weight(u) for u,v in a if (v,u) in flip(d))
    check(pair(A,sharp)==Q(4,9) and pair(sharp,A)==Q(2,9))
    check(pair(A,Ad)==pair(Ad,A)==0)

    def wordtrace(left,a,right):
        # tr(U_left (a tensor 1) U_right R^tensor3) on all E,F strings.
        val = 0
        for f in bits:
            if act(left,act(right,f))!=f:
                continue
            for u,v in a:
                x = act(left,u)
                y = act(inv(right),v)
                val += prod(blocks[f[j]][y[j]][x[j]] for j in range(3))
        return Q(val,24**3)
    # Coefficients of W^-1 are computed recursively by convolution.
    deg = {g:merge_word_size(g) for g in G}
    coeff = [Counter({one:1})]
    for _ in range(5):
        row = Counter()
        for g in G:
            if 0<deg[g]<=len(coeff):
                for h,c in coeff[len(coeff)-deg[g]].items():
                    row[mul(g,h)] -= c
        coeff.append(row)
    count = 0
    for g,a in [(gamma,A),(inv(gamma),flip(A))]:
        mu = wordtrace(one,a,inv(g))
        check(mu and mu!=wordtrace(one,a,g))
        for adj in (False,True):
            traces = {}
            for h in G:
                gh = mul(g,h)
                if adj:
                    t = wordtrace(inv(h),{(v,u) for u,v in a},gh)
                else:
                    t = wordtrace(one,a,mul(h,inv(gh)))
                check(t==mu)
                traces[h] = t
            for power in range(6):
                total = sum(c*traces[h] for j,row in enumerate(coeff) for h,c in row.items()
                            if j+deg[mul(g,h)]==power)
                check(total==0)
                count += 1
    print(f"Oriented cycles: {count} internal cancellations, mean {mu}, inverse-pair weights 4/9 and 2/9.")


def test_overlap_boundary():
    """Moving pair with a rare full-rank block, a pure pair, and an exact list."""
    # The rare qubits have eigenvalues 4/5 and 1/5, and axes Z and X.
    # Their square roots in the computational basis are (1/sqrt5)
    # times matrices diag(2,1) and [[3,1],[1,3]]/2.
    # Affinity = 9/10. f^2 = tr(rho*sigma) + 2 sqrt(det(rho)*det(sigma)).
    a = Q(9,10)
    f2 = Q(1,2)+2*Q(4,25)
    check(f2==Q(41,50) and a*a < f2 <= a)
    # Rational enclosure for the root and a nonvanishing defect on products.
    for n in (2,3,7,31,256,1024):
        lower = (1+(Q(905,1000)-1)/n)**n-(1+(a-1)/n)**n
        check(Q(905,1000)**2 < f2 and lower>Q(1,250))
        check((1-Q(1,n))**n < Q(37,100))
        check((1+Q(1,n))**n < 3)
    # Two bases in dimension D, optimal fidelity (1+K/D)/2 for K|D.
    # If e_j lies in the first, the K-block pinching in the other has
    # eigenvalue K/D on e_j because all the block probabilities equal K/D.
    # Check via +/- Walsh matrices, using explicitly all unnormalized blocks.
    count = 0
    for d in (2,4,8,16):
        H = [[(-1)**((j&k).bit_count()) for k in range(d)] for j in range(d)]
        for k in range(1,d+1):
            if d%k:
                continue
            for j in range(d):
                # Apply the pinched density to the input basis vector.
                ans = [0]*d
                for off in range(0,d,k):
                    col = [sum(H[i][l]*H[j][l] for l in range(off,off+k)) for i in range(d)]
                    for i in range(d):
                        ans[i] += col[i]*col[j]
                check(ans==[d*k*(i==j) for i in range(d)])
                count += 1
    print(f"Rank boundary: six rare-event scales and {count} Walsh reconstruction tests.")


def test_matrix_identity():
    """Exact alternating-product controls and a noncommuting score witness."""
    def mm(A,B):
        return tuple(tuple(sum(u*v for u,v in zip(row,col)) for col in zip(*B)) for row in A)
    def eye(d):
        return tuple(tuple(int(i==j) for j in range(d)) for i in range(d))
    def unit(d,i,j):
        return tuple(tuple(int(l==i and r==j) for r in range(d)) for l in range(d))
    def linear(mats,cs):
        return tuple(tuple(sum(c*a for c,a in zip(cs,x)) for x in zip(*rows))
                     for rows in zip(*mats))
    def alt(mats):
        # Subset recursion for the unnormalized alternating product.
        @cache
        def rec(idx):
            if not idx:
                return eye(len(mats[0]))
            return linear([mm(mats[i],rec(idx[:j]+idx[j+1:])) for j,i in enumerate(idx)],
                          [(-1)**j for j in range(len(idx))])
        return rec(tuple(range(len(mats))))
    cases = 0
    from itertools import combinations
    for d in (2,3,4):
        for k in range(1,d):
            path = [unit(d,i,j) for i in range(k) for j in (i,i+1)]
            check(alt(path)==unit(d,0,k))
        if d<=3:
            for mats in combinations([unit(d,i,j) for i,j in product(range(d),repeat=2)],2*d):
                check(not any(any(row) for row in alt(mats)))
                cases += 1
    # Full rank qutrit ensemble of 8 equally likely perturbations of I/3.
    # Their z=1 scores A are all -3*rho/1280 as checked below.
    d = 3
    I = eye(d)
    terms = [linear([unit(d,0,0),I],[3,-1]),
             linear([unit(d,0,1),unit(d,1,0)],[1,1]),
             linear([unit(d,1,1),I],[3,-1]),
             linear([unit(d,1,2),unit(d,2,1)],[1,1])]
    states = [linear([I,h],[Q(1,3),Q(sign,12)]) for h in terms for sign in (-1,1)]
    check(linear(states,[Q(1,8)]*8)==linear([I],[Q(1,3)]))
    for a in states:
        for i,row in enumerate(a):
            check(row[i]>sum(abs(x) for j,x in enumerate(row) if i!=j))
    def score(a,z):
        S = [linear([a],[Q(3,1+h*z)]) for h in (1,2,4)]
        check(all(linear([b],[Q(1+h*z,3)])==a for b,h in zip(S,(1,2,4))))
        return linear([linear(S,[1,-3,2])],[Q(z,8*len(states)*(1+z))])
    C = alt([score(a,1) for a in states[1::2]])
    check(C==linear([alt(terms)],[Q(1,12)**4*Q(-3,1280)**4]))
    lower = sum(x*x for row in C for x in row)/(3*factorial(4)**2*4**2)
    check(lower>0)
    print(f"Matrix sizes: {cases} alternating zeros, six larger corners and a positive qutrit lower bound.")


def test_scalar_ensemble():
    """One exact evaluation of Delta_1 via the geometric word covariance.

    The four states are the two real qubit bases (+/- X, +/- Z).
    tau=I/2. For z=u^2 all letters equal a scalar c(z) times a projector.
    Compute q=E c(z)^2 and enclose it with rational arithmetic.
    """
    from math import isqrt
    # Partial fractions after multiplying c(u^2)^2 by 1/(1+u^2).
    table = {1:(Q(3737,20736),Q(127,1728),Q(11,384),Q(1,96),Q(1,256)),
             2:(Q(-45,128),Q(9,128)),4:(Q(-23,1296),Q(1,432))}
    # Common denominator has degree 9. Ten evaluations suffice.
    for z in range(10):
        c = Q(z,16*(1+z))*(Q(1,1+z)-Q(3,1+2*z)+Q(2,1+4*z))
        check(c*c/(1+z)==sum(a/(1+h*z)**j for h,row in table.items()
                             for j,a in enumerate(row,1)))
    b = {h:sum(a*Q(comb(2*j,j),4**j) for j,a in enumerate(row)) for h,row in table.items()}
    sc = 10**45
    y = isqrt(2*sc*sc)
    ends = [b[1]+b[2]*Q(v,2*sc)+b[4]/2 for v in (y,y+1)]
    check(min(ends)>0 and max(ends)<1)
    # The letter channel has eigenvalues q/2, q/4, 0, q/4 on I,X,Y,Z.
    # The word channel (2I-Phi)^-1 has eigenvalues l0,l1,l2,l1.
    # In its Pauli Kraus decomposition both X,Z have weight (l0-l2)/4.
    # The Y weight is (l0+l2-2l1)/4. Only anticommuting pairs contribute.
    def bounds(q):
        return 1/(2-q/2),1/(2-q/4),Q(1,2)
    x0,x1,x2 = bounds(min(ends))
    y0,y1,y2 = bounds(max(ends))
    ux,uy = (x0-y2)/4,(x0+x2-2*y1)/4
    vx,vy = (y0-x2)/4,(y0+y2-2*x1)/4
    check(0<ux<=vx and 0<uy<=vy)
    low,high = 2*ux*(ux+2*uy),2*vx*(vx+2*vy)
    digits = low*10**26//1
    check(digits>0 and digits==high*10**26//1)
    print(f"Word covariance: exact radical enclosure for four qubit states, floor(10^26 Delta_1) = {digits}.")


def test_sign_list():
    """Exact parity-shell and XOR-average comparisons for a [15,11,3] code."""
    from math import prod
    t = 15
    columns = range(1,16)
    dual = [sum(1<<j for j,h in enumerate(columns) if (h&u).bit_count()%2)
            for u in range(16)]
    check(min(w.bit_count() for w in dual if w)==8)
    def syndrome(x):
        s = 0
        for j,h in enumerate(columns):
            if x>>j&1:
                s ^= h
        return s
    code = [x for x in range(1<<t) if not syndrome(x)]
    check(len(set(code))==2048 and min(x.bit_count() for x in code if x)==3)
    B = [0]+[1<<j for j in range(t)]
    U = {i^j for i,j in product(B,repeat=2)}
    check(not any((i^j) in dual for i,j in product(U,repeat=2) if i!=j))
    rows = [[1-2*((s&x).bit_count()%2) for s in B] for x in code]
    count = 0
    for n in (15,18,31):
        # counts[k] is the common numerator of P_S per subset of size k.
        counts = [1]+[0]*t
        for _ in range(n):
            counts = [(64*n-t)*counts[j]+(j*counts[j-1] if j else 0)
                      +((t-j)*counts[j+1] if j<t else 0) for j in range(t+1)]
        check(sum(comb(t,k)*v for k,v in enumerate(counts))==(64*n)**n)
        # Compare with Krawtchouk inversion for every weight.
        for j in range(t+1):
            fourier = sum((-1)**k*comb(j,k)*comb(t-j,h)*(64*n-2*(k+h))**n
                          for k in range(j+1) for h in range(t+1-j))
            check(fourier==counts[j]*(1<<t))
        for rank in (1,2,3):
            # Real matrix elements proportional to sqrt(P_S P_T) C_ST
            # yield rational amplitudes. Keep the common denominator implicit.
            L = [tuple((13*s+2*i+rank)%7-3 for i in range(rank)) for s in B]
            R = [tuple((5*s-3*i+rank)%11-5 for i in range(rank)) for s in B]
            def dot(x,y):
                return sum(a*b for a,b in zip(x,y))
            m = [counts[s.bit_count()] for s in B]
            amps = Counter()
            for i,j in product(range(len(B)),repeat=2):
                amps[B[i]^B[j]] += m[i]*m[j]*dot(L[i],R[j])
            target = sum(a*a for a in amps.values())
            direct = 0
            for sign in rows:
                v = [a*b for a,b in zip(sign,m)]
                direct += sum(dot(v,x)*dot(v,y) for x,y in zip(zip(*L),zip(*R)))**2
            check(target and direct==len(code)*target)
            count += 1
    # Deliberately break the dual distance by fixing one bit.
    # The characters of 0 and 1 now coincide.
    fixed = [row for row in rows if row[1]==1]
    check(sum((row[0]+row[1])**2 for row in fixed)==4*len(fixed)>2*len(fixed))
    print(f"Sign code: 2048 words, 48 parity counts, {count} full XOR fidelity sums and a dual-distance control.")


if __name__ == '__main__':
    test_ladder()
    test_patterns()
    test_phase()
    test_units()
    test_oriented_cycles()
    test_overlap_boundary()
    test_matrix_identity()
    test_scalar_ensemble()
    test_sign_list()
