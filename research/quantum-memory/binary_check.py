"""Exact finite tests for Two states and the cost of quantum memory.

Run with python3 -I -S -B binary_check.py. No external files or packages.
Arithmetic below uses integers, rational numbers and prime fields.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations, product, combinations
from math import comb, factorial
from random import Random


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def trans(A):
    return [list(row) for row in zip(*A)]


def mm(A, B, p=None):
    t = trans(B)
    out = [[sum(x*y for x,y in zip(row,col)) for col in t] for row in A]
    return [[x % p for x in row] for row in out] if p else out


def kron(A, B):
    return [[a*b for a in row for b in line] for row in A for line in B]


def lin(A, B, a=1, b=1):
    return [[a*x+b*y for x,y in zip(r,s)] for r,s in zip(A,B)]


def scale(A, x):
    return [[a*x for a in row] for row in A]


def flat(A):
    return [a for row in A for a in row]


def trace(A):
    return sum(row[j] for j,row in enumerate(A))


def reduce_mod(rows, p, width=None):
    a = [[x % p for x in row] for row in rows]
    n = len(a[0]) if width is None else width
    rank = 0
    for j in range(n):
        k = next((i for i in range(rank,len(a)) if a[i][j]), None)
        if k is None:
            continue
        a[rank], a[k] = a[k], a[rank]
        t = pow(a[rank][j], -1, p)
        a[rank] = [x*t % p for x in a[rank]]
        for i in range(len(a)):
            if i != rank and a[i][j]:
                a[i] = [(x-a[i][j]*y) % p for x,y in zip(a[i],a[rank])]
        rank += 1
        if rank == len(a):
            break
    return rank, a


def charpoly(A, p):
    # Newton identities for the monic polynomial. Degree < p.
    n = len(A)
    check(n < p)
    t = []
    coef = [1]
    power = eye(n)
    for j in range(1,n+1):
        power = mm(power,A,p)
        t.append(trace(power) % p)
        coef.append(-sum(a*b for a,b in zip(coef,reversed(t)))*pow(j,-1,p) % p)
    return coef


def gcd_mod(f,g,p):
    a, b = list(f), list(g)
    while b and b[0] == 0:
        b.pop(0)
    while b:
        while len(a) >= len(b):
            z = a[0]*pow(b[0],-1,p) % p
            a = [(x-z*y) % p for x,y in zip(a,b)]+a[len(b):]
            while a and not a[0]:
                a.pop(0)
        a,b = b,a
    return [x*pow(a[0],-1,p) % p for x in a]


def lawrence(ii):
    A = [[int(i == j)*(1+i//2) for j in range(8)] for i in range(8)]
    B = [[0]*8 for _ in range(8)]
    for k in (1,2,3):
        for i in range(2):
            B[i][2*k+i] = B[2*k+i][i] = 1
    for i in range(2):
        B[2+i][4+1-i] = ii
        B[4+1-i][2+i] = -ii
        B[2+i][6+i] = ii*(-1)**i
        B[6+i][2+i] = -ii*(-1)**i
    return A,B


def simple_witness(p, ii):
    A,B = lawrence(ii)
    X = [[1,0,0],[0,2,0],[0,0,3]]
    Y = [[4,1,-ii],[1,5,1],[ii,1,6]]
    Z = lin(kron(A,X),kron(B,Y))
    f = charpoly(Z,p)
    derivative = [(24-i)*x % p for i,x in enumerate(f[:-1])]
    return f,gcd_mod(f,derivative,p)


def test_matrix_size():
    p, ii = 29, 12
    check((ii*ii+1) % p == 0)
    A,B = lawrence(ii)
    J = kron(eye(4),[[0,1],[-1,0]])
    for U in (A,B):
        check(mm(J,U,p) == mm(trans(U),J,p))
    # Span all words by independent right extensions over a prime field.
    basis = {}
    words = []
    def add(w):
        f = [x % p for x in flat(w)]
        for col,row in basis.items():
            if f[col]:
                f = [(x-f[col]*y) % p for x,y in zip(f,row)]
        c = next((j for j,x in enumerate(f) if x),None)
        if c is not None:
            v = pow(f[c],-1,p)
            basis[c] = [x*v % p for x in f]
            words.append(w)
    add(eye(8))
    for w in words:
        for u in (A,B):
            add(mm(w,u,p))
    check(len(words) == 64)
    poly,g = simple_witness(p,ii)
    check(g == [1] and poly == [1,25,5,17,7,3,14,9,9,13,7,27,3,0,23,28,
                                 4,16,27,0,12,6,8,2,25])
    print("Size eight: 64 independent words mod 29, a square-free size-three probe of degree 24, constant term 25.")


def add_shift(out, f, shift, weight):
    for m,c in f.items():
        out[m+shift] += c*weight


def convadd(out, f, g, scale=1):
    for m,c in f.items():
        add_shift(out,g,m,scale*c)


def exact_div(f,k):
    check(all(v % k == 0 for v in f.values()))
    return {m:v//k for m,v in f.items() if v}


def pencil_coefficients():
    # Simultaneous unitary reduction X=diag(a,b), Y=[[c,e],[e,d]].
    # Each exponent uses five bits, with no carry through degree sixteen.
    # An entry is an ordered pair of sparse integer polynomials.
    A,B = lawrence(99)
    u = [1 << (5*j) for j in range(5)]
    n = 16
    power = [[({0:1} if i == j else {}, {}) for j in range(n)] for i in range(n)]
    traces = []
    for _ in range(n):
        nxt = []
        tr = defaultdict(int)
        im = defaultdict(int)
        for i in range(n):
            col, s = divmod(i,2)
            line = []
            for j in range(n):
                x,y = defaultdict(int),defaultdict(int)
                for d in (0,1):
                    add_shift((x,y)[d],power[i][j][d],u[s],A[col][col])
                for other,b in enumerate(B[col]):
                    if not b:
                        continue
                    for t in (0,1):
                        z = u[4] if s != t else u[2+s]
                        re,iv = power[2*other+t][j]
                        if abs(b) == 99:
                            add_shift(x,iv,z,-b//99)
                            add_shift(y,re,z,b//99)
                        else:
                            add_shift(x,re,z,b)
                            add_shift(y,iv,z,b)
                if i == j:
                    add_shift(tr,x,0,1)
                    add_shift(im,y,0,1)
                line.append((exact_div(x,1),exact_div(y,1)))
            nxt.append(line)
        check(not any(im.values()))
        power = nxt
        traces.append(exact_div(tr,1))
    # Characteristic polynomial from Newton sums.
    poly = [{0:1}]
    for k in range(1,n+1):
        row = defaultdict(int)
        for a,b in zip(poly,reversed(traces[:k])):
            convadd(row,a,b,-1)
        poly.append(exact_div(row,k))
    return poly


def test_symbolic_square():
    poly = pencil_coefficients()
    root = [{0:1}]
    for k in range(1,9):
        nxt = defaultdict(int,poly[k])
        for j in range(1,k):
            convadd(nxt,root[j],root[k-j],-1)
        root.append(exact_div(nxt,2))
    for k in range(17):
        out = defaultdict(int)
        for j in range(max(k-8,0),min(k,8)+1):
            convadd(out,root[j],root[k-j])
        check(exact_div(out,1) == poly[k])
    print(f"Symbolic size-two probe: {sum(map(len,poly))} nonzero integer terms and {sum(map(len,root))} in the monic square root.")


def inv(A, p):
    n = len(A)
    rk, m = reduce_mod([r+e for r,e in zip(A,eye(n))], p, n)
    if rk != n:
        return None
    return [r[n:] for r in m]


def gamma(i, l):
    a = [[0]*(1<<l) for _ in range(1<<l)]
    for j in range(1<<l):
        a[j^(1<<i)][j] = (-1)**((j & ((1<<i)-1)).bit_count())
    return a


def rand_symmetric(rng, k, p):
    v = [[rng.randrange(p) for _ in range(k)] for _ in range(k)]
    return lin(v,trans(v))


def blocked(p, h, k, rng):
    # Schur complement on one base. The last vacuum/top block
    # should vanish when k <= h. Use one more size as a control.
    l = h+1
    d = 2**l
    Id = eye(d)
    R = rand_symmetric(rng,k,p)
    X = rand_symmetric(rng,k,p)
    Y = rand_symmetric(rng,k,p)
    L = [[(i.bit_count()+1)*int(i == j) for j in range(d)] for i in range(d)]
    C = lin(kron(L,X),kron(Id,R))
    coeff = []
    for i in range(l):
        g = gamma(i,l)
        S = lin(Id,g,2,1)
        J = inv(lin(R, X, 1, 21+i),p)
        if J is None:
            return None
        F = mm(Y,mm(J,Y,p),p)
        coeff.append(flat(F))
        C = lin(C,kron(mm(S,S),F),1,-pow(4,-1,p))
    A = inv(C,p)
    if A is None:
        return None
    rk = reduce_mod(coeff,p)[0]
    return rk, any(x for row in A[:k] for x in row[-k:])


def test_exterior():
    p = 1009
    rng = Random(88021)
    matched = controls = full = 0
    for h in range(1,4):
        l = h+1
        d = 1 << l
        for i in range(l):
            g = gamma(i,l)
            check(trans(g) == g and mm(g,g) == eye(d))
            for j in range(i):
                w = gamma(j,l)
                check(mm(g,w) == scale(mm(w,g),-1))
        for k in range(1,h+2):
            trials = 0
            while trials < 10:
                z = blocked(p,h,k,rng)
                if z is None:
                    continue
                rank, nonzero = z
                check(rank <= k)
                if k <= h:
                    matched += 1
                    full += int(rank == k)
                    check(not nonzero)
                else:
                    controls += int(nonzero)
                trials += 1
    check(controls > 0)
    print(f"Exterior blocks: {matched} zero vacuum-to-top transfers, {full} full coefficient ranks and {controls} nonzero larger-size controls.")


def example_pencil(h):
    # Two bases, X and Z as internal involutions. No group and no pad.
    # Return Lambda with an unnormalized negative value at the center,
    # and twice B so that every entry is integral.
    l = h+1
    d = 1 << l
    w = 1+2*d*(1+l)
    labels = [0]*w
    H = [[0]*(2*w) for _ in range(2*w)]
    def edge(a,b,T):
        for i,j in product(range(2),repeat=2):
            H[2*a+i][2*b+j] = H[2*b+j][2*a+i] = T[i][j]
    for v in range(2):
        J = ([[0,1],[1,0]],[[1,0],[0,-1]])[v]
        b = 1+v*(l+1)*d
        for x in range(d):
            labels[b+x] = 1+v*(2*l+1)+x.bit_count()
        edge(0,b,scale(eye(2),2))
        edge(0,b+d-1,scale(J,2))
        for i in range(l):
            g = gamma(i,l)
            s = b+(i+1)*d
            for x in range(d):
                labels[s+x] = 2+v*(2*l+1)+l+i
                edge(b+x,s+x,scale(eye(2),2))
                y = x^(1<<i)
                edge(b+y,s+x,scale(eye(2),g[y][x]))
    labels[0] = -sum(labels)
    return [i for i in labels for _ in range(2)],H


def centralizer_dim(levels,B,p):
    # Only variables allowed to commute with the first, diagonal marker.
    n = len(B)
    adj = [[(j,w) for j,w in enumerate(row) if w] for row in B]
    basis = {}
    blocks = Counter(v % p for v in levels)
    for i,j in product(range(n),repeat=2):
        row = {}
        for k,x in adj[i]:
            if (levels[k]-levels[j]) % p == 0:
                row[k*n+j] = x
        for k,x in adj[j]:
            if (levels[k]-levels[i]) % p == 0:
                row[i*n+k] = row.get(i*n+k,0)-x
        while row:
            t = min(row)
            v = row[t] % p
            if not v:
                del row[t]
            elif t not in basis:
                a = pow(v,-1,p)
                basis[t] = {s:v*a % p for s,v in row.items() if v % p}
                break
            else:
                for s,c in basis[t].items():
                    row[s] = (row.get(s,0)-c*v) % p
    return sum(a*a for a in blocks.values())-len(basis)


def test_generation():
    dims = []
    for h in (1,2,3):
        levels,B = example_pencil(h)
        check(sum(levels) == 0 and B == trans(B))
        check(centralizer_dim(levels,B,1009) == 1)
        dims.append(len(B))
    print("Scalar commutants certified modulo 1009 for real symmetric orders "+", ".join(map(str,dims))+".")


def small_groups():
    # Cyclic order five and the full permutation group S3.
    a = tuple(range(5))
    b = tuple(permutations(range(3)))
    yield a,lambda x,y:(x+y) % 5,(1,2),[1,1,1,1,1]
    yield b,lambda x,y:tuple(x[i] for i in y),((1,0,2),(1,2,0)),[1,1,2]


def test_finite_groups():
    counts = []
    first = []
    for group,mul,gens,dims in small_groups():
        paths = {group[0]}
        for _ in range(len(group)):
            paths |= {mul(x,y) for x in paths for y in gens}
        check(paths == set(group))
        check(sum(d*d for d in dims) == len(group))
        # Verify the regular class count, and hence the indicated dimensions.
        invs = {x:next(y for y in group if mul(x,y)==group[0]) for x in group}
        classes = {frozenset(mul(mul(x,y),invs[x]) for x in group) for y in group}
        check(len(classes) == len(dims))
        # Size one ancillary threshold. Exterior and generator qubit factors.
        factor = 2*(1+4*3*4)
        counts.append((factor*max(dims),1+factor*sum(dims)))
        first.append([sum(mul(y,x) == x for x in group)
                      for y in (*gens,mul(gens[0],gens[0]))])
    check(first == [[0,0,0],[0,0,6]])
    check(counts == [(98,491),(196,393)])
    print("Cyclic order five and S3: exact block maxima 98 versus 196 and total dimensions 491 versus 393.")


def test_complex_comparison():
    # Check formal power sums of the comparison alphabet by the companion,
    # independent of the analytic root bound. Check the first unmatched
    # order too. All calculations remain integral.
    n = 0
    for a in range(1,13):
        poly = [comb(a+i-1,i) for i in range(a+1)]
        mat = [[-x for x in poly[1:]]]+eye(a)[:-1]
        m = eye(a)
        for k in range(1,a+2):
            m = mm(m,mat)
            check((trace(m) == -a) == (k <= a))
            n += 1
    # A noncommuting oriented input. X,Y have matched word traces up to
    # degree two, and opposite traces of the 3-cycle. Use a=2 copies.
    X = [[[0,1],[1,0]],[[1,0],[0,-1]],[[0,-1],[1,0]]]
    # The third marker is represented after removing its common factor i.
    Y = X[:2]+[scale(X[2],-1)]
    L = [[-2,-3],[1,0]]
    def block(A,B,C):
        return [r+[0]*8 for r in A]+[[0]*4+r+[0]*4 for r in B]+[[0]*8+r for r in C]
    left = [block(kron(eye(2),x),kron(eye(2),y),kron(L,x)) for x,y in zip(X,Y)]
    right = [block(kron(eye(2),y),kron(eye(2),x),kron(L,x)) for x,y in zip(X,Y)]
    swap = [4,5,6,7,0,1,2,3,8,9,10,11]
    triples = 0
    for j in range(1,5):
        for word in product(range(3),repeat=j):
            P,R,W = eye(2),eye(2),eye(2)
            for i in word:
                P, R, W = mm(P,X[i]),mm(R,Y[i]),mm(W,L)
            extra = trace(kron(W,P))
            a,b = 2*trace(P),2*trace(R)
            U,V = eye(12),eye(12)
            for i in word:
                U,V = mm(U,left[i]),mm(V,right[i])
            check([[U[i][j] for j in swap] for i in swap] == V)
            check(trace(U) == a+b+extra)
            if j < 3:
                check(a+extra == b+extra == 0)
            if j == 3 and a != b:
                triples += 1
    check(triples == 6)
    print(f"Auxiliary spectra: {n} integral trace controls and all {triples} oriented first differences.")


def cycle_count(p):
    seen = set()
    count = 0
    for i in range(len(p)):
        if i not in seen:
            count += 1
            j = i
            while j not in seen:
                seen.add(j)
                j = p[j]
    return count


def test_permutations():
    # Direct ranks of the slot Gram matrices, including j > d.
    p = 1009
    for d, j, expected in ((2,2,2),(2,3,5),(2,4,14),(2,5,42),
                           (3,3,6),(3,4,23),(3,5,103)):
        perms = list(permutations(range(j)))
        invs = [tuple(x.index(i) for i in range(j)) for x in perms]
        G = [[d**cycle_count([inv[i] for i in y]) for y in perms] for inv in invs]
        check(reduce_mod(G,p)[0] == expected)
    # Agreement of the generating series with direct weighted enumeration
    # of permutations after suppression of short cycles.
    trials = 0
    for d in (2,3,4):
        for r in (2,3,4):
            ways = [1]
            for j in range(1,8):
                # Decompose at the cycle of the first letter.
                ways.append(sum(comb(j-1,k-1)*factorial(k-1)*d*d*ways[j-k]
                                for k in range(r,j+1)))
                direct = 0
                for perm in permutations(range(j)):
                    seen = set()
                    weight = 1
                    for i in range(j):
                        if i in seen:
                            continue
                        x, k = i, 0
                        while x not in seen:
                            seen.add(x)
                            x, k = perm[x], k+1
                        weight *= d*d if k >= r else 0
                    direct += weight
                check(ways[j] == direct)
                trials += 1
    print(f"Permutation algebra: seven Gram ranks modulo 1009 and {trials} exact weighted enumerations.")


def test_weyl_game():
    # Real Pauli representatives suffice, since phases cancel.
    I = eye(2)
    X = [[0,1],[1,0]]
    Z = [[1,0],[0,-1]]
    ws = [I, X, Z, mm(X,Z)]
    sig = [lin(I,U,Q(1,2),Q(1,4)) for U in (X,Z)]
    effects = [lin(I,U,Q(1,2),Q(1,2)) for U in (X,Z)]
    points = 0
    for p in (Q(1,4),Q(1,2),Q(3,4)):
        weights = [p,1-p]
        for j,k in product(range(4),repeat=2):
            def channel(U):
                return lin(mm(mm(ws[j],U),trans(ws[j])),
                           mm(mm(ws[k],U),trans(ws[k])),Q(1,3),Q(2,3))
            seed = [[0]*4 for _ in range(4)]
            for a,b in product(range(2),repeat=2):
                U = [[int((a,b)==(r,t)) for t in range(2)] for r in range(2)]
                seed = lin(seed,kron(U,channel(U)),1,Q(1,2))
            seed = trans(seed)
            s = [[0]*4 for _ in range(4)]
            score = 0
            t = sum(w*trace(E) for w,E in zip(weights,effects))
            for W in ws:
                K = kron(I,W)
                M = mm(mm(K,seed),trans(K))
                s = lin(s,M)
                for w,state,E in zip(weights,sig,effects):
                    side = scale(mm(mm(W,trans(E)),trans(W)),w/(4*t))
                    score += trace(mm(M,kron(state,side)))
            check(s == eye(4))
            bare = sum(w*trace(mm(E,channel(state)))
                       for w,E,state in zip(weights,effects,sig))
            check(score == bare/(2*t))
            points += 1
    print(f"Weyl conversion: {points} exact seed normalizations and score comparisons.")


if __name__ == "__main__":
    test_matrix_size()
    test_symbolic_square()
    test_exterior()
    test_generation()
    test_finite_groups()
    test_complex_comparison()
    test_permutations()
    test_weyl_game()
