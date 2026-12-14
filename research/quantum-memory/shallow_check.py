"""Exact finite controls for Hidden phases in shallow quantum circuits.

Only the Python standard library is needed. The numerical size and
reliability theorems use independent all-size arguments in shallow.tex.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import comb, prod, isqrt


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def bits(x,n):
    return tuple((x>>i)&1 for i in range(n))


def packet(j,b):
    # Bits 0..8 are the three by three record.
    return sum(1<<(3*i+j if b else 3*j+i) for i in range(3))


@lru_cache(None)
def triple(w):
    return tuple(x for x in range(8) if x.bit_count()==w)


def sparse_chain(m):
    # A configuration stores its latent word and the exact squared
    # amplitude. The sign phase is then known without choosing a root.
    support = {}
    for x in product(range(2),repeat=m):
        W = [1+2*a-b for a,b in zip(x,x[1:])]
        P = Q(1,2)*prod(Q(1 if a else 3,4) for a in x[1:])
        triples = [triple(w) for w in W for _ in range(2)]
        amp2 = P/(3*prod(map(len,triples)))
        for j in range(3):
            for y in product(*triples):
                word = packet(j,x[0])+sum(t<<(9+3*i) for i,t in enumerate(y))
                check(word not in support)
                support[word] = (x,amp2)
    return support


def test_chain():
    transitions = words = 0
    for m in range(2,6):
        S = sparse_chain(m)
        words += len(S)
        N = 6*m+3
        check(sum(p for x,p in S.values())==1)
        check(sum((-1)**x[0]*p for x,p in S.values())==0)
        check(all(y.bit_count()%2==1 for y in S))
        for i in range(N):
            coeff = sum((-1 if y>>i&1 else 1)*p for y,(x,p) in S.items())
            check(coeff==(Q(1,3) if i<9 else (-Q(1,6) if i<15 else Q(1,6))))
        for j in range(m):
            for r in range(3 if j==0 else 2):
                down = up = 0
                if j==0:
                    row,col = packet(r,0),packet(r,1)
                    down,up = row&~col,col&~row
                else:
                    down |= (1+8)<<(9+6*(j-1)+r)
                if j<m-1:
                    up |= (3+24)<<(9+6*j)
                check((down|up).bit_count()==(8 if j==0 else 2 if j==m-1 else 6))
                # Divide every contributing term by sqrt(p_j*(1-p_j)).
                # The remaining square roots are rational in these transitions.
                q = Q(1,4) if j==0 else Q(3,16)
                amplitude = Q(0)
                for y,(x,p) in S.items():
                    if y&down!=down or y&up:
                        continue
                    z = y^down^up
                    if z not in S:
                        continue
                    v,b = S[z]
                    check(v==x[:j]+(1,)+x[j+1:] and not x[j])
                    t = p*b/q
                    c = Q(isqrt(t.numerator),isqrt(t.denominator))
                    check(c*c==t)
                    amplitude += c
                check(amplitude==Q(1,3 if j==m-1 else 9),m,j,r,amplitude)
                transitions += 1
        if m==2:
            # One representative per unordered cut, site zero fixed.
            # Whichever side separates rows from columns can supply
            # the entire phase by a diagonal operation.
            full = (1<<N)-1
            cases = 0
            witness = [packet(i,0)^packet(j,1) for i,j in product(range(3),repeat=2)]
            for left in range(1,full,2):
                check(all(x&left for x in witness) or all(x&(full^left) for x in witness))
                cases += 1
            check(cases==16383)
    print(f"Chain: {words} sparse words, polarizations and {transitions} exact ladder coefficients at m=2..5. Row/column phase test on {cases} cuts.")


@lru_cache(None)
def noisy_permutation(pi,lam):
    # Direct action of the adjoint depolarizing map on a permutation,
    # one slot at a time. No Pauli decomposition or sign formula is used.
    n = 1<<len(pi)
    a = [[Q(0)]*n for _ in range(n)]
    for x in range(n):
        y = sum(((x>>i)&1)<<j for i,j in enumerate(pi))
        a[y][x] = Q(1)
    for j in range(len(pi)):
        b = 1<<j
        def term(x,y):
            keep = lam*a[x][y]
            if (x^y)&b:
                return keep
            return keep+(1-lam)*(a[x&~b][y&~b]+a[x|b][y|b])/2
        a = [[term(x,y) for y in range(n)] for x in range(n)]
    return a


def record_orientation(lam):
    # Enumerate even nonpermutations of the row and column assignments.
    ops = []
    for i,j in product(range(3),repeat=2):
        pi = tuple(j if z==i else i if z==j else z for z in range(3))
        ops.append(noisy_permutation((1,2,0) if (i,j)==(0,1) else pi,lam))
    def positions(kind):
        for js in product(range(3),repeat=3):
            yield [sum(int(bool(packet(j,kind)>>i&1))<<slot
                       for slot,j in enumerate(js)) for i in range(9)]
    fwd = rev = Q(0)
    for x,y in product(positions(0),positions(1)):
        fwd += prod(a[v][u] for a,u,v in zip(ops,x,y))
        rev += prod(a[u][v] for a,u,v in zip(ops,x,y))
    check(fwd-rev==lam**13)
    return (fwd-rev)/27


@lru_cache(None)
def check_overlap(a,b,c,d,lam):
    # Sum matrix elements between weight words for one swapped pair of
    # slots. Squaring includes both equal triples and removes radicals.
    if a+b!=c+d:
        return Q(0)
    op = noisy_permutation((1,0),lam)
    count = Q(0)
    for x,y in product(triple(a),triple(b)):
        initial = ((x>>1)&1)+2*((y>>1)&1)
        for out in range(4):
            u,v = (x&5)+2*(out&1),(y&5)+(out&2)
            if u.bit_count()==c and v.bit_count()==d:
                count += op[out][initial]
    return count*count/prod(comb(3,w) for w in (a,b,c,d))


def one_list(m,lam):
    k = 1<<(m-1)
    # First bit changes on slot zero only. The record is already
    # contracted. All other control assignments are summed exactly.
    last = {(x,x+1):Q(1) for x in range(0,1<<k,2)}
    for j in range(m-1):
        next_level = defaultdict(Q)
        size = 1<<j
        for (x,y),value in last.items():
            check((x^y)>>(2*size)==0)
            for u in range(1<<k):
                # Conservation of the total weight on every pair
                # limits allowed output bit patterns independently.
                options = []
                for i in range(size):
                    pair = (1<<i)|(1<<(i+size))
                    change = 2*((y&pair).bit_count()-(x&pair).bit_count())
                    new = (u&pair).bit_count()+change
                    options.append([b for b in (0,1<<i,1<<(i+size),pair) if b.bit_count()==new])
                tail = u&~((1<<(2*size))-1)
                for vals in product(*options):
                    v = tail+sum(vals)
                    def weight(t,z,r):
                        return 1+2*((t>>r)&1)-((z>>r)&1)
                    inc = value
                    for i in range(size):
                        inc *= check_overlap(weight(x,u,i),weight(x,u,i+size),
                                             weight(y,v,i),weight(y,v,i+size),lam)
                    if inc:
                        check(v.bit_count()-u.bit_count()==2*size)
                        next_level[u,v] += inc*Q(1,4)**u.bit_count()*Q(3,4)**(k-v.bit_count())
        last = next_level
    # The unpaired tail above has equal first-register bits. The
    # transfer has no term on it unless the next bits also agree.
    check(list(last)==[(0,(1<<k)-1)])
    return sum(last.values())*Q(1,2)**k*Q(3,16)**(k-1)


def test_witness():
    n = 0
    for lam in (Q(1),Q(1,2),Q(2,3),Q(4,5)):
        r = record_orientation(lam)
        for m in range(2,5):
            k = 3<<(m-1)
            value = r*one_list(m,lam)**3
            check(value==lam**(4*k+1)*Q(1,6)**(2*k-3),m,lam,value)
            n += 1
    print(f"Oriented witness: {n} direct permutation contractions including depolarization. Magnitude at K=6, retention one is 1/10077696.")


def test_weighted_code():
    """Small exhaustive systems with the same two kinds of parity row.

    These are examples of the reduction, not instances of the asymptotic
    random code proof. Each four-bit group is even; its first three bits
    determine the corresponding root. The roots have even parity too.
    """
    words = duals = lifts = 0
    n = 4
    l = 4*n
    blocks = [15<<(4*i) for i in range(n)]
    P = [7<<(4*i) for i in range(n)]
    h = 3
    minimum = l
    controls = []
    for r in range(1<<l):
        if any((r&b).bit_count()%2 for b in blocks):
            continue
        u = sum((((r&b).bit_count()%2)<<j) for j,b in enumerate(P))
        if u.bit_count()%2:
            continue
        words += 1
        if (u&h).bit_count()%2:
            minimum = min(minimum,r.bit_count())
            controls.append((u,r))
    check(minimum==4)
    for yr in range(1<<n):
        y = sum(P[i] for i in range(n) if (yr>>i)&1)
        for v in range(1<<n):
            w = sum(blocks[i] for i in range(n) if (v>>i)&1)
            for x in (0,15):
                cost = Q((h^yr^x).bit_count(),n)+Q((w^y).bit_count(),l)
                check((w^y).bit_count()>=yr.bit_count() and cost>=Q(1,8))
                duals += 1
    # Implement each four-term equation by two triples with a new bit.
    rows = [list(range(n))]
    rows += [list(range(n+4*i,n+4*i+4)) for i in range(n)]
    rows += [[i]+list(range(n+4*i,n+4*i+3)) for i in range(n)]
    triples = []
    for i,(a,b,c,d) in enumerate(rows):
        extra = n+l+i
        triples += [(a,b,extra),(extra,c,d)]
    for u,r in controls:
        w = list(bits(u,n)+bits(r,l))
        for a,b,c,d in rows:
            w.append(w[a]^w[b])
        checked_rows = []
        for a,b,c in triples:
            count = w[a]+w[b]+w[c]
            check(count%2==0)
            z = len(w)
            w.append(count//2)
            checked_rows.append({a:1,b:1,c:1,z:-2})
        for i in range(n):
            checked_rows.append({i:2,len(w):-1})
            w.append(2*w[i])
        check(max(w)==2 and sum(w[:2])%2==1)
        check(all(sum(w[j]*a for j,a in row.items())==0 for row in checked_rows))
        # Verify integer phase cancellation site by site on the two
        # active positions of each check after adding exchange factors.
        for row in checked_rows:
            phase = [0,0]
            for j,a in row.items():
                power = w[j]*3
                for t in range(abs(a)):
                    phase[t] += (1 if a>0 else -1)*power
                if abs(a)==2:
                    sign = (1 if a>0 else -1)*power
                    phase[0] += sign
                    phase[1] -= sign
            check(phase==[0,0])
        lifts += 1
    print(f"Two-code reduction: {words} admissible words, {duals} weighted cosets and {lifts} detecting integer lifts including transverse phase cancellation.")


def test_dicke():
    # Directly enumerate the allowed raising transitions. Every weight
    # appearing in a local check is at most six.
    from itertools import combinations
    cases = 0
    for u in range(1,7):
        words = [sum(1<<i for i in occ) for occ in combinations(range(18),u)]
        count = sum(x&3==1 for x in words)
        check(Q(count,len(words))==Q(u*(18-u),18*17))
        for r in (1,2):
            if u+r>6:
                continue
            mask = (1<<r)-1
            targets = [x|mask for x in words if x&mask==0]
            check(len(targets)==comb(18-r,u) and len(targets)==len(set(targets)))
            check(all(x.bit_count()==u+r for x in targets))
            cases += 1
    check(Q(1,3)*4*Q(1,8)**2*Q(7,8)**2==Q(49,3072)>Q(1,64))
    check(Q(2,3)**2*Q(1,8)*Q(7,8)==Q(7,144)>Q(1,64))
    check(17*4<9*9)  # (9-sqrt(17))/72 > 1/16
    print(f"Local checks: {cases} Dicke raises, six exchange means, pair-cut and path-cut bounds.")


def test_light_cones():
    """Exact pure-state reductions from integer brickwork examples.

    For vectors v0,v1 in the two conditional sectors of the output
    qubit, A,B are their coefficient matrices (close sites by distant
    sites). The test checks proportional distant marginals A^T A and
    B^T B and the exact off-diagonal trace norm identity via squaring.
    """
    from random import Random
    rand = Random(865)
    def transpose(a):
        return list(zip(*a))
    def mul(a,b):
        return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
    def scale(a,r):
        return [[r*x for x in row] for row in a]
    def trace(a):
        return sum(row[j] for j,row in enumerate(a))
    def cone(indices,layers):
        indices = set(indices)
        for layer in layers:
            for a,b in layer:
                if a in indices or b in indices:
                    indices.update((a,b))
        return indices
    cases = 0
    for n in range(5,9):
        for trial in range(6):
            # Real rotations (a,b)/sqrt(a^2+b^2), followed by
            # controlled bit flips and controlled signs.
            sites = [(rand.randint(1,4),rand.randint(1,4)) for i in range(n)]
            data = [prod(sites[i][x>>i&1] for i in range(n)) for x in range(1<<n)]
            depth = 1+trial%2
            layers = []
            for t in range(depth):
                layer = [(i,i+1) for i in range(t%2,n-1,2)]
                layers.append(layer)
                for i,j in layer:
                    if rand.randrange(2):
                        data = [data[x^(((x>>i)&1)<<j)] for x in range(1<<n)]
                    else:
                        data = [v*(-1)**((x>>i&1)*(x>>j&1)) for x,v in enumerate(data)]
            norm = sum(v*v for v in data)
            for i in range(n):
                past = cone([i],reversed(layers))
                near = cone(past,layers)
                far = set(range(n))-near
                check(not past.intersection(cone(far,reversed(layers))))
                def project(x,S):
                    return sum(((x>>s)&1)<<r for r,s in enumerate(sorted(S)))
                A,B = [[[0]*(1<<len(far)) for j in range(1<<(len(near)-1))] for _ in range(2)]
                for x,v in enumerate(data):
                    (A,B)[x>>i&1][project(x,near-{i})][project(x,far)] = v
                a,b = mul(transpose(A),A),mul(transpose(B),B)
                p,q = trace(a),trace(b)
                check(p+q==norm and min(p,q)>0 and scale(a,q)==scale(b,p))
                T = mul(A,transpose(B))
                G = mul(A,transpose(A))
                check(scale(mul(T,transpose(T)),p)==scale(mul(G,G),q))
                check(max(q*q,p*q)*2>=norm*q)
                cases += 1
    print(f"Light cones: {cases} nontrivial conditional reductions and exact off-diagonal identities.")


def test_matching():
    # Compute the relative entropy upper control from the four-dimensional
    # depolarized pair via its diagonal and the squared coherence.
    count = 0
    for lam,t in product((Q(1,4),Q(1,2),Q(9,10)),(Q(1,10),Q(1,100),Q(1,10**5))):
        x,y = (1+lam)/2,(1-lam)/2
        base = [x*x,x*y,x*y,y*y]
        actual = [(1-t)*a+t*b for a,b in zip(base,base[::-1])]
        coherence2 = lam**4*t*(1-t)
        direct = sum(p*p/q for p,q in zip(actual,base))
        direct += coherence2*(1/base[0]+1/base[-1])
        check(direct-1==(t*t*lam**2+coherence2)*(1/base[0]+1/base[-1]))
        check(0<=direct-1<=4*t/min(base))
        count += 1
    print(f"Matching model: {count} exact pair divergence controls at nonzero noise.")


def test_smoothing():
    # Compute Fourier data by counting four independent indices. The
    # expected squared coordinate error is bounded using the circle chord.
    n = 0
    for r in range(2,23):
        four = Counter(i-j+h-l for i,j,h,l in product(range(r),repeat=4))
        Z = four[0]
        check(Z*3==r*(2*r*r+1) and Z-four[1]==r)
        check(Q(2*r,Z)<=Q(3,r*r) and max(four)==2*r-2)
        for x in (Q(0),Q(1,3),Q(-4,5),Q(1)):
            # Use two exact cosine moments of the smoothed coordinate.
            a = x*four[1]/Z
            b = (1+(2*x*x-1)*four[2]/Z)/2
            check(0<=b-2*x*a+x*x<=Q(2*r,Z))
            n += 1
    print(f"Smoothing: {n} exact scalar moment bounds from direct Fourier counts at 21 degrees.")


if __name__ == "__main__":
    test_chain()
    test_witness()
    test_weighted_code()
    test_dicke()
    test_light_cones()
    test_matching()
    test_smoothing()
