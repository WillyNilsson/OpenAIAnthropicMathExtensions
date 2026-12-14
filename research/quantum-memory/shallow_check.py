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
    """Small exhaustive systems testing the projected binary formula.

    These are examples of the reduction, not instances of the asymptotic
    random code proof. Each four-bit group is even; its first three bits
    determine the corresponding root. Run with and without a separate root constraint.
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
    print(f"Parity system with root constraint: {words} admissible words, {duals} weighted cosets and {lifts} detecting integer lifts including transverse phase cancellation.")



def test_single_code():
    # No parity constraint on the roots. Each group has even parity
    # and its first three entries sum to the corresponding root bit.
    block = [15<<(4*i) for i in range(4)]
    P = [7<<(4*i) for i in range(4)]
    words = lifts = duals = 0
    det = set()
    for r in range(1<<16):
        if any((r&b).bit_count()%2 for b in block):
            continue
        u = sum((((r&b).bit_count()%2)<<j) for j,b in enumerate(P))
        words += 1
        if u.bit_count()%2:
            det.add(r.bit_count())
            # Directly add each parity by two intermediate triples.
            x = list(bits(u,4)+bits(r,16))
            rows = [list(range(4+4*i,8+4*i)) for i in range(4)]
            rows += [[i]+list(range(4+4*i,7+4*i)) for i in range(4)]
            for a,b,c,d in rows:
                t = x[a]^x[b]
                for left,right in ((x[a],x[b]),(x[c],x[d])):
                    check(left+right+t==2*((left+right+t)//2))
            lifts += 1
    check(min(det)==2 and words==4096 and lifts==2048)
    cost = Q(1)
    for y,v in product(range(16),repeat=2):
        a = sum(P[i] for i in range(4) if y>>i&1)
        b = sum(block[i] for i in range(4) if v>>i&1)
        cost = min(cost,Q((y^15).bit_count(),4)+Q((a^b).bit_count(),16))
        duals += 1
    check(cost==Q(1,4))
    print(f"Single code: {words} words, {lifts} odd-root lifts and {duals} weighted dual combinations.")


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


def test_packing():
    # Binary data obtained by one optimal local test per disjoint
    # patch. Sum the product TV exactly and test the clipped witness.
    from random import Random
    rand = Random(62114)
    cases = 0
    for n in range(1,9):
        for trial in range(7):
            a = [Q(rand.randrange(32,65),96) for _ in range(n)]
            b = [v+Q(rand.randrange(1,19),96) for v in a]
            gap = [v-u for u,v in zip(a,b)]
            r2 = sum(v*v for v in gap)
            check(0<r2<1)
            tv = Q(0)
            for x in product((0,1),repeat=n):
                def prob(seq):
                    return prod(v if bit else 1-v for v,bit in zip(seq,x))
                tv += abs(prob(a)-prob(b))/2
            check(256*tv*tv>=r2)
            # Directly check the sufficient unclipped increment events.
            for t in (Q(0),Q(1,2),Q(1)):
                for i in range(n):
                    seq = [v+t*r for v,r in zip(a,gap)]
                    indices = [j for j in range(n) if i!=j]
                    near = Q(0)
                    for x in product((0,1),repeat=n-1):
                        val = sum(gap[j]*(bit-(a[j]+b[j])/2) for bit,j in zip(x,indices))
                        if val*val<=4*r2:
                            near += prod(seq[j] if bit else 1-seq[j] for bit,j in zip(x,indices))
                    check(near>=Q(1,2))
            cases += 1
    print(f"Separation: {cases} exact Bernoulli product distances and sufficient derivative events.")


def det_bareiss(a):
    rows = [list(r) for r in a]
    q,sign = 1,1
    for i in range(len(rows)-1):
        if not rows[i][i]:
            p = next((h for h in range(i+1,len(rows)) if rows[h][i]),None)
            if p is None:
                return 0
            sign *= -1
            rows[i],rows[p] = rows[p],rows[i]
        for j in range(i+1,len(rows)):
            for h in range(i+1,len(rows)):
                t = rows[i][i]*rows[j][h]-rows[j][i]*rows[i][h]
                check(t%q==0)
                rows[j][h] = t//q
        q = rows[i][i]
    return sign*rows[-1][-1]


def test_volume():
    cases = 0
    for m in range(2,27):
        A = [[2*int(i==j)-int(i+1==j) for j in range(m)] for i in range(m-1)]
        g = [[sum(x*y for x,y in zip(u,v)) for u in A] for v in A]
        minors = [(-1)**j*det_bareiss([r[:j]+r[j+1:] for r in A]) for j in range(m)]
        v = [x*minors[0] for x in minors]
        check(v==[1<<j for j in range(m)])
        check(all(sum(a*x for a,x in zip(u,v))==0 for u in A))
        check(det_bareiss(g)==sum(x*x for x in v)==(4**m-1)//3)
        # Exact projection of beta=(1/2,0,...,0) on the real kernel.
        # The first kernel coordinate is 1, so integer shifts cannot
        # put the half-odd dot product any closer to zero.
        projected = [Q(x,2*sum(u*u for u in v)) for x in v]
        check(4*sum(x*x for x in projected)*det_bareiss(g)==1)
        cases += len(minors)
    # The volume bound is also tested away
    # from the doubling chain on arbitrary real projections given
    # by rational sparse matrices.
    from random import Random
    rand = Random(7741)
    pairs = 0
    for n in range(3,10):
        for d in range(1,n):
            A = [[int(i==j) if j<d else rand.randrange(-2,3) for j in range(n)]
                 for i in range(d)]
            def gram(X):
                return [[sum(a*b for a,b in zip(u,v)) for v in X] for u in X]
            b2 = det_bareiss(gram(A))
            for j in range(d,n):
                z = [int(i==j) for i in range(n)]
                w = det_bareiss(gram(A+[z]))
                check(1<=w<=b2)
                pairs += 1
    print(f"Integer alignment: {cases} maximal minors, 25 primitive projections and {pairs} independent-lift volume comparisons.")


def test_class_characters():
    # Orbit size need not equal group size. The translations act on
    # packets, without requiring the permutation within a weight class
    # to be abelian.
    checked = projection = orientations = 0
    for p in (1,2,3,4):
        H = list(range(1<<p))
        for dim in range(1,p+1):
            b = 1<<dim
            cols = list(range(b))
            projectors = []
            for chi in H:
                P = [[sum((-1)**((g&chi).bit_count()) for g in H
                          if ((i^g)&(b-1))==j) for j in cols] for i in cols]
                check(all(sum(map(abs,row)) in (0,len(H)) for row in P))
                if not any(map(any,P)):
                    continue
                projectors.append((chi,P))
                for i,j in product(cols,repeat=2):
                    check(sum(P[i][t]*P[t][j] for t in cols)==len(H)*P[i][j])
                    check((P[i][j]*b)%len(H)==0)
                for g in H:
                    check(all(P[i][(j^g)&(b-1)]==(-1)**((g&chi).bit_count())*P[i][j]
                              for i,j in product(cols,repeat=2)))
                projection += 1
            check(len(projectors)==b)
            for i,j in product(cols,repeat=2):
                check(sum(P[i][j] for chi,P in projectors)==len(H)*int(i==j))
            # Three redundant finite frames per weight, permuted by S3.
            # Relative values are fixed by a modular selector. The class
            # sum clears every remaining orientation-dependent phase.
            mod = 60
            for perm in permutations(range(3)):
                for delta in (0,1,7,23):
                    a = [0,20,40]
                    v = [(a[t]+delta)%mod for t in perm]
                    rel = all((a[i]-a[j]-v[i]+v[j])%mod==0 for i,j in product(range(3),repeat=2))
                    if rel:
                        check(all((sum(v)-sum(a)-3*(v[i]-a[i]))%mod==0 for i in range(3)))
                        orientations += 1
                    checked += 1
    print(f"Finite orientation choices: {projection} nonzero sign projections, {checked} frame permutations and {orientations} compatible class sums.")


def test_transport():
    # An O(2) matrix embedded as a proper 3D rotation. Third-axis sign
    # is the determinant of the planar block. Compare matrix products
    # to the scalar picked up by w_+ or w_- on each directed walk.
    def mat(a,b,s):
        return ((a,-s*b,0),(b,s*a,0),(0,0,s))
    def compose(A,B):
        return tuple(tuple(sum(u*v for u,v in zip(row,col)) for col in zip(*B)) for row in A)
    def inverse(A):
        return tuple(zip(*A))
    def cmul(x,y):
        return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
    def scalar(A,hel):
        # w_hel=(e_x+i hel e_y)/sqrt(2)
        return A[0][0],hel*A[0][1]
    def trace_walk(path,hel):
        value = (1,0)
        rot = mat(1,0,1)
        for A in path:
            value = cmul(value,scalar(A,hel))
            hel *= A[2][2]
            rot = compose(A,rot)
        return value,hel,rot
    examples = [mat(a,b,s) for a,b in ((1,0),(Q(3,5),Q(4,5)),(Q(5,13),-Q(12,13)))
                for s in (1,-1)]
    paths = cycles = 0
    I = mat(1,0,1)
    for length in range(1,5):
        for P in product(examples,repeat=length):
            x,h,A = trace_walk(P,1)
            y,g,U = trace_walk([inverse(t) for t in P[::-1]],-h)
            check(x==scalar(A,1)==y and g==-1 and compose(A,U)==I)
            paths += 1
            if h==1:
                # Carry a closed walk to a root and combine it with
                # another one; the tree transport cancels on the return.
                T = examples[2]
                z = examples[4]
                total = compose(inverse(T),compose(A,compose(T,z)))
                check(scalar(total,1)==cmul(x,scalar(z,1)))
                cycles += 1
    print(f"Rotation transport: {paths} oriented walks and reversals, {cycles} closed-walk combinations.")


def test_conflicting_walks():
    # A single marked vertex with a cycle transporting its line into a
    # different line needs two appearances, both counted by the cover.
    # A second family places a conflicting cut at both ends of a path.
    cases = 0
    for n in range(3,11):
        for cycle in (False,True):
            for flipped in range(n if cycle else n-1):
                terminals = {0} if cycle else {0,n-1}
                weights = [Q(1,2) if i in terminals else Q(0) for i in range(n)]
                route = list(range(n))+([0] if cycle else [])
                load = Q(1,2) if cycle else Q(1)
                # Parallel transport is the identity except for one
                # exchange of two axes. Any interior-terminal-free
                # conflicting walk pays 1/2 for each of its ends.
                parity = 0
                for a,b in zip(route,route[1:]):
                    parity ^= int(a==flipped)
                check(parity==1 and sum(weights[i] for i in route)==1)
                check(sum(weights)==load)
                check(all(route.count(i)*load<=1 for i in range(n)))
                check(all(not w or route.count(i)*load==1 for i,w in enumerate(weights)))
                check(sum(weights[i]>0 for i in route)==2)
                for position in (0,len(route)-1):
                    left = sum(a==flipped for a in route[:position])%2
                    right = sum(a==flipped for a in route[position:-1])%2
                    check(left!=right)
                cases += 1
    print(f"Conflicting walks: {cases} integral paths or half-weight cycles, including repeated terminal visits.")


def test_small_graphs():
    # Exhaust every signed simple graph on four sites and every
    # nonempty terminal set. Signs transport two possible lines.
    # A shortest witness under nonnegative vertex lengths never needs
    # to revisit a (vertex,line) state: delete such a closed subwalk.
    n = 4
    edges = [(i,j) for i in range(n) for j in range(i)]
    vertices = tuple(range(n))
    choices = sorted(product(range(3),repeat=n),key=sum)
    def dot(u,v):
        return sum(a*b for a,b in zip(u,v))

    @lru_cache(None)
    def optimize(patterns):
        cover = next(w for w in choices if all(dot(w,p)>=2 for p in patterns))
        @lru_cache(None)
        def pack(caps):
            best = ()
            for j,p in enumerate(patterns):
                left = tuple(x-y for x,y in zip(caps,p))
                if min(left)>=0:
                    t = (j,)+pack(left)
                    if len(t)>len(best):
                        best = t
            return best
        solution = pack((2,)*n)
        check(len(solution)==sum(cover))
        return cover,solution

    checked = multiple = promoted = 0
    for data in product((-1,0,1),repeat=len(edges)):
        graph = defaultdict(list)
        for (i,j),a in zip(edges,data):
            if a:
                graph[i].append((j,int(a<0)))
                graph[j].append((i,int(a<0)))
        for term in range(1,1<<n):
            walks = {}
            def visit(path,x,seen):
                for v,flip in graph[path[-1]]:
                    z = x^flip
                    if term>>v&1:
                        if z:
                            seq = path+(v,)
                            pattern = tuple(seq.count(i) for i in vertices)
                            walks[pattern] = seq
                    elif (v,z) not in seen:
                        visit(path+(v,),z,seen|{(v,z)})
            for r in vertices:
                if term>>r&1:
                    visit((r,),0,set())
            patterns = tuple(sorted(walks))
            cover,packed = optimize(patterns)
            marks = [i for i in vertices if cover[i]]
            for i in marks:
                check(sum(patterns[j][i] for j in packed)==2)
                promoted += 1
            if len(set(packed))>1:
                multiple += 1
            for j in packed:
                p = patterns[j]
                check(dot(cover,p)==2 and sum(p[i] for i in marks)<=2)
                seq = walks[p]
                labels = [0]
                for u,v in zip(seq,seq[1:]):
                    labels.append(labels[-1]^dict(graph[u])[v])
                check(labels[-1]==1)
                # The two assignments propagated to each visit disagree.
                reverse = [0]
                for u,v in zip(seq[::-1],seq[-2::-1]):
                    reverse.append(reverse[-1]^dict(graph[u])[v])
                check(all(x^y for x,y in zip(labels,reverse[::-1])))
            # Check all remaining line constraints by propagation.
            assign = {i:0 for i in vertices if term>>i&1 and not cover[i]}
            order = list(assign)
            for i in order:
                for v,flip in graph[i]:
                    if cover[v]:
                        continue
                    if v not in assign:
                        assign[v] = assign[i]^flip
                        order.append(v)
                    check(assign[v]==assign[i]^flip)
            checked += 1
    check(checked==10935 and multiple>0)
    print(f"Four-vertex audit: {checked} signed graph/terminal cases, {multiple} with multiple packed patterns and {promoted} promoted sites.")


def walsh_stack(v):
    row = list(v)
    n = len(row)
    result = [tuple(row)]
    t = 1
    while t<n:
        for i in range(n):
            if i&t:
                continue
            j = i+t
            row[i],row[j] = row[i]+row[j],row[i]-row[j]
        result.append(tuple(row))
        t *= 2
    return tuple(result)


def test_parity_lattice():
    # A Walsh butterfly has sup-norm-one generators, yet prescribing
    # every root parity to be odd can force a much larger final entry.
    cases = 0
    for m in (2,4,8,16,32):
        cols = [walsh_stack([int(j==i) for j in range(m)]) for i in range(m)]
        for i,j in product(range(m),repeat=2):
            c = sum(x*y for a,b in zip(cols[i],cols[j]) for x,y in zip(a,b))
            check(c==(2*m-1)*int(i==j))
            check(all(abs(x)<=1 for row in cols[i] for x in row))
            cases += 1
    # Verify an attained parity lift and the matching lower bound from
    # energy on the final layer. For 4^r use the quadratic bent signs.
    attained = []
    for r in range(1,5):
        m = 4**r
        v = [(-1)**sum((i>>j&3)==3 for j in range(0,2*r,2)) for i in range(m)]
        T = walsh_stack(v)
        check(all(abs(x)==2**r for x in T[-1]))
        check(max(abs(x) for row in T for x in row)==2**r)
        check(sum(x*x for x in T[-1])==m*m)
        attained.append((m,2**r))
    print(f"Walsh: {cases} transfer Gram entries and attained all-odd lift radii {attained}.")


def test_binary_lifts():
    # All parity costs on two and four roots, computed independently
    # with a finite box proved sufficient by an explicit sign lift.
    degree = 0
    for n in (2,4):
        for parity in product(range(2),repeat=n):
            def height(v):
                return max(abs(q) for row in walsh_stack(v) for q in row)
            upper = min(height([x*s for x,s in zip(parity,sig)])
                        for sig in product((-1,1),repeat=n))
            # The root layer belongs to the stack. No vector escaping
            # this box can give an improvement.
            R = min(height(u) for u in product(*[
                [v for v in range(-upper,upper+1) if v%2==x] for x in parity]))
            check(R*R>=sum(parity))
            # Compare the sign average for every root parity to the
            # orthogonal-complement criterion, including the zero class.
            group = [c for c in product(range(2),repeat=n)
                     if sum(x*y for x,y in zip(parity,c))%2==0]
            for z in product(range(2),repeat=n):
                moment = sum((-1)**sum(x*y for x,y in zip(z,c)) for c in group)
                check(moment==len(group)*int(not any(z) or z==parity))
                degree += 1
    print(f"Parity lifts: {degree} finite-group averages and all lift costs through four roots.")


def test_binary_formula():
    # One row summing three original bits against twice an ancillary
    # one. Use angle units pi. Minimize over the continuous doubling
    # chain analytically, and test the remaining parity angle by
    # enumerating every affine piece of the squared circular loss.
    checked = 0
    def mod(x):
        return (x+1)%2-1
    for m,n,p in product((0,1,2,3),(0,1,2),(Q(1,2),Q(1,4),Q(1,25))):
        w = [Q(1,2*sum(4**j for j in range(a+1))) for a in (m,n)]+[p]
        for h in product(range(2),repeat=2):
            signs = h+(0,)
            B = min(sum(y*((z+v)%2) for y,z in zip(w,signs)) for v in (0,1))
            candidates = [Q(j,2) for j in range(-2,3)]
            def f(x):
                return sum(y*mod(z+x)**2 for y,z in zip(w,signs))+mod(2*x)**2/2
            for a,b in zip(candidates[:4],candidates[1:5]):
                mid = (a+b)/2
                derivative = sum(2*y*mod(z+mid) for y,z in zip(w,signs))+2*mod(2*mid)
                u = mid-derivative/(2*sum(w)+4)
                if a<u<b:
                    candidates.append(u)
            E = min(f(u) for u in candidates)
            check(B/(1+Q(3,4))<=E<=B,m,n,p,h,B,E)
            checked += 1
    print(f"Angular rounding: {checked} exactly optimized continuous costs against both binary bounds.")


def test_schur_pair():
    # Compare the spin-block chi-square with the independent
    # scalar integral on the Bloch sphere. No floating integration.
    ncases = 0
    for k in range(1,21):
        for r in (Q(0),Q(1,13),Q(1,2),Q(3,4),Q(1)):
            a,b = (1+r)/2,(1-r)/2
            chi = mass = 0
            for i in range(k//2+1):
                m = comb(k,i)-(comb(k,i-1) if i else 0)
                val = m*sum(a**w*b**(k-w) for w in range(i,k-i+1))
                base = Q(m*(k-2*i+1),2**k)
                chi += val*val/base
                mass += val
            s = sum(Q(comb(k,t),t+1)*r**(2*t) for t in range(0,k+1,2))
            check(chi==s and mass==1)
            ncases += 1
    print(f"One-layer pairs: {ncases} spin decompositions and exact second-moment integrals.")


def test_two_layer():
    # In the duplicated-record construction each transition changes
    # all incident copies. Endpoints of the three changes have equal
    # total occupations per site no matter how many repetitions.
    assignments = 0
    for reps in range(1,6):
        rows = [packet(i,0) for i in range(3)]
        cols = [packet(i,1) for i in range(3)]
        for choices in product(permutations(range(3)),repeat=reps):
            for j in range(reps):
                perm = choices[j]
                check(all((rows[i]^cols[perm[i]]).bit_count()==4 for i in range(3)))
                check(sum(cols[perm[i]] for i in range(3))==sum(rows)==511)
            assignments += 1
    # Conditional two-unit amplitude matrices with CZ phases.
    checks = 0
    for x,y in product((Q(1,8),Q(1,4)),repeat=2):
        gap = 4*x*(1-x)*y*(1-y)
        success = (Q(1,3) if x==y==Q(1,8) else
                   Q(2,3) if Q(1,8) in (x,y) else 1)
        check(gap*success>Q(1,64))
        checks += 1
    print(f"Two layers: {assignments} duplicated-record patterns and {checks} connector or rail gaps.")


def test_polynomial_pilot():
    # Single-site sphere. The centered quadratic |x|^2-R^2 belongs
    # to the subspace of test polynomials vanishing on orbit two.
    # Integrate the disjoint-mean estimator of its square over
    # binary outcomes measuring a known axis, for each pilot value.
    count = 0
    for k in (1,2,3):
        for a,b in product((Q(0),Q(1,3),Q(1,2),Q(1)),repeat=2):
            law = {Q(2*t-k,k):comb(k,t)*((1+a)/2)**t*((1-a)/2)**(k-t)
                   for t in range(k+1)}
            for center in law:
                e = Q(0)
                for x,y in product(law,repeat=2):
                    estimate = ((x-center)*(y-center)+
                                center*((x-center)+(y-center))+center**2-b**2)
                    e += law[x]*law[y]*estimate
                check(e*e==(a*a-b*b)**2)
                count += 1
    print(f"Polynomial selector: {count} centered estimates with independent batches.")


if __name__ == "__main__":
    test_chain()
    test_witness()
    test_weighted_code()
    test_single_code()
    test_dicke()
    test_light_cones()
    test_matching()
    test_smoothing()
    test_packing()
    test_volume()
    test_class_characters()
    test_transport()
    test_conflicting_walks()
    test_small_graphs()
    test_parity_lattice()
    test_binary_lifts()
    test_binary_formula()
    test_schur_pair()
    test_two_layer()
    test_polynomial_pilot()
