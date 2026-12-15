"""Exact finite controls for Copies, missing qubits and changing frames.

These tests do not certify the estimates for growing systems.
Use only the Python standard library. All scalar comparisons are exact.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def bits(x):
    return [i for i in range(x.bit_length()) if x>>i&1]


def edge(j,n):
    return 1<<(j%n) | 1<<((j+1)%n)


def mm(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]


def levi(x,y,z):
    return ((x-y)*(y-z)*(z-x))//2


@lru_cache(None)
def ring(n,sign,sites,axes):
    # <psi|P|psi> for an ordered Pauli word. Accumulate fourth roots
    # directly in the computational basis with 0=X, 1=Y, 2=Z.
    data = {edge(i,n):sign*(i%2) for i in range(n)}
    counts = [0]*4
    for word,phase in data.items():
        w = word
        for site,axis in zip(sites,axes):
            if axis in (1,2):
                phase += 2*((w>>site)&1)
            if axis==1:
                phase += 1
            if axis!=2:
                w ^= 1<<site
        if w in data:
            counts[(phase-data[w])%4] += 1
    check(counts[1]==counts[3])
    return Q(counts[0]-counts[2],n)


def test_ring():
    cases = local = 0
    xyz = range(3)
    for L,sign in product((5,7,9),(-1,1)):
        n = 2*L
        for a,b in combinations(range(n),2):
            # A local pi rotation reverses both transverse axes at a.
            for x,y in product(xyz,repeat=2):
                v = ring(n,sign,(a,b),(x,y))
                check(ring(n,-sign,(a,b),(x,y))==v*(-1 if x!=2 else 1))
                local += 1
        for lam in (Q(1),Q(1,2),Q(2,3)):
            two = three = Q(0)
            for k in xyz:
                P = [[int(i==j) for j in xyz] for i in xyz]
                R = P
                for a in range(L):
                    sites = (2*a,(2*a+2)%n)
                    U = [[lam**2*ring(n,sign,sites,(i,j)) for j in xyz] for i in xyz]
                    P = mm(P,U)
                    if a==2:
                        U = [[lam**3*ring(n,sign,sites+(0,),(i,j,k)) for j in xyz] for i in xyz]
                    R = mm(R,U)
                pole = lam*ring(n,sign,(0,),(k,))
                two += sum(levi(i,j,k)*P[i][j]*pole for i,j in product(xyz,repeat=2))
                three += sum(levi(i,j,k)*R[i][j] for i,j in product(xyz,repeat=2))
            expected = 2*lam*(2*lam**2/n)**L*sign*(-1)**(L//2)
            check(three==expected,two,three,L,sign)
            check(two==(1-Q(4,n))*expected)
            if n==10 and lam==1:
                check(abs(two)==Q(6,15625) and abs(three)==Q(2,3125))
            cases += 1
    print(f"Ring: {local} two-site Pauli comparisons, {cases} pairs of oriented contractions.")


def test_charge():
    # Exhaust all alternating histograms on a ten-site ring at and below
    # the first allowed length, then check every odd-even transition pairing.
    n,L = 10,5
    words = [edge(i,n) for i in range(n)]
    seen = defaultdict(list)
    for v in combinations_with_replacement(range(n),L):
        counts = tuple(sum((words[i]>>s)&1 for i in v) for s in range(n))
        seen[counts].append(v)
    ties = [group for group in seen.values() if len(group)>1]
    even,odd = tuple(range(0,n,2)),tuple(range(1,n,2))
    check(ties==[[even,odd]])
    allowed = 0
    for perm in permutations(odd):
        if any((words[i]^words[j]).bit_count()>2 for i,j in zip(even,perm)):
            continue
        signs = [[] for _ in range(n)]
        for i,j in zip(even,perm):
            for s in bits(words[i]^words[j]):
                signs[s].append(1 if words[i]>>s&1 else -1)
        check(all(sorted(x) in ([],[-1,1]) for x in signs))
        allowed += 1
    check(allowed==2)
    print(f"Histogram control: {len(seen)} sector totals at five copies, one tie and {allowed} pairings.")


def test_groups():
    groups = 0
    for n in range(10,203,4):
        L = n//2
        for h in range(4,n+1):
            bound = min(h//4,L//4)
            count = (L+bound-1)//bound
            covered = []
            for t in range(count):
                row = range(L*t//count,L*(t+1)//count)
                slots = [2*j+1 for j in row]+[2*((j+L//2)%L) for j in row]
                covered.extend(slots)
                vertices = {k for i in slots for k in (i,(i+1)%n)}
                check(len(vertices)==2*len(slots)<=h)
                groups += 1
            check(sorted(covered)==list(range(n)))
    print(f"Simultaneous measurements: {groups} disjoint-endpoint groups with complete edge coverage.")


def test_noise():
    """Exhaust support signatures on every region and verify reference
    norm factors by explicit sums over diagonal noise outputs."""
    n = 10
    words = [edge(i,n) for i in range(n)]
    seen = 0
    for S in range(1<<n):
        transitions = set()
        for x,y in permutations(words,2):
            D = x^y
            if (D&S)!=D:
                continue
            key = (x&D,y&D)
            check(key not in transitions)
            transitions.add(key)
            check(D.bit_count() in (2,4))
        h = S.bit_count()
        check(len(transitions)<=h*h+2*h)
        seen += len(transitions)
    checked = 0
    for n,lam in product((4,5,6),(Q(1,4),Q(1,2),Q(7,8))):
        a,b = (1+lam)/2,(1-lam)/2
        for word in range(1,1<<n):
            # First word 0, second arbitrary. Each nonzero transition
            # carries d off-diagonal factors. Sums over unaffected bits
            # are performed explicitly. The channel is bit-flip covariant.
            d = word.bit_count()
            total = Q(0)
            for x in range(1<<n):
                if x&word:
                    continue
                diag = a**(n-d-x.bit_count())*b**x.bit_count()
                v = lam**d*diag
                denom = a**(n-x.bit_count())*b**x.bit_count()
                total += v*v/denom
                check(v/denom==(lam/a)**d)
            check(total==(lam**2/a)**d)
            checked += 1
    print(f"Noise: {seen} distinct directed signatures across 1024 regions, {checked} weighted matrix identities.")


def test_likelihood():
    """Check all classes on a small grouped phase source and
    the exact weighted pair-deficit identity before the factor of two."""
    words = (0,7,25,30,42,45,51)
    mass = [Q(1,4)]+[Q(1,8)]*6
    # Three unit pairs with common real parts -3/5, -4/5, 2/5
    # would need a quadratic field. Use two -1s and two +/- i pairs
    # instead to exercise the exact class identity with zero total.
    z = ((1,0),(-1,0),(-1,0),(0,1),(0,-1),(0,1),(0,-1))
    check(sum(mass)==1)
    check(all(sum(p*v[a] for p,v in zip(mass,z))==0 for a in range(2)))
    count = 0
    for R in range(64):
        blocks = defaultdict(list)
        for i,x in enumerate(words):
            blocks[x&R].append(i)
        active = 0
        for B in blocks.values():
            q = sum(mass[i] for i in B)
            a2 = sum(sum(mass[i]*z[i][a] for i in B)**2 for a in range(2))
            right = sum(mass[i]*mass[j]*sum((z[i][a]-z[j][a])**2 for a in range(2))
                        for i,j in combinations(B,2))
            check(q*q-a2==right)
            active += sum(i>0 for i in B) if len(B)>1 else 0
            count += 1
        check(active<=2*(len(words)-len(blocks)))
    print(f"Classes: {count} weighted phase-loss identities on all 64 regions.")


def test_rare_masks():
    # Exhaust all assignments with the anchor fixed. Compare the marked
    # matching probability to its exact falling-factorial expression.
    cases = assignments = 0
    for m,M in ((4,4),(5,4),(5,8),(6,4)):
        marked = Counter()
        for y in product(range(M),repeat=m):
            assignments += 1
            if y[0]!=y[1] or 0 in y:
                continue
            positions = Counter(y)
            if max(positions.values())<=2:
                marked[m-len(positions)] += 1
        for t in range(1,m//2+1):
            matchings = factorial(m)//(factorial(m-2*t)*2**t*factorial(t))
            patterns = prod(range(M-(m-t),M))
            check(marked[t]*comb(m,2)==matchings*t*patterns)
            cases += 1
    print(f"Rare regions: {cases} marked-pair counts from {assignments} complete assignments.")


def rank_binary(cols):
    pivots = {}
    for c in cols:
        while c:
            i = c.bit_length()
            if i not in pivots:
                pivots[i] = c
                break
            c ^= pivots[i]
    return len(pivots)


def test_forests():
    cases = 0
    for n in range(2,7):
        edges = list(combinations(range(n),2))
        for size in range(1,n):
            for F in combinations(edges,size):
                inc = [((1<<i)|(1<<j))>>1 for i,j in F]
                if rank_binary(inc)!=size:
                    continue
                # Physical word zero is fixed; all other payload labels
                # in this row range over the binary cube.
                counts = Counter(tuple((x&u).bit_count()%2 for u in inc) for x in range(1<<(n-1)))
                check(len(counts)==1<<size and set(counts.values())=={1<<(n-1-size)})
                cases += 1
    print(f"Forests: {cases} nonempty forests with independent uniform binary differences.")


def adaptive_expansion(k,sign):
    """A two-dimensional quantum memory with region feedback.

    The physical words are |u,v,v>. Choose u or the duplicated v from
    the previous outcome. Use a normalized Hadamard on memory, apply X
    controlled by the kept logical bit, measure that bit in X and retain
    the outcome. The other bit is an inaccessible class label. The common
    squared amplitude denominator is 28 per step, including both Hadamards.
    """
    amps = [2,1,1,sign]
    states = {((),(),(0,0,0,0)):(1,0)}
    for _ in range(k):
        new = defaultdict(lambda:[0,0])
        for (history,lost,counts),(a,b) in states.items():
            keep = history[-1] if history else 0
            for j,w in enumerate(amps):
                x = (j>>keep)&1
                y = (j>>(1-keep))&1
                q = tuple(t+int(i==j) for i,t in enumerate(counts))
                for bit in (0,1):
                    v = new[history+(bit,),lost+(y,),q]
                    u = w*(-1)**(x*bit)
                    v[x] += u*(a+b)
                    v[1-x] += u*(a-b)
        states = new
    # Compare physical torus sectors to pathwise centered counts. For
    # one path the second index is shifted by a common rational vector.
    phys = defaultdict(lambda:[0,0])
    ctr = defaultdict(lambda:[0,0])
    mass = 0
    shifts = set()
    for (hist,lost,n),(a,b) in states.items():
        anchor = [Q(0)]*4
        for t,y in enumerate(lost):
            keep = hist[t-1] if t else 0
            group = [j for j in range(4) if j>>(1-keep)&1==y]
            denom = sum(amps[j]**2 for j in group)
            for j in group:
                anchor[j] += Q(amps[j]**2,denom)
        x,y = n[1]+n[3],n[2]+n[3]
        cx,cy = x-anchor[1]-anchor[3],y-anchor[2]-anchor[3]
        shifts.add(tuple(anchor))
        for v in (phys[hist,lost,x,y,y],ctr[hist,lost,cx,cy,cy]):
            v[0] += a
            v[1] += b
        mass += a*a+b*b
    # Independent-label Parseval as well as physical-sector Parseval.
    check(mass==28**k)
    def reduce(table):
        out = defaultdict(lambda:[0,0,0])
        for (path,*rest),(a,b) in table.items():
            v = out[path]
            v[0] += a*a
            v[1] += a*b
            v[2] += b*b
        check(sum(x+z for x,y,z in out.values())==28**k)
        return out
    check(reduce(phys)==reduce(ctr))
    return reduce(phys),len(phys),len(shifts)


def test_adaptation():
    totals = []
    for k in (1,2,3,4):
        plus,n,a = adaptive_expansion(k,1)
        minus,m,b = adaptive_expansion(k,-1)
        check((n,a)==(m,b) and (plus==minus)==(k==1))
        totals.append((n,a))
    print(f"Feedback: {sum(t[0] for t in totals)} physical sectors with path records and quantum memory, two phase choices.")


def test_tail():
    # An independent check of the conditional likelihood-ratio maximum
    # and the geometric upper estimate for the binomial tail.
    cases = 0
    for n in range(8,50):
        for h in range((n+3)//4,(n-1)//2+1):
            p = Q(h,n)
            F = Q(sum(comb(n,k) for k in range(h+1)),2**n)
            T = Q(comb(n,h),2**n)
            likelihood = [Q(1,2**n)/(p**k*(1-p)**(n-k)*F) for k in range(h+1)]
            check(max(likelihood)==likelihood[-1])
            check(T<=F<=T/(1-Q(h,n-h+1)))
            cases += 1
    print(f"Binomial controls: {cases} tilted likelihoods and lower-tail bounds.")


def test_quantiles():
    # Exact first budget with mean number of visible ordinary-word pairs
    # at least N, for m fixed to 12 N in these finite controls. This
    # checks the discrete quantile definition, not an asymptotic formula.
    rows = []
    for n in (64,128,256,512,1024,2048):
        m = 12*n
        A = comb(m,2)
        prev = term = 1
        h = 0
        while A*prev<n*(1<<n):
            term = term*(n-h)//(h+1)
            h += 1
            prev += term
        check(A*(prev-term)<n*(1<<n)<=A*prev)
        rows.append((n,h))
    print("Finite half-access quantiles for m=12N:",rows)


def test_lazy():
    # The lazy convolution in the inverse Littlewood-Offord step.
    def atoms(z,p):
        laws = {0:Q(1)}
        for w in z:
            q = defaultdict(Q)
            for x,a in laws.items():
                q[x] += (1-p)*a
                q[x+w] += a*p/2
                q[x-w] += a*p/2
            laws = q
        return laws
    count = 0
    for z in combinations_with_replacement(range(1,6),4):
        base = atoms(z,Q(1,4))
        for p in (Q(1,4),Q(1,3),Q(2,5),Q(1,2)):
            q = atoms(z,p)
            check(max(q.values())<=base[0] and sum(q.values())==1)
            count += 1
    print(f"Lazy signs: {count} exact maximum-atom comparisons.")


def test_weighted_centering():
    # The mass at the anchor is m/3 times the other word mass.
    # Check every local sign vector on classes with up to 7 companions.
    trials = 0
    for m in (12,48,192):
        p = Q(3,4*m)
        for t in range(1,8):
            w = [Q(1,4)]+[p]*t
            for s in product((-1,1),repeat=len(w)):
                mean = sum(a*b for a,b in zip(w,s))/sum(w)
                var = sum(a*(b-mean)**2 for a,b in zip(w,s))
                check(sum(a*(b-mean) for a,b in zip(w,s))==0)
                check(var<=4*p*t)
                trials += 1
    print(f"Centering: {trials} heavy-class sign assignments and variance bounds.")


def test_local_moments():
    # Integrate signs in random transverse measurements of the whole
    # ring at fixed X or Y settings. Check the change of law exactly.
    n = 10
    xyz = range(n)
    edges = [edge(i,n) for i in xyz]
    count = 0
    for Y in (0,1,7,45,341,682,1023):
        data = []
        for s in range(1<<n):
            counts = [0]*4
            for i,e in enumerate(edges):
                exponent = (i%2)-(Y&e).bit_count()+2*(s&e).bit_count()
                counts[exponent%4] += 1
            g = Q((counts[0]-counts[2])**2+(counts[1]-counts[3])**2,n)
            data.append(g)
            check(g>=0)
        check(sum(data)==1<<n and sum(x*x for x in data)<=4*(1<<n))
        count += len(data)
    print(f"Measurement law: {count} transverse outcome densities with exact normalization and second moments.")


def test_six_qubits():
    # Independent variation of the four-slot contraction in Crackpot Lab
    # 003 (ChatGPT and collaborating agents directed by Willy Nilsson).
    W = [(a,b,c,a^b,a^c,b^c) for a,b,c in product(range(2),repeat=3)]
    ix = {w:i for i,w in enumerate(W)}
    # Every two pairs have a simultaneous separating bit.
    masks = [sum((a^b)<<i for i,(a,b) in enumerate(zip(x,y))) for x,y in combinations(W,2)]
    check(all(a&b for a in masks for b in masks))
    for k in (1,2,3,4):
        histograms = Counter(tuple(sum(W[j][i] for j in v) for i in range(6))
                             for v in combinations_with_replacement(range(8),k))
        check(sum(c-1 for c in histograms.values())==int(k==4))
    # At each site choose the first permutation sending one side of
    # the alternating trade to the other.
    E,O = (0,3,5,6),(1,2,4,7)
    perm = [next(p for p in permutations(range(4))
                 if all(W[E[p[k]]][i]==W[O[k]][i] for k in range(4))) for i in range(6)]
    total = flips = 0
    for v in product(range(8),repeat=4):
        w = tuple(ix.get(tuple(W[v[perm[i][k]]][i] for i in range(6))) for k in range(4))
        if None not in w:
            total += 1
            flips += (v.count(7)+w.count(7))%2
    check((Q(total,8**4),Q(total-2*flips,8**4))==(Q(1,32),Q(3,128)))
    print(f"Six-qubit control: {total} surviving four-slot terms, {flips} sign changes, 1/32 versus 3/128.")


def test_spin_gram():
    # Project onto the kernels of the downward incidence maps of the
    # binary slices. Lower-degree components are removed inductively.
    # This gives single-site overlaps without numerical SU(2) integration.
    tested = 0
    for k in range(1,10):
        @lru_cache(None)
        def harmonic(h,a,b):
            # Kernel of the projection matrix on h-subsets.
            return Q(int(a==b))-sum(lift(i,a,b)/comb(k-2*i,h-i) for i in range(h))

        @lru_cache(None)
        def lower(a,i):
            return tuple(sum(1<<j for j in s) for s in combinations(bits(a),i))

        @lru_cache(None)
        def lift(i,a,b):
            return sum(harmonic(i,s,t) for s,t in product(lower(a,i),lower(b,i)))
        # Representatives for all pairs of strings under permutations.
        for a,b in product(range(k+1),repeat=2):
            for t in range(max(0,a+b-k),min(a,b)+1):
                u = (1<<a)-1
                v = (1<<t)-1 | (((1<<(b-t))-1)<<a)
                d = (u^v).bit_count()
                result = Q(0)
                pa = Q(0)
                for i in range(min(a,k-a,b,k-b)+1):
                    U,V = comb(k-2*i,a-i),comb(k-2*i,b-i)
                    num = lift(i,u,v)
                    result += num**2/(U*V*(k-2*i+1))
                    if u==v:
                        p = Q(comb(k,i)-(comb(k,i-1) if i else 0),comb(k,a))
                        check(num/U==p,k,a,i)
                        pa += p
                if u==v:
                    check(pa==1)
                check(result==Q(1,(k+1)*comb(k,d)),k,u,v,result)
                tested += 1
    print(f"Spin recovery: {tested} permutation classes of string pairs, all sizes through nine copies.")


def compositions(total,n):
    if n==1:
        yield (total,)
    else:
        for i in range(total+1):
            for tail in compositions(total-i,n-1):
                yield (i,)+tail


def test_storage():
    # Charges and conditional occupations for all phase choices on a
    # two-bit square with unequal anchor.
    weights = (4,1,1,1)
    examples = 0
    for k in range(1,11):
        q = {v:Q(factorial(k)*prod(t**s for t,s in zip(weights,v)),
                 7**k*prod(factorial(s) for s in v)) for v in compositions(k,4)}
        def charge(v):
            return (v[1]+v[3],v[2]+v[3])
        sectors = defaultdict(list)
        for v in q:
            sectors[charge(v)].append(v)
        P = {u:sum(q[v] for v in x) for u,x in sectors.items()}
        check(sum(P.values())==1)
        for u,words in sectors.items():
            # For each possible required pattern, l=3 conditional draws
            # all covering it imply the lower bound on their intersection.
            moments = Counter()
            for v,w,t in product(words,repeat=3):
                minimum = sum(min(a) for a in zip(v[1:],w[1:],t[1:]))
                moments[minimum] += q[v]*q[w]*q[t]/P[u]**3
            check(sum(moments.values())==1)
            for x in words:
                for j in (1,2,3):
                    count = x[j]
                    mass = sum(q[v] for v in words if v[j]>=count)/P[u]
                    check(mass**3<=sum(p for a,p in moments.items() if a>=count))
                    examples += 1
            # All charge-preserving histogram displacements are integer
            # multiples of (1,-1,-1,1). The integer shift is unique.
            for v,w in product(words,repeat=2):
                check(tuple(x-y for x,y in zip(v,w))==tuple((v[0]-w[0])*a for a in (1,-1,-1,1)))
    print(f"Occupation memory: {examples} conditional three-draw containment bounds and exact charge displacements.")


def test_hidden_clock():
    # A basis of functions of the cut set checks the whole inverse map.
    # G(J)=E[F(J union R)]. Inverse coefficients have alternating signs.
    trials = 0
    for boundaries in range(0,8):
        d = 1<<boundaries
        for p in (Q(0),Q(1,7),Q(1,2),Q(8,9)):
            prob = [p**x.bit_count()*(1-p)**(boundaries-x.bit_count()) for x in range(d)]
            inverse = [(-p)**x.bit_count()/(1-p)**boundaries for x in range(d)]
            check(sum(abs(t) for t in inverse)==((1+p)/(1-p))**boundaries)
            recovered = [0]*d
            for i,j in product(range(d),repeat=2):
                recovered[i|j] += prob[i]*inverse[j]
            check(recovered==[1]+[0]*(d-1))
            trials += d
    print(f"Hidden clock: {trials} basis functions with exact interval-union inversion.")


def cmul(x,y):
    a,b = x
    c,d = y
    return (a*c-b*d,a*d+b*c)


def test_dicke_shift():
    # Conditional two-word density with phase (3+4i)/5 on the lower
    # off-diagonal. These cases include unequal populations and interior
    # mixed states. Use unnormalized sums of Dicke strings: the missing
    # binomial square root is a common positive factor.
    phase = (Q(3,5),Q(4,5))
    trials = 0
    for a,r in ((Q(1,2),Q(1,2)),(Q(1,2),Q(1,4)),(Q(2,5),Q(1,3))):
        check(a*(1-a)>=r*r)
        D = (((a,0),(r*phase[0],-r*phase[1])),
             ((r*phase[0],r*phase[1]),(1-a,0)))
        for k in range(1,7):
            blocks = defaultdict(lambda:[Q(0),Q(0)])
            for i,j in product(range(1<<k),repeat=2):
                if i.bit_count()<j.bit_count():
                    continue
                z = (1,0)
                for l in range(k):
                    z = cmul(z,D[(i>>l)&1][(j>>l)&1])
                v = blocks[i.bit_count(),j.bit_count()]
                v[0] += z[0]
                v[1] += z[1]
            for (i,j),z in blocks.items():
                for _ in range(i-j):
                    z = cmul(z,(phase[0],-phase[1]))
                check(z[0]>0 and z[1]==0)
                if a==r==Q(1,2):
                    check(z[0]==Q(comb(k,i)*comb(k,j),1<<k))
                trials += 1
    print(f"Dicke shifts: {trials} exact weight-pair phases for pure and mixed inputs.")


def test_fiber_count():
    # For a 2 by 4 integer matrix count all lattice displacements
    # attainable in a box and compare with every individual fiber.
    checks = 0
    for t in range(1,8):
        vals = defaultdict(list)
        for z in product(range(t+1),repeat=4):
            a,b,c,d = z
            vals[a+b-c,b+c-d].append(z)
        size = len(vals)
        total = (t+1)**4
        ker = {(a,b,a+b,a+2*b)
               for a,b in product(range(-t,t+1),repeat=2)
               if abs(a+b)<=t and abs(a+2*b)<=t}
        check(size*len(ker)>=total)
        for vs in vals.values():
            check(len(vs)<=len(ker))
            for z in vs:
                check(tuple(y-x for x,y in zip(vs[0],z)) in ker)
            checks += 1
    print(f"Integer fibers: {checks} complete bounded lists and simultaneous translation bounds.")


def test_projected_charges():
    # Directly average the typical quadratic statistic before centering
    # over every small sign matrix, without using asymptotic normality.
    checked = 0
    for N,m in ((2,3),(3,3),(3,4),(4,3)):
        for y in (tuple((-1)**i for i in range(m)),tuple(i%3-1 for i in range(m))):
            total = frob = 0
            for z in product((-1,1),repeat=N*m):
                A = [z[i*m:(i+1)*m] for i in range(N)]
                Z = [sum(a*b for a,b in zip(row,y)) for row in A]
                for i,j in permutations(range(N),2):
                    g = sum(a*b for a,b in zip(A[i],A[j]))
                    total += Z[i]*Z[j]*g
                    frob += g*g
                checked += 1
            check(Q(total,2**(N*m)*m*m)==Q(N*(N-1)*sum(v*v for v in y),m*m))
            check(Q(frob,2**(N*m)*m*m)==Q(N*(N-1),m))
    print(f"Charge geometry: {checked} signed matrix and direction pairs with both quadratic averages.")


def test_refined_exponent():
    # Differentiate the two determinants by the exact permutation
    # expansion. Check the net second-order contribution after the
    # orthogonal-residual and covariance corrections.
    def det_slope(E):
        n = len(E)
        result = 0
        for perm in permutations(range(n)):
            parity = (-1)**sum(perm[i]>perm[j] for i,j in combinations(range(n),2))
            constant,linear = 1,0
            for i,j in enumerate(perm):
                constant,linear = constant*int(i==j),linear*int(i==j)+constant*E[i][j]
            result += parity*linear
        return result
    count = 0
    for s in range(2,7):
        r = s-1
        check(-Q(r*r,4)+Q(comb(s,2),2)==Q(r,4))
        for a,b in combinations_with_replacement(range(s+1),2):
            D = [[int((i,j) in ((a,b),(b,a))) for j in range(s+1)] for i in range(s+1)]
            L = [(1,)+(0,)*s,(0,)+(1,)*s]
            T = [[-x for x in row] for row in mm(mm(L,D),list(zip(*L)))]
            derivative = -Q(det_slope(D)+det_slope(T),2)
            check(derivative==int(1<=a<b),s,a,b,derivative)
            count += 1
    print(f"Refined threshold: {count} determinant derivatives and five fluctuation cancellations.")


def test_projection_normalization():
    # Coefficients v stand for A^T z. Compare a Gram-Schmidt projection
    # to the stated quadratic form via independent rational elimination.
    def dot(u,v):
        return sum(a*b for a,b in zip(u,v))

    count = sensitive = 0
    for root in (2,3):
        m = root**2
        B = [(1,)*m, tuple(int(i==1) for i in range(m)),
             tuple(i%3-1 for i in range(m))]
        M = [[Q(dot(u,v),m) for v in B] for u in B]
        ortho = []
        for v in B:
            for u in ortho:
                t = Q(dot(u,v),dot(u,u))
                v = tuple(x-t*y for x,y in zip(v,u))
            check(dot(v,v)>0)
            ortho.append(v)
        for v in product((-1,1), repeat=m):
            lhs = sum(Q(dot(v,w)**2,dot(w,w)) for w in ortho)/m
            b = [Q(dot(w,v),root) for w in B]
            aug = [row+[z] for row,z in zip(M,b)]
            for j in range(len(B)):
                aug[j] = [x/aug[j][j] for x in aug[j]]
                for i in range(len(B)):
                    if i!=j:
                        aug[i] = [x-aug[i][j]*y for x,y in zip(aug[i],aug[j])]
            bare = dot(b,[row[-1] for row in aug])
            check(lhs==bare/m and 0<=lhs<=1)
            sensitive += int(lhs!=bare)
            count += 1
    check(count==sensitive==528)
    print(f"Projection normalization: {count} Gram-Schmidt comparisons detect the missing factor.")


if __name__ == "__main__":
    test_ring()
    test_charge()
    test_groups()
    test_noise()
    test_likelihood()
    test_rare_masks()
    test_forests()
    test_adaptation()
    test_tail()
    test_quantiles()
    test_lazy()
    test_weighted_centering()
    test_local_moments()
    test_six_qubits()
    test_spin_gram()
    test_storage()
    test_hidden_clock()
    test_dicke_shift()
    test_fiber_count()
    test_projected_charges()
    test_refined_exponent()
    test_projection_normalization()
