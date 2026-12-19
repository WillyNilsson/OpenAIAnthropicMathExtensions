"""Finite controls for Hidden phases and quantum memory.

Run with Python 3.11+ and the standard library. The cycle and grid
calculations exercise the written hypotheses at small sizes. They do
not prove the asymptotic statements.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product, permutations
from math import comb, factorial, prod, isqrt


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def counts(total, size):
    if size==1:
        yield (total,)
        return
    for j in range(total+1):
        for x in counts(total-j,size-1):
            yield (j,)+x


def neighbors(C):
    e = C[:-1]
    return tuple(e[i-1]+e[i] for i in range(len(e)))


def weight(C,letters):
    return factorial(sum(C))//prod(map(factorial,C))*prod(a**n for a,n in zip(letters,C))


def test_counts():
    # The rank-two control. Sector numbers in integer units of 1/100.
    q = defaultdict(lambda: [0,0])
    for C in counts(2,4):
        q[sum(i*c for i,c in enumerate(C))][C[-1]%2] += weight(C,[1,2,3,4])
    check(sum(map(sum,q.values()))==100)
    check({s:row for s,row in q.items() if min(row)}=={3:[12,8],4:[9,16]})
    check(sum(abs(u-v) for u,v in q.values())==66)
    check(sum(Q((u-v)**2,u+v) for u,v in q.values())==55+Q(4,5)+Q(49,25))

    cases = examined = ordered = 0
    for L in (4,6,8,10,12):
        d = L//2
        for k in range(1,d+2):
            byflag = defaultdict(lambda: [0,0])
            distrib = Counter()
            rep = {}
            rows = defaultdict(list)
            for C in counts(k,L+1):
                f = neighbors(C)
                D = sum(C[::2])-C[-1]-sum(C[1::2])
                W = weight(C,[1]*L+[L])
                distrib[D] += W
                byflag[f][C[0]%2] += W
                a = rep.setdefault(f,C)
                check(all(x-y==(-1)**j*(C[0]-a[0]) for j,(x,y) in enumerate(zip(C[:-1],a[:-1]))))
                check(C[-1]==a[-1])
                rows[f].append((D,C[0],W))
                examined += 1
            check(sum(distrib.values())==(2*L)**k)
            for d0 in range(-k,k+1):
                check(Q(distrib[d0],(2*L)**k)==Q(comb(2*k,k+d0),4**k))
            mixed = [v for v in byflag.values() if min(v)]
            check(bool(mixed)==(k>=d))
            if k==d:
                check(mixed==[[factorial(d)]*2])
            for seq in rows.values():
                seq.sort()
                for (u,i,_),(v,j,_) in zip(seq,seq[1:]):
                    check(v-u==L and j-i==1)
            if (L+1)**k<=120000:
                direct = defaultdict(lambda:[0,0])
                for word in product(range(L+1),repeat=k):
                    sites = [0]*L
                    for a in word:
                        if a<L:
                            sites[a]+=1
                            sites[(a+1)%L]+=1
                    direct[tuple(sites)][word.count(0)%2] += L**word.count(L)
                    ordered += 1
                check(direct==byflag)
            cases += 1
    print(f"Translated counts: {cases} cycle laws, {examined} count vectors, {ordered} ordered strings and a rank-two check.")


def test_flags():
    # A two-coordinate parity channel can lose all phase in one sector
    # while being nonorthogonal in another. Also test a tree with a zero
    # direct endpoint overlap. Gram is formed from three rational vectors.
    V = [(1,0,0),(Q(2,3),Q(1,3),Q(2,3)),(0,0,1)]
    G = [[sum(a*b for a,b in zip(u,v)) for v in V] for u in V]
    det = sum((-1)**sum(p[j]<p[i] for i in range(3) for j in range(i+1,3))
              *prod(G[i][p[i]] for i in range(3)) for p in permutations(range(3)))
    check(G[0][2]==0 and det==Q(1,9) and det*G[0][1]*G[1][2]==Q(4,81))
    for k in range(1,15):
        for j in range(k+1):
            # Two equally likely same-charge alternatives and a third label.
            r = sum((-1)**a*comb(j,a) for a in range(j+1))
            check(r==int(j==0))
    print("Sectors: connected three-dimensional span with orthogonal endpoints and 119 equal-or-orthogonal fibers.")


def test_phase_variance():
    """Evaluate joint ladder moments directly on sparse state vectors.

    Signs +1 and -1 denote Z_j and conj(Z_j) in the data. At one site
    their first moments are a ladder and its adjoint, their second moments
    vanish and their mixed second moment is (3/2)I.
    """
    pairs = count = 0
    for L,sgn in product((8,10,12,16,24,32),(1,-1)):
        signs = [sgn]+[1]*(L-1)
        edges = [(1<<i)|(1<<((i+1)%L)) for i in range(L)]
        amplitudes = dict(zip(edges,signs))
        for lam in (Q(1),Q(1,2),Q(2,3)):
            # E_j are the normalized terms X_j/mu_j. No vacuum-to-edge
            # term can contribute to these two-factor moments: two distinct
            # uncancelled flips after a shared endpoint are at distance 2.
            def two(i,j,conjugate):
                ops = defaultdict(list)
                for k,ad in ((i,False),(j,conjugate)):
                    for site in (k,(k+1)%L):
                        ops[site].append((-1)**(k+ad))
                factor = 4*L*signs[i]*signs[j]/lam**4
                down = up = 0
                for pos,ls in ops.items():
                    if len(ls)==2:
                        if ls[0]==ls[1]:
                            return Q(0)
                        factor *= Q(3,2)
                    else:
                        factor *= lam
                        if ls[0]==1:
                            down |= 1<<pos
                        else:
                            up |= 1<<pos
                if not down|up:
                    return factor
                check(up not in edges and down not in edges or (up and down))
                score = 0
                for a,w in amplitudes.items():
                    if a&up or a&down!=down:
                        continue
                    target = (a^down)|up
                    check(target!=0)
                    score += w*amplitudes.get(target,0)
                return factor*Q(score,2*L)
            total = Q(0)
            for i,j in product(range(L),repeat=2):
                direct = two(i,j,False)
                adjoint = two(i,j,True)
                if i==j:
                    check(direct==0 and adjoint==9*L/lam**4)
                elif (i-j)%L in (1,L-1):
                    check(direct==3/lam**2 and adjoint==0)
                else:
                    check(adjoint==2*((i-j)%2==0))
                    check(direct==2*((i-j)%2!=0))
                total += (adjoint-direct)/2
                pairs += 1
            check(total == 9*L*L/(2*lam**4) - 3*L/lam**2 + L)
            count += 1
    print(f"Accumulated phase: {count} unlinked sign and retention cases, {pairs} ordered edge pairs, exact covariance.")


def test_calibration():
    # A rational minimal rotation about y at each vertex. Flipping the
    # angle sign on all sites leaves the expectation unchanged by parity.
    # Actual matrix elements, ignoring the common 1/(2L) normalization.
    L = 16
    cases = 0
    for sign in (-1,1):
        weights = {0:4}
        for i in range(L):
            weights[(1<<i)|(1<<((i+1)%L))] = sign if i==0 else 1
        check(sum(v*v for v in weights.values())==2*L)
        for t in (Q(1,4),Q(1,20),Q(1,100)):
            c,s = (1-t*t)/(1+t*t),2*t/(1+t*t)
            for mask in ((0,1),(1,2),(15,0),(0,1,2,3),(0,1,4,5),(0,1,14,15)):
                for lam in (Q(1),Q(3,5)):
                    def moment(x,y):
                        M = [[-y,x+1],[x-1,y]]
                        val = 0
                        cover = sum(1<<j for j in mask)
                        for a,v in weights.items():
                            for b,w in weights.items():
                                if (a^b)&~cover:
                                    continue
                                val += v*w*prod(M[(a>>j)&1][(b>>j)&1] for j in mask)
                        return val*Q(1,2*L)*(lam/2)**len(mask)
                    check(moment(c,s)==moment(c,-s))
                    check(abs(moment(c,s)-moment(1,0))<=20*s*s)
                    if len(mask)==2:
                        check(moment(1,0)==lam**2*Q(sign if mask==(0,1) else 1,8))
                    cases += 1
    # All three statements use two independent Bernoulli signs conditional
    # on a fixed polarization axis and the first two Haar coordinate moments.
    for r in (Q(1,2),Q(3,5),Q(7,8)):
        same = resets = 0
        # The six signed axes match the first and second Haar moments.
        directions = [-1,1,0,0,0,0]
        for x,y in product(directions,repeat=2):
            for a,b in product((-1,1),repeat=2):
                same += a*b*(1+a*r*x)*(1+b*r*x)/144
                resets += a*b*(1+a*r*x)*(1+b*r*y)/144
        check(same==r*r/3 and resets==0)
    print(f"Calibration: {cases} tilted-axis and parity checks, three reset detector comparisons.")


def rate_interval():
    """Outward integer bounds on equation for R(1/256), no library constants."""
    scale = 10**32
    def ceildiv(x,y):
        return -((-x)//y)
    def fixed(q):
        return q.numerator*scale//q.denominator,ceildiv(q.numerator*scale,q.denominator)
    def atan_inv(a):
        u = sum(Q((-1)**j,(2*j+1)*a**(2*j+1)) for j in range(32))
        return u,u+Q(1,65*a**65)
    a,b = atan_inv(5)
    c,d = atan_inv(239)
    # Machin's formula and the atanh series for ln(2).
    pi_lo,pi_hi = fixed(16*a-4*d)[0],fixed(16*b-4*c)[1]
    ell = 2*sum(Q(1,(2*j+1)*3**(2*j+1)) for j in range(40))
    l_lo,l_hi = fixed(ell)[0],fixed(ell+Q(9,4*81*3**81))[1]
    check(3*scale<pi_lo<=pi_hi<4*scale and 0<l_lo<=l_hi<scale)
    # x is bracketed in units of 1/scale. Bound exp(-x) from below
    # by (1-x/2^b)^(2^b), above by (1+x/2^b)^(-2^b).
    def exp_interval(l,h):
        check(0<=l<=h<30*scale)
        n = 1<<43
        x = scale-ceildiv(h,n)
        y = ceildiv(scale*scale*n,scale*n+l)
        for _ in range(43):
            x = x*x//scale
            y = ceildiv(y*y,scale)
        check(0<=x<=y<=scale)
        return x,y
    m = 45000
    sl=sh=0
    cl=ch=scale
    for j in range(1,m+1):
        cl = cl*(2*j-1)//(2*j)
        ch = ceildiv(ch*(2*j-1),2*j)
        l = pi_lo*j*cl//(32*scale)
        h = ceildiv(pi_hi*j*ch,32*scale)
        xl,xh = exp_interval(l,h)
        sl += xl//(2*j*(2*j-1))
        sh += ceildiv(xh,2*j*(2*j-1))
    # j*c_j increases. Sum of the remaining 1/(2j*(2j-1)) <= 1/(4m).
    sh += ceildiv(xh,4*m)
    lo,hi = 1-Q(sh,l_lo),1-Q(sl,l_hi)
    check(Q(6584033,10**8)<lo<hi<Q(6584035,10**8))
    floor = lo*10**10//1
    ceiling = -(-hi*10**10//1)
    print(f"Rate at 1/256: {m} terms plus analytic tail, 10^10 times the rate lies between {floor} and {ceiling}.")


def test_flag_xor():
    """Compare direct and diagonal-sum expressions with unequal flags."""
    # The binary [15,11,3] code has dual words of weight eight.
    def syndrome(x):
        r = 0
        for i in range(15):
            if x>>i&1:
                r ^= i+1
        return r
    C = [x for x in range(1<<15) if syndrome(x)==0]
    check(len(C)==2048)
    B = [0]+[1<<i for i in range(15)]
    l = len(B)
    signs = [[1-2*((s&x).bit_count()%2) for s in B] for x in C]
    trials = 0
    for run in range(5):
        # Denominator 12 in each place, including deterministic and
        # perfectly readable positions. Work on the indicated shell.
        def law(r):
            p = [(i*i+3*i+r)%7 for i in range(15)]
            return [prod(w if s>>i&1 else 12-w for i,w in enumerate(p)) for s in B]
        p,q = law(run),law(run+1)
        check(p!=q)
        for k in (1,2,3):
            # Real Kraus block with entries sqrt(q_i p_j) times a rank-k
            # integer product, up to scale. Its amplitudes are rational.
            X = [[q[i]*((2*i+u+run)%7-3) for i in range(l)] for u in range(k)]
            Y = [[p[i]*((i+3*u-run)%11-5) for i in range(l)] for u in range(k)]
            def dot(x,y):
                return sum(a*b for a,b in zip(x,y))
            direct = sum(sum(dot(x,s)*dot(y,s) for x,y in zip(X,Y))**2 for s in signs)
            diag = Counter()
            for i,j in product(range(l),repeat=2):
                diag[B[i]^B[j]] += sum(x[i]*y[j] for x,y in zip(X,Y))
            check(direct>0 and direct==len(C)*sum(v*v for v in diag.values()))
            trials += 1
    print(f"Flag transfer: {trials} rank-limited comparisons across unequal sector laws on 2048 codewords.")


def test_matching():
    """Rational finite power-sum controls, separate from the perturbed grid."""
    total = 0
    for h in range(2,7):
        # Half-angle nodes via the rational parametrization of the circle.
        u = [Q(i,2*h+1) for i in range(2*h+2)]
        xy = [((1-t*t)/(1+t*t),2*t/(1+t*t)) for t in u]
        w = [(1+t*t)**h/prod(t-v for v in u if v!=t) for t in u]
        check(sum(w)==0)
        norm = sum(max(0,x) for x in w)
        def weights(s):
            return [Q(99,100)*(j==0)+max(0,s*x)/(100*norm) for j,x in enumerate(w)]
        A,B = weights(1),weights(-1)
        check(sum(A)==sum(B)==1 and A[-1]>0==B[-1])
        def multiply(z,w):
            x,y = z
            a,b = w
            return x*a-y*b,x*b+y*a
        v = [(1,0)]*len(xy)
        for order in range(h+1):
            for i in (0,1):
                check(sum((a-b)*z[i] for a,b,z in zip(A,B,v))==0)
            v = [multiply(x,y) for x,y in zip(v,xy)]
        def half_moment(law,j):
            # All half angles in [0,pi/2]; the inner products are nonnegative.
            return sum(law[i]*law[k]*(x*u+y*v)**j for i,(x,y) in enumerate(xy)
                       for k,(u,v) in enumerate(xy))
        for j in range(1,h+1):
            check(half_moment(A,j)==half_moment(B,j))
            total += 1
        check(A[0]*A[-1]>B[0]*B[-1])
        # Every signing has strictly less than 2% average sector probability.
        check((1-half_moment(A,1))/4<Q(1,50))
    print(f"Matched invariants: five rational angle pairs, {total} exact overlap moments, different orthogonal masses.")


def test_hidden_clock():
    """Compare exact hidden-reset runs with independent boundary enumeration."""
    cases = 0
    for p in (Q(1,2),Q(4,5),Q(9,10)):
        for t in range(1,11):
            hist = Counter()
            for word in product((False,True),repeat=t-1):
                cur = high = 1
                for keep in word:
                    cur = cur+1 if keep else 1
                    high = max(high,cur)
                s = sum(word)
                hist[high] += p**s*(1-p)**(t-1-s)
            seq = {1:Q(1)}
            for d in range(1,t+1):
                miss = sum(v for j,v in hist.items() if j<d)
                check(1-miss<=t*p**(d-1))
                check(miss<=(1-p**(d-1))**(t//d))
                # Dynamic programming on run lengths, absorbing on success.
                seq = {} if d==1 else {1:Q(1)}
                for _ in range(t-1):
                    seq = {1:(1-p)*sum(seq.values()),
                           **{i+1:p*v for i,v in seq.items() if i+1<d}}
                check(miss==sum(seq.values()))
                cases += 1
    print(f"Renewals: {cases} exact stable-window comparisons.")


def test_grid():
    # The actual unperturbed grids at the three endpoint/interior
    # rotations. Angles are rational multiples of pi. Center modulo 2
    # before summing the cosines of half angles. Their two sine terms
    # telescope. The last bounds certify the continuous perturbation.
    trials = harmonics = 0
    for m in range(9,102,2):
        alpha,beta = Q(1,50),Q(1,50*m)
        r,eps = Q(2,m**4),Q(1,m**6)
        check((m-1)*(m*eps+m*r*r)<r and (m-1)*m*r<1)
        margin = beta/(6*m*m)*((1-alpha-beta)/4-3*Q(22,7)*alpha/8)
        check(margin>alpha*eps+beta*r)
        check(Q(3,4*m)-2*r-eps>eps)
        for t in (Q(1,4),Q(1,3),Q(1,2)):
            for a in (0,1):
                y = sorted(((2*j+t)/m-a+1)%2-1 for j in range(m))
                check(y[0]>-1 and y[-1]<1)
                check(all(z-x==Q(2,m) for x,z in zip(y,y[1:])))
                center = t if not a else t-1
                check(y[0]-Q(1,m)==center/m-1 and y[-1]+Q(1,m)==center/m+1)
                trials += 1
        for ell in range(1,(m+1)//2):
            # Multiplying the grid by the ell-th character visits
            # every element of a nontrivial cyclic subgroup equally.
            v = Counter(j*ell%m for j in range(m))
            check(len(v)>1 and len(set(v.values()))==1)
            harmonics += 1
    print(f"Regular grid: {trials} centered sums and {harmonics} vanishing characters, all odd m from 9 to 101 pass the perturbation margins.")


def test_product_readout():
    # Independent evaluation of the calibrated one-shot second moment
    # in the physical state, including overlapping edges. The complex
    # transverse directions are Pythagorean pairs of rational numbers.
    def conj(x):
        return x[0],-x[1]
    def mul(x,y):
        return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
    def unit(t):
        return ((1-t*t)/(1+t*t),2*t/(1+t*t))
    totals = pairs = 0
    for L,sgn in product((8,10,12,16,24),(1,-1)):
        mask = [(1<<i)|(1<<((i+1)%L)) for i in range(L)]
        signs = [sgn]+[1]*(L-1)
        amp = dict(zip(mask,signs))
        for setting in (0,1):
            u = [unit(Q(1,2) if not setting else Q((3*i+5)%11-5,7)) for i in range(L)]
            # exp(i epsilon) = i * sign * conjugate of the two axes.
            a = [mul((0,signs[i]),conj(mul(u[i],u[(i+1)%L]))) for i in range(L)]
            for lam in (Q(1),Q(2,3),Q(1,2)):
                second = Q(0)
                for i,j in product(range(L),repeat=2):
                    flip = mask[i]^mask[j]
                    if i==j:
                        direct = target = L/lam**4
                    else:
                        # Two or four flips never take vacuum to a member
                        # of the support here. Each edge ket has amplitude
                        # sign/sqrt(2L). Repeated measured sites cancel.
                        real = imag = Q(0)
                        for x,c in amp.items():
                            y = x^flip
                            if y not in amp:
                                continue
                            z = (c*amp[y],0)
                            for k in range(L):
                                if flip>>k&1:
                                    z = mul(z,conj(u[k]) if x>>k&1 else u[k])
                            real += z[0]
                            imag += z[1]
                        check(imag==0)
                        direct = real*lam**(flip.bit_count()-4)/2
                        target = mul(a[i],conj(a[j]))[0]
                        if mask[i]&mask[j]:
                            target /= lam**2
                    check(direct==target,L,i,j)
                    second += (-1)**(i+j)*direct
                    pairs += 1
                mean = sum((-1)**i*v[1] for i,v in enumerate(a))
                offset = sum((-1)**i*v[0] for i,v in enumerate(a))
                near = sum(mul(a[i],conj(a[i-1]))[0] for i in range(L))
                check(second-mean**2==L**2/lam**4-L+offset**2-2*(1/lam**2-1)*near)
                totals += 1
    print(f"Calibrated product readout: {totals} variances from {pairs} ordered pairs at two settings, both signs and three retentions.")


def test_link_cost():
    cases = 0
    for L,B in product((8,10,16,32),range(2,11)):
        law = Counter()
        for word in product((-1,1),repeat=B):
            score = sum(x*y for x,y in zip(word,word[1:]))
            law[score] += (L-1)**word.count(1)
        r = 1-Q(2,L)
        mean = Q(sum(x*w for x,w in law.items()),L**B)
        var = sum((x-mean)**2*w for x,w in law.items())/L**B
        check(mean==(B-1)*r*r)
        check(var==(B-1)*(1-r**4)+2*(B-2)*r*r*(1-r*r) and var<=Q(16*B,L))
        cases += 1
    print(f"Spatial links: {cases} exact phase-generator variances by weighted sign enumeration.")


def test_lifted_loops():
    """Correct face sums on an annulus using only integer residues.

    A turn is 65536. The caller chooses arbitrary representatives of
    the site angles, including changes by several integer turns. Merged
    rectangles may straddle the periodic cut. All path identities below
    are checked exactly with signed integer arithmetic.
    """
    from random import Random
    rand = Random(860107)
    turn = 65536
    def principal(x):
        return (x+turn//2)%turn-turn//2

    def rectangles(sites,L):
        rect = [(x,x,y,y) for x,y in sorted(set(sites))]
        # Merge in a common lift. Test instances have width below L/2.
        while True:
            choice = None
            for i,(a,b,c,d) in enumerate(rect):
                for j,(u,v,w,z) in enumerate(rect[:i]):
                    if max(c-z,w-d)>3:
                        continue
                    off = round(Q(a+b-u-v,2*L))*L
                    if max(a-v-off,u+off-b)<=3:
                        choice = (i,j,(min(a,u+off),max(b,v+off),min(c,w),max(d,z)))
                        break
                if choice:
                    break
            if not choice:
                break
            i,j,r = choice
            rect.pop(i)
            rect.pop(j)
            rect.append(r)
        return [(a-1,b+1,c-1,d+1) for a,b,c,d in rect]

    trials = faces = crossings = lifted = rejected = 0
    for L,N in ((24,18),(36,24),(48,30),(60,42)):
        def H(x,y):
            return 0,x%L,y
        def V(x,y):
            return 1,x%L,y
        def boundary(a,b,c,d):
            return ([(H(x,c),1) for x in range(a,b)]+[(V(b,y),1) for y in range(c,d)]
                    +[(H(x,d),-1) for x in range(a,b)]+[(V(a,y),-1) for y in range(c,d)])
        for k in range(10):
            # Two defects separated by the periodic seam plus irregular
            # clusters, with a second merge sometimes needed.
            bad = [(L-1,5),(1,6),(L//2,N-5),(L//2+2,N-4)]
            for j in range(k):
                bad.append((rand.randrange(L//5,4*L//5),rand.randrange(3,N-2)))
            boxes = rectangles(bad,L)
            check(all(0<c<d<N for a,b,c,d in boxes))
            if any(2*(b-a)>=L for a,b,c,d in boxes):
                # The protocol rejects these large-hole screens.
                rejected += 1
                continue
            crossings += sum(a//L!=b//L for a,b,c,d in boxes)
            inside = {(x%L,y) for a,b,c,d in boxes for x in range(a,b) for y in range(c,d)}
            cells = [boundary(*b) for b in boxes]
            cells += [boundary(x,x+1,y,y+1) for x in range(L) for y in range(N)
                      if (x,y) not in inside]
            incid = defaultdict(list)
            for i,edges in enumerate(cells):
                for e,sgn in edges:
                    incid[e].append((i,sgn))
            graph = defaultdict(list)
            for e,hits in incid.items():
                if len(hits)==1:
                    check(e[0]==0 and e[2] in (0,N))
                    hits.append((-1,-hits[0][1]))
                (i,t),(j,u) = hits
                check(t+u==0)
                graph[i].append((j,e,u))
                graph[j].append((i,e,t))
            parent,order = {-1:None},[-1]
            for i in order:
                for j,e,u in graph[i]:
                    if j not in parent:
                        parent[j] = (i,e,u)
                        order.append(j)
            check(len(order)==len(cells)+1)
            for b in (0,turn//2):
                psi = {(x,y):rand.randrange(-4*turn,4*turn)
                       for x in range(L) for y in range(N+1)}
                raw,hidden,noise = {},{},{}
                for e in incid:
                    vert,x,y = e
                    z = ((x+1-vert)%L,y+vert)
                    hidden[e] = psi[x,y]-psi[z]+b*int(x==0 and not vert)
                    noise[e] = rand.randrange(-23,24)
                    raw[e] = principal(hidden[e]+noise[e])
                def value(path,f):
                    return sum(s*f[e] for e,s in path)
                # No use of hidden or noise in the lifting procedure.
                need = [-round(Q(value(path,raw),turn)) for path in cells]+[0]
                out = raw.copy()
                for j in reversed(order[1:]):
                    i,e,u = parent[j]
                    out[e] += turn*u*need[j]
                    need[i] += need[j]
                for path in cells:
                    check(value(path,out)==value(path,noise))
                    faces += 1
                offset = set()
                for y in range(1,N):
                    line = {H(x,y):1 for x in range(L)}
                    for a,z,c,d in boxes:
                        if c<y<d:
                            for x in range(a,z):
                                line.pop(H(x,y))
                                line[H(x,d)] = 1
                            for q in range(y,d):
                                line[V(a,q)] = 1
                                line[V(z,q)] = -1
                    net = Counter()
                    for (vert,x,t),sgn in line.items():
                        net[x,t] -= sgn
                        net[(x+1-vert)%L,t+vert] += sgn
                    check(not any(net.values()) and all(x not in net for x in bad))
                    path = list(line.items())
                    check(value(path,hidden)==b)
                    offset.add(value(path,out)-value(path,noise)-b)
                    lifted += 1
                check(len(offset)==1 and next(iter(offset))%turn==0)
                trials += 1
    check(trials+2*rejected==80 and trials>=60 and crossings>0)
    print(f"Cylinder: large-hole fallbacks {rejected}, {trials} signed screens, {crossings} seam-crossing holes, {faces} face corrections and {lifted} consistent lifted loops.")


def test_site_clocks():
    """Enumerate all interval schedules and all supported words.

    Sites get new vertex IDs only on a reset. The weights of vacuum
    and of each edge in units 1/(2L) are L and 1. Count exact signed
    sector collisions and check the occupied spanning condition.
    """
    clocks = draws = informative = without_global_run = flagged = 0
    for L,k in ((4,3),(6,2),(6,3)):
        words = []
        for word in product(range(L+1),repeat=k):
            subset = [(t,j) for t,j in enumerate(word) if j<L]
            words.append((subset,word.count(0)%2,L**(k-len(subset))))
        for mask in range(1<<(L*(k-1))):
            times = [list(range(L))]
            each_boundary = True
            for t in range(1,k):
                updates = (mask>>((t-1)*L))&((1<<L)-1)
                each_boundary &= bool(updates)
                times.append([t*L+i if (updates>>i)&1 else times[-1][i] for i in range(L)])
            allowed = {tuple(sorted((row[j],row[(j+1)%L]))) for row in times for j in range(L)}
            hist = defaultdict(lambda:[0,0])
            for events,parity,w in words:
                counts = []
                for t,j in events:
                    counts.extend((times[t][j],times[t][(j+1)%L]))
                hist[tuple(sorted(counts))][parity] += w
            check(sum(a+b for a,b in hist.values())==(2*L)**k)
            sensitive = False
            for C,(a,b) in hist.items():
                if not a*b:
                    continue
                sensitive = True
                flagged += 1
                check(k>=L//2)
                # Components use all allowed edges between occupied sites,
                # including edges absent from the particular representative.
                left = set(C)
                spans = False
                while left:
                    seen = {left.pop()}
                    while True:
                        new = {i for i in left
                               if any(tuple(sorted((i,j))) in allowed for j in seen)}
                        if not new:
                            break
                        seen.update(new)
                        left.difference_update(new)
                    spans |= len({i%L for i in seen})==L
                check(spans)
            clocks += 1
            informative += sensitive
            draws += len(words)
            without_global_run += int(sensitive and each_boundary)
    check(without_global_run>0)
    print(f"Site clocks: {clocks} schedules, {draws} words and {flagged} sign-sensitive sectors. Among {informative} informative schedules, {without_global_run} reset somewhere at every boundary.")


def test_common_clock():
    # Laplace transform for a synthetic rational mark survival function
    # using the actual renewal convention. The last run is censored.
    cases = 0
    for stay in (Q(1,5),Q(1,2),Q(8,9)):
        for t in range(2,12):
            weights = [Q(1)]+[Q(5,5+j*j) for j in range(1,t+1)]
            mass = direct = Q(0)
            for pattern in product((0,1),repeat=t-1):
                runs = [1]
                for bit in pattern:
                    if bit:
                        runs[-1] += 1
                    else:
                        runs.append(1)
                count = sum(pattern)
                p = stay**count*(1-stay)**(t-1-count)
                mass += p
                direct += p*prod(weights[j] for j in runs)
            dp = [Q(1)]
            for j in range(1,t+1):
                dp.append(stay**(j-1)*weights[j]+sum(
                    stay**(r-1)*(1-stay)*weights[r]*dp[j-r] for r in range(1,j)))
            check(mass==1 and direct==dp[-1])
            cases += 1
    print(f"Common clock: {cases} exact last-run recursions with rational survival weights.")


def test_layouts():
    # Compare exactly the summed root-fidelity loss over schedules for
    # a diagonal phase oracle WITH the clocks revealed, at first order.
    # Only two perfect matchings occur in a sign-sensitive sector there.
    # Every ordering of either matching is included.
    cases = 0
    values = []
    for L,G in ((6,3),(8,2),(8,4),(10,2)):
        q = L//2
        w = L//G
        pairs = [list(permutations(range(j,L,2))) for j in (0,1)]
        def profile(groups):
            loss = 0
            for mask in range(1<<(G*(q-1))):
                labels = [tuple(range(L))]
                for t in range(1,q):
                    resets = mask>>(G*(t-1))
                    labels.append(tuple(t*L+j if resets>>groups[j]&1 else labels[-1][j]
                                        for j in range(L)))
                def flag(word):
                    x = [-1]*L
                    for t,j in enumerate(word):
                        x[j] = labels[t][j]
                        x[(j+1)%L] = labels[t][(j+1)%L]
                    return tuple(x)
                e,f = [Counter(map(flag,M)) for M in pairs]
                loss += 2*sum((e&f).values())
            return loss
        a,b = profile([i//w for i in range(L)]),profile([i%G for i in range(L)])
        check(a>0 and b>0)
        values.append((a,b))
        cases += 2*(1<<(G*(q-1)))
    check(values==[(48,156),(104,928),(2304,15952),(1152,10420)])
    # For equal-size groups, conjugacy of the full channels just
    # permutes site labels j*w+i to i*G+j at all times. The schedule
    # statistic above keeps the ring edges in their original positions.
    print(f"Clock layouts: {cases} labeled schedules at first distinction. Summed orientation weights (contiguous, interleaved) {values}.")


def test_paired_log():
    # Purely algebraic check of the bias removal by independent factors.
    # Correlated reuse of a single group gives a different answer.
    def cmul(x,y):
        return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
    def series(seq):
        z,s = (Q(1),Q(0)),Q(0)
        for i,v in enumerate(seq,1):
            z = cmul(z,v)
            s += Q((-1)**(i+1),i)*z[1]
        return s
    cases = 0
    for p,r in product((Q(1,2),Q(1,4),Q(5,8)),range(2,9)):
        x,y = (Q(1,8),Q(1,9)),(-Q(1,7),Q(1,15))
        mean = tuple(p*u+(1-p)*v for u,v in zip(x,y))
        direct = sum(p**sum(b)*(1-p)**(r-sum(b))*series([x if j else y for j in b])
                     for b in product((0,1),repeat=r))
        check(direct==series([mean]*r))
        check(direct!=p*series([x]*r)+(1-p)*series([y]*r))
        cases += 1
    print(f"Phase correction: {cases} independent logarithm expansions and negative controls for reusing a sample.")


def phase_walk(n,counts,k):
    M,q = 2*n+1,8*n-1
    w = [1]+[0]*(M-1)
    for j,c in enumerate(counts,1):
        for s in [j]*c+[-j]*(k-c):
            w = [q*e+w[(i-s)%M] for i,e in enumerate(w)]
    return w


def test_cyclic_profiles():
    # Exactly enumerate the coefficients of the residue law. Its cyclic
    # autocorrelation is equivalent to squared Fourier moduli at all labels.
    cases = 0
    for n,k in product(range(2,6),range(1,5)):
        M,q = 2*n+1,8*n-1
        seen = set()
        ref = None
        for counts in product(range(k+1),repeat=n):
            w = phase_walk(n,counts,k)
            check(sum(w)==(q+1)**(n*k))
            peak = [i for i,x in enumerate(w) if x%q]
            check(len(peak)==1 and w[peak[0]]%q==1)
            t = peak[0]
            key = tuple(w[t:]+w[:t])
            check(key not in seen)
            seen.add(key)
            check(all(key[-j]//q%q==counts[j-1] and key[j]//q%q==k-counts[j-1]
                      for j in range(1,n+1)))
            if k>=2:
                check(min(key)>0)
            corr = tuple(sum(w[j]*w[(j+i)%M] for j in range(M)) for i in range(M))
            if ref is None:
                ref = corr
            check(ref==corr)
            cases += 1
        check(len(seen)==(k+1)**n)
    print(f"Sign profiles: {cases} distinct cyclic translations with a common autocorrelation at each size.")


def test_address_witness():
    cases = 0
    for n in range(2,7):
        q,M = 8*n-1,2*n+1
        data = {x:phase_walk(n,x,1) for x in product(range(2),repeat=n)}
        for src,w in data.items():
            pos = [j if x else M-j for j,x in enumerate(src,1)]
            for dst,v in data.items():
                a = sum(x!=y for x,y in zip(src,dst))
                score = sum(w[j]-v[j] for j in pos)
                check(score*4>=3*a*(q+1)**(n-1))
                cases += 1
    print(f"One-copy transport: {cases} exact signed-address witnesses, all ordered flag pairs through n=6.")


def test_word_masks():
    # The sign code on all nonzero addresses. Multiplying by a
    # deterministic mask does not change one- or two-coordinate laws.
    pairs = 0
    for d in range(2,7):
        n = 2**d-1
        rows = [tuple((a&b).bit_count()%2 ^ ((b*b+b//3)%2)
                      for b in range(1,n+1)) for a in range(1<<d)]
        for i in range(n):
            check(sum(x[i] for x in rows)*2==len(rows))
            for j in range(i):
                check(set(Counter((x[i],x[j]) for x in rows).values())=={1<<(d-2)})
                pairs += 1
    print(f"Walsh flags: {pairs} masked pairs with all four outputs equally frequent.")


def test_martingale_control():
    # Forward simulation in the two-row example. The target average
    # profile is a convolution of two independent fair orientations at
    # each site. The reverse cost E|Bin(2,1/2)-1| is exactly 1/2.
    cases = []
    for n in (2,4,8,16,32):
        M,q = 2*n+1,8*n-1
        src = phase_walk(n,[1]*n,2)
        w = [1]+[0]*(M-1)
        for j in range(1,n+1):
            for _ in range(2):
                w = [2*q*x+w[(i+j)%M]+w[(i-j)%M] for i,x in enumerate(w)]
        d = Q(sum(abs(a*2**(2*n)-b) for a,b in zip(src,w)),2*(2*(q+1))**(2*n))
        check(sum(w)==(2*(q+1))**(2*n) and 0<d<=Q(1,32*n))
        # The telescoping error is at most the sum of the probabilities
        # of two successes at the same site, as the one-hit laws agree.
        check(d<=Q(n,(q+1)**2))
        cases.append(d)
    check(sum(Q(comb(2,i)*abs(i-1),4) for i in range(3))==Q(1,2))
    print(f"Conditional means: {len(cases)} forward profile comparisons through n=32 and reverse cost 1/2.")


if __name__ == "__main__":
    test_cyclic_profiles()
    test_address_witness()
    test_word_masks()
    test_martingale_control()
    test_counts()
    test_flags()
    test_phase_variance()
    test_calibration()
    test_flag_xor()
    test_matching()
    test_grid()
    test_product_readout()
    test_link_cost()
    test_lifted_loops()
    test_site_clocks()
    test_common_clock()
    test_layouts()
    test_paired_log()
    test_hidden_clock()
    rate_interval()
