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


if __name__ == "__main__":
    test_counts()
    test_flags()
    test_phase_variance()
    test_calibration()
    test_flag_xor()
    test_matching()
    test_grid()
    test_product_readout()
    test_link_cost()
    test_hidden_clock()
    rate_interval()
