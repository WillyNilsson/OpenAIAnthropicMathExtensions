"""Exact controls for memory.tex. Python 3.11+, no packages or network.

These are finite checks of identities and examples, not automated proofs
of the asymptotic or dimension-uniform statements.
"""
from functools import cache
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb, factorial, prod


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def diagrams(n, d, cap=None):
    if d == 0:
        if n == 0:
            yield ()
        return
    for a in range(min(n, n if cap is None else cap), -1, -1):
        for rest in diagrams(n-a, d-1, a):
            yield (a,) + rest


def add(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


def dims(shape):
    xs = [x+len(shape)-1-i for i, x in enumerate(shape)]
    v = prod(x-y for x, y in combinations(xs, 2))
    dim, rem = divmod(v, prod(factorial(i) for i in range(len(xs))))
    check(not rem)
    f, rem = divmod(factorial(sum(shape))*v, prod(map(factorial, xs)))
    check(not rem)
    return dim, f


@cache
def schur(shape, t):
    """Gelfand-Tsetlin branching with integral, unnormalized input."""
    if len(shape) == 1:
        return t[0]**shape[0]
    return sum(schur(row, t[:-1])*t[-1]**(sum(shape)-sum(row))
               for row in product(*(range(y, x+1)
                                    for x, y in zip(shape, shape[1:]))))


def check_characters():
    terms = products = curvature = heights = laws = 0
    for d in (2, 3, 4):
        inputs = [(1,)*d, tuple(range(d, 0, -1)), (7,)+(2,)*(d-1),
                  (9,)+(1,)*(d-2)+(0,), (1,)+(0,)*(d-1)]
        for n in range(13):
            rows = list(diagrams(n, d))
            for z in rows:
                dim, _ = dims(z)
                check(schur(z, (1,)*d) == dim)
                # Principal specialization tested against direct branching.
                for base in (2, 3):
                    b = Q(1, base)
                    lhs = Q(schur(z, tuple(base**j for j in reversed(range(d)))),
                            base**sum((d-1-i)*a for i, a in enumerate(z)))
                    rhs = prod((1-b**(z[i]-z[j]+j-i))/(1-b**(j-i))
                               for i, j in combinations(range(d), 2))
                    check(lhs == rhs, z, base)
                    heights += 1
            for t in inputs:
                weights = {z:dims(z)[1]*schur(z,t) for z in rows}
                check(sum(weights.values()) == sum(t)**n)
                laws += 1
                for z in rows:
                    terms += 1
                    for a in range(4):
                        for u in diagrams(a,d):
                            w = prod(p**k for p,k in zip(t,u))
                            check(schur(add(z,u),t) >= w*schur(z,t))
                            products += 1
                    # Remove the factorial and squared Vandermonde factors.
                    def orbital(y):
                        return Q(weights[y]*prod(factorial(y[i]+d-1-i)
                                                 for i in range(d)), dims(y)[0]**2)
                    for i,j in combinations(range(d),2):
                        move = tuple((k==i)-(k==j) for k in range(d))
                        left, right = add(z,move), add(z,tuple(-v for v in move))
                        if left in weights and right in weights:
                            check(orbital(z)**2 <= orbital(left)*orbital(right), z,t)
                            curvature += 1
    print(f"Characters: {laws} normalized laws, {terms} blocks, {products} additions, "
          f"{curvature} curvature inequalities and {heights} height identities.")


def check_cartan():
    def spin(a,x,y):
        row = [x**(a-i)*y**i for i in range(a+1)]
        return [Q(z,sum(row)) for z in row]
    cases = sharp = 0
    for a,b in product(range(11),repeat=2):
        c = a+b
        # The squares of the actual coefficients of Sym^(a+b) in Sym^a x Sym^b.
        overlap = [[Q(comb(a,i)*comb(b,j-i),comb(c,j))
                    if i <= j <= i+b else Q(0) for i in range(a+1)]
                   for j in range(c+1)]
        ratio = Q(a+1,c+1)
        check(all(sum(row)==1 for row in overlap))
        check(all(sum(col)*ratio==1 for col in zip(*overlap)))
        for x,y in [(1,0),(1,1),(3,2),(11,1),(1001,1000)]:
            p, q = spin(a,x,y),spin(c,x,y)
            up = [ratio*sum(u*v for u,v in zip(row,p)) for row in overlap]
            down = [sum(u*v for u,v in zip(col,q)) for col in zip(*overlap)]
            check(sum(up)==sum(down)==1)
            check(all(u>=ratio*v for u,v in zip(up,q)))
            check(all(u>=ratio*v for u,v in zip(p,down)))
            if y == 0 and b:
                check(sum(abs(u-v) for u,v in zip(up,q))==2*(1-ratio))
                sharp += 1
            cases += 1
    print(f"Cartan channels: {cases} two-way spin conversions, {sharp} sharp upward errors.")


def multiply(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def positive(a):
    """Exact Schur complements including singular pivots."""
    while a:
        x = a[0][0]
        if x < 0:
            return False
        if not x:
            if any(a[0]) or any(r[0] for r in a):
                return False
            a = [r[1:] for r in a[1:]]
        else:
            a = [[a[i][j]-a[i][0]*a[0][j]/x for j in range(1,len(a))]
                 for i in range(1,len(a))]
    return True


def check_adjoint():
    # In V_(1) x V_(1^(d-1)), the Cartan component is the orthogonal
    # complement of the vectorized identity, in the signed dual basis.
    cases = 0
    for d in (3,4,5):
        n = d*d
        I = list(range(n))
        P = [[Q(i==j)-Q(i%(d+1)==j%(d+1)==0,d) for j in I] for i in I]
        check(multiply(P,P)==P)
        ratio = Q(d,n-1)
        for t in [(1,)*d,tuple(range(d,0,-1)),(2,)+(1,)*(d-1),(100,)+(1,)*(d-1),
                  (7,)*(d-1)+(0,)]:
            u = [prod(t[:j]+t[j+1:]) for j in range(d)]
            y = [a*b for a in t for b in u]
            z = sum(P[i][i]*y[i] for i in I)
            target = [[P[i][j]*y[j]/z for j in I] for i in I]
            check(target==list(map(list,zip(*target))))
            C = multiply([[ratio*P[i][j]*t[j//d]/sum(t) for j in I] for i in I],P)
            S = [[sum(target[d*i+k][d*j+k] for k in range(d))
                  for j in range(d)] for i in range(d)]
            check(sum(C[i][i] for i in I) == sum(S[i][i] for i in range(d)) == 1)
            check(positive([[C[i][j]-ratio*target[i][j] for j in I] for i in I]))
            check(positive([[Q(t[i]*(i==j),sum(t))-ratio*S[i][j]
                             for j in range(d)] for i in range(d)]))
            cases += 1
    print(f"Cartan matrices: {cases} exact pairs of operator inequalities in dimensions 3 to 5.")


def hats(x,w):
    i,r = divmod(x,w)
    if r:
        return [(i*w,Q(w-r,w)),((i+1)*w,Q(r,w))]
    return [(x,Q(1))]


def spread(p,w):
    a = {}
    for x,val in p.items():
        for i,b in hats(x,w):
            for d in range(1-w,w):
                a[i+d] = a.get(i+d,0)+val*b*Q(w-abs(d),w*w)
    return a


def check_counts():
    cases = moments = posterior = 0
    for w in range(1,8):
        for x in range(-2*w,2*w+1):
            p = spread({x:1},w)
            check(sum(p.values()) == 1 and sum(j*v for j,v in p.items()) == x)
            moments += 1
        for n in (6,21,32,49):
            for a,b in [(1,8),(2,5),(9,2)]:
                def prob(a,b):
                    return {j:Q(comb(n,j)*a**j*b**(n-j),(a+b)**n)
                            for j in range(n+1)}
                p,q = prob(a,b),prob(a+1,b)
                f = {j:q[j]/(p[j]+q[j]) for j in p}
                # Send any extrapolated knot output to the closest endpoint.
                def clipped(j):
                    return min(n,max(0,j))
                def induced(arr):
                    z = {j:Q(0) for j in arr}
                    for i,v in spread(arr,w).items():
                        z[clipped(i)] += v
                    return z
                err = max(sum(abs(v-law[j]) for j,v in induced(law).items())/2
                          for law in (p,q))
                cost = sum((p[j]+q[j])/2*sum(
                    z*(f[j]-f[clipped(i)])**2 for i,z in spread({j:1},w).items())
                           for j in p)
                check(cost<=3*err)
                posterior += 1
                y = spread(p,w)
                check(sum(y.values()) == 1)
                tv2 = sum(abs(y.get(i,0)-p.get(i,0)) for i in set(p)|set(y))
                curv = sum(abs(p.get(i-1,0)+p.get(i+1,0)-2*p.get(i,0))
                            for i in range(-1,n+2))
                check(tv2<=10*w*w*curv)
                cases += 1
    print(f"Rounding: {moments} affine reproductions, {cases} curvature and {posterior} posterior checks.")


def check_caps():
    # Q of a diagonal spin operator by beta integrals on the two-sphere.
    def loss(n,k,soft):
        # A hard projection or the linear taper (1-i/k)_+. Both have rank k.
        weight = [k-i if soft else 1 for i in range(k)]
        c = [w*comb(n,i) for i,w in enumerate(weight)]
        avg2 = sum(Q(sum(c[i]*c[j-i] for i in range(max(0,j-k+1),min(j+1,k))),
                     (2*n+1)*comb(2*n,j)) for j in range(2*k-1))
        value = 1-(n+1)*avg2/sum(w*w for w in weight)
        check(0<=value<=1)
        return value
    cases = 0
    for k in (1,2,4,8,16,32,64):
        for n in (k,2*k,4*k,8*k,10*k):
            sharp,soft = loss(n,k,False),loss(n,k,True)
            exact = Q((2*n-2*k+1)*comb(n,k)**2,(2*n+1)*comb(2*n,2*k))
            linear = Q(3*n-2*k+2,(n+2)*(2*k+1))-Q(2*(n-k),(n+2)*(k+1))*exact
            check(sharp==exact and soft==linear)
            if n==k*8 and k>=4:
                check(soft < sharp)
            if n == 8*k and k in (8,32,64):
                print(f"Spin n={n}, rank {k}, loss in millionths rounded down: "
                      f"sharp {sharp*10**6//1}, triangular {soft*10**6//1}.")
            cases += 1
    print(f"Spin localization: {cases} exact pairs of coherent-state integral losses.")


def test_spin_chain():
    """Exact finite Markov/spectral checks, including unequal input sizes."""
    chains = eigen = subblocks = 0
    for n in range(1,11):
        for m in range(n,14):
            N = n+1
            pi = [Q(comb(n,i),comb(m,i)) for i in range(N)]
            P = [[Q((m+1)*comb(m,i)*comb(n,j),(n+m+1)*comb(n+m,i+j))
                  for j in range(N)] for i in range(N)]
            # Swap input and output in the unnormalized A matrix.
            # The newly normalized rectangular direction has transpose
            # equal to the old one times (m+1)/(n+1).
            for i,j in product(range(N),repeat=2):
                direct = Q((n+1)*comb(m,i)*comb(n,j),(n+m+1)*comb(n+m,i+j))
                reverse = Q((m+1)*comb(n,j)*comb(m,i),(n+m+1)*comb(n+m,i+j))
                check(reverse==direct*Q(m+1,n+1)==P[i][j])
            up = [Q((i+1)*(n-i),m) for i in range(N)]
            down = [Q(i*(m+1-i),m) for i in range(N)]
            check(all(sum(row)==1 for row in P))
            check(all(pi[i]*P[i][j]==pi[j]*P[j][i] for i,j in product(range(N),repeat=2)))
            check(all(pi[i]*up[i]==pi[i+1]*down[i+1] for i in range(n)))
            chains += 1
            for j in range(N):
                f = [Q(i**j) for i in range(N)]
                expected = prod(Q(n-h,m+2+h) for h in range(j))
                rate = Q(j*(m-n+1+j),m)
                beta = [sum(x*y for x,y in zip(row,f)) for row in P]
                generator = [up[i]*(f[i]-f[(i+1)%N])+down[i]*(f[i]-f[i-1])
                             for i in range(N)]
                for seq,leading in ((beta,expected),(generator,rate)):
                    for _ in range(j):
                        seq = [v-u for u,v in zip(seq,seq[1:])]
                    check(all(x==leading*factorial(j) for x in seq),m,n,j)
                check(rate/(1+rate) <= 1-expected <= rate)
                eigen += 1
            # Weighted Green operator on every killed prefix. Eliminate
            # each tail by exact rational Schur complements on the path.
            for k in range(1,N):
                base = [[sum(1/(up[h]*pi[h]) for h in range(max(i,j),k))
                         for j in range(k)] for i in range(k)]
                resistance = 1/pi[n]
                for i in range(n-1,k-1,-1):
                    resistance = 1/(pi[i]+1/(1/(pi[i]*up[i])+resistance))
                for i,j in product(range(k),repeat=2):
                    value = base[i][j]+resistance
                    left = base[i-1][j]+resistance if i else value
                    right = base[i+1][j]+resistance if i+1<k else 0
                    weight = pi[i]*up[i] if i+1<k else 1/(1/(pi[i]*up[i])+resistance)
                    check(weight*(value-right)+pi[i]*down[i]*(value-left)==(i==j))
                subblocks += 1
    print(f"Spin kernels: {chains} reversible chains, {eigen} eigenvalue pairs, {subblocks} tail eliminations.")


def test_optics():
    """Rational gains, rank-k matrices crossing photon-number sectors.

    B_ij = sqrt(i! j!) C_ij, C a Gaussian-integer matrix of rank at most k.
    Integrate exactly by angular balance and compare with a rational
    Rayleigh lower estimate on the leading principal block.
    """
    from random import Random
    rng = Random(107239)
    tested = mixed = complex_count = 0
    for g in (Q(1,4),Q(1,2),Q(1),Q(2),Q(4)):
        s = g*g
        for k in range(1,6):
            H = [[comb(i+j,i)*(g/(1+s))**(i+j)/(1+s)
                  for j in range(k)] for i in range(k)]
            v = [Q(1)]*k
            for _ in range(12):
                v = [sum(a*b for a,b in zip(row,v)) for row in H]
            lower = sum(v[i]*H[i][j]*v[j] for i,j in product(range(k),repeat=2))/sum(x*x for x in v)
            size = 6
            moments = [[Q(factorial(i+j))*g**i/(1+s)**(i+j+1)
                        for j in range(size)] for i in range(size)]
            for rep in range(48):
                u = [[rng.randrange(-2,3) for _ in range(k)] for _ in range(size)]
                w = [[rng.randrange(-2,3) for _ in range(size)] for _ in range(k)]
                real = multiply(u,w)
                if rep == 0:
                    real = [[1]*size for _ in range(size)]
                if rep>=32:
                    ui = [[rng.randrange(-2,3) for _ in range(k)] for _ in range(size)]
                    wi = [[rng.randrange(-2,3) for _ in range(size)] for _ in range(k)]
                    cross = multiply(ui,wi)
                    first,second = multiply(ui,w),multiply(u,wi)
                    C = [[(real[i][j]-cross[i][j],first[i][j]+second[i][j])
                          for j in range(size)] for i in range(size)]
                    check(any(b for row in C for a,b in row))
                    complex_count += 1
                else:
                    C = [[(a,0) for a in row] for row in real]
                amps = [(i,j,*C[i][j]) for i,j in product(range(size),repeat=2) if C[i][j]!=(0,0)]
                sectors = {}
                for i,j,a,b in amps:
                    sectors.setdefault(i-j,[]).append((i,j,a,b))
                norm = sum((a*a+b*b)*factorial(i)*factorial(j) for i,j,a,b in amps)
                value = sum((a*c+b*d)*moments[i][l]*g**h for block in sectors.values()
                            for i,j,a,b in block for h,l,c,d in block)
                imag = sum((b*c-a*d)*moments[i][l]*g**h for block in sectors.values()
                           for i,j,a,b in block for h,l,c,d in block)
                check(imag==0)
                check(0<=value<=lower*norm and norm>0)
                tested += 1
                mixed += int(len(sectors)>1)
            # Direct diagonal seed consistency with the same integral.
            check(sum(v[i]*v[j]*moments[i][j]*g**j/(factorial(i)*factorial(j))
                      for i,j in product(range(k),repeat=2)) == lower*sum(x*x for x in v))
    print(f"Optical rank test: {tested} exact integrals including {mixed} with multiple number differences and {complex_count} complex products.")


def optical_enclosure(k, steps):
    """Integer Collatz-Wielandt bounds with independent final quotients."""
    den = 2**(2*k-1)
    G = [[comb(i+j,i) << (2*k-2-i-j) for j in range(k)] for i in range(k)]
    v = [2**128]*k
    for _ in range(steps):
        w = [sum(a*b for a,b in zip(v,row)) for row in G]
        v = [max(1,(a << 128)//max(w)) for a in w]
    quotient = [Q(sum(a*b for a,b in zip(v,row)),den*v[i]) for i,row in enumerate(G)]
    return min(quotient),max(quotient)


def optical_table():
    for k in (2,4,8,16,32,64):
        lo,hi = optical_enclosure(k,10*k)
        check(0<lo<=hi<1 and hi-lo<Q(1,10**10))
        a,b = (k*(1-hi)*10**6)//1, (k*(1-lo)*10**6)//1
        check(a==b)
        print(f"Optical k={k}: k times optimum loss in millionths rounded down {a}.")


def certificate_k2():
    """Primal and dual witnesses. Neither optimizer nor interval packages needed.

    k=2, eta=2, lambda=1. All decimal integers share denominator 10^54.
    The second list is the mass of each ring *after* damping by exp(-t).
    Success as a fraction is bracketed at 22 places after the point.
    """
    from math import isqrt
    scale = 10**54
    radii = [
        279859144827468427473968481247895470376190451733946062,
        1743595401995544466640833104661616660278738125335394726,
        3889508468038201121503772380160775600383955022306478358,
        8158905739546744330617653268483295697984610746179367694,
        21888340067561283592411824458304485701705555300289986498
    ]
    damped = [
        569660462067616984902543307930068421234145543562605598,
        35440083884904167232880499146422606502610252421453209,
        556907167968561743205294135007786670847467721534106,
        115464667768481913210655239697511901392904050803,
        108239326460072692399379420019252592
    ]
    prices = {
        0: 339789706719614554860574431288284910427422150723611095,
        1: 2751958789241531341116985155276765151582056490026507787,
        2: 692939260259145897920311373702061774216550706141934520,
        6: 4451389138661792716494851534882962226356838673091477339,
        8: 45071443898029679641035607075752497333719205680207048,
        9: 4611444170973172998793958754927086285620725453786748867,
        18: 15342157277137692471965013892243727897159619282473541962,
        47: 7538172931409269034706982752466735671424380409341898650718,
        80: 20*scale
    }
    lo = Q(9838990923299458470338,10**22)
    hi = Q(9838990923299458470339,10**22)
    # At t=|alpha|^2, q_n(t)=exp(-t) t^n/n! (1-b+b(n-t)^2/t).
    # All five t are positive and <22. Test both endpoints for b.
    root = isqrt(5*scale*scale)
    ends = [5*scale-root-1,5*scale-root]
    den = 10*scale
    check(root**2<=5*scale**2<(root+1)**2)
    check(len(radii)==len(damped)==5 and all(0<t<22*scale for t in radii))
    check(all(w>0 for w in damped))
    # Integer powers for the two affine endpoint inequalities.
    # After clearing t only n=0 needs a separate expression.
    for B in ends:
        for n in range(65):
            if n==0:
                value = sum(w*((den-B)*scale+B*t) for t,w in zip(radii,damped))
                bound = den*scale**2
            else:
                value = sum(w*t**(n-1)*((den-B)*t*scale+B*(n*scale-t)**2)
                            for t,w in zip(radii,damped))
                bound = den*scale**(n+2)*factorial(n)
            check(10**24*2**(n+1)*value < (10**24-1)*bound,n)
    ratio = Q(44,65)*Q(43,42)**2
    check(ratio<1 and ratio**(256-64)/(1-ratio)<Q(1,10**24))
    # Positive Taylor truncation of exp(t) gives a lower bound on success.
    mass = 0
    for t,w in zip(radii,damped):
        value = 1
        for n in range(127,0,-1):
            value = 1+Q(t,scale*n)*value
        mass += Q(w,scale)*value
    check(mass>lo)
    # Dual prices are 0 on unlisted levels 0..80, 1 on all higher levels.
    y = [prices.get(i,0) for i in range(81)]
    check(min(y)>=0)
    cost = sum(Q(x,scale*2**(n+1)) for n,x in enumerate(y))+Q(1,2**81)
    check(cost<hi)
    # For each b endpoint map t=x/(1-x), clear (1-x)^81, and express
    # the price surplus without exp(-t) in the Bernstein basis.
    # All coefficients carry the same positive overall factor.
    def g(n):
        return y[n]-scale if 0<=n<=80 else 0
    counts = []
    for B in ends:
        coeff = [factorial(81-i)*((den-(2*i+1)*B)*g(i)
                 + B*i*g(i-1) + B*(i+1)*g(i+1)) for i in range(82)]
        stack = [(coeff,0)]
        leaves = depth = 0
        while stack:
            row,d = stack.pop()
            if min(row)>0:
                leaves += 1
                depth = max(depth,d)
                continue
            check(d<65 and row[0]>0 and row[-1]>0, d)
            # Exact de Casteljau halving. Multiply both child polygons
            # by 2^81 so the entire verification can use integers.
            left,right = [],[]
            while row:
                left.append(row[0] << (len(row)-1))
                right.append(row[-1] << (len(row)-1))
                row = [a+b for a,b in zip(row,row[1:])]
            stack.extend([(left,d+1),(right[::-1],d+1)])
        counts.append((leaves,depth))
    print(f"Optical success: 5 rings of 256 phases, 130 inequalities plus tails, dual subdivisions {counts}.")
    print("At k=2, eta=2, lambda=1, optimal conditional fidelity permits success strictly "
          "between 0.9838990923299458470338 and 0.9838990923299458470339.")
    independent_bound(radii,damped,prices,scale)


def independent_bound(r,w,pr,S):
    """Repeat the same bracket over Q(sqrt(5)) by a direct Taylor test.

    The integer witness is shared, but the photon sums, radical comparisons,
    polynomial construction, subdivision criterion and tail cutoffs differ.
    """
    F = Q
    p = pr
    def sign(x,y): # exact sign x+y*sqrt(5)
        if x>=0 and y>=0: return 1 if x or y else 0
        if y>0:return 1 if 5*y*y>x*x else -1
        if x<0:return -1
        return 1 if x*x>5*y*y else -1
    lo=F('0.9838990923299458470338');hi=lo+F(1,10**22)
    cost=sum(F(v,S*2**(j+1)) for j,v in p.items())+F(1,2**81)
    check(min(p.values())>0 and cost<hi)
    # Square of each Fock coefficient computed from D(z)|1> = (a*-conj z) |z>.
    # Local integer moments for 2**(j+1) times the mixture.
    R=[F(x,S) for x in r];W=[F(y,S) for y in w]; M=[sum(v*t**j for v,t in zip(W,R)) for j in range(140)]
    M.append(F(0))  # negative-index term vanishes at j=0
    for j in range(139):
        zero=M[j];one=M[j+1]-2*j*M[j]+j*j*M[j-1]
        d=(1-F(1,10**24))*F(10*factorial(j),2**(j+1))
        check(sign(d-5*(zero+one),one-zero)==1)
    # Past j=138 each ratio <= 1/3 and the first tail after j=255 has mass < 10^-24.
    check(max(R)<22 and F(44,139)*(1+F(1,116))**2<F(1,3))
    check(F(3,2)*F(1,3)**(256-138)<F(1,10**24))
    mass=sum(M[i]/factorial(i) for i in range(139))
    check(lo<mass<cost)
    # Q[sqrt5] polynomial derived by subtracting each q_n, over a common denominator.
    a=[0]*82;b=[0]*82
    for j in range(81):
        c=(p.get(j,0)-S)*factorial(80)//factorial(j)
        a[j]+=5*c;b[j]+=c
        for h,f in ((j+1,1),(j,-2*j),(j-1,j*j)):
            a[h]+=5*f*c;b[h]-=f*c
    def shift(v,t):
        v=v[:]
        for i in range(len(v)-1):
            for j in range(len(v)-2,i-1,-1):
                v[j]+=v[j+1]*t
        return v
    T=256
    check(all(sign(x,y)>0 for x,y in zip(shift(a,T),shift(b,T))))
    # Interval Taylor centered at T/2. Bound all terms of degree >=1 by their absolute sum.
    # Each child substitutes u=(v+/-1)/2 in the parent's polynomial.
    V=[(T//2)**i for i in range(82)]
    A=shift([x*v for x,v in zip(a,V)],1);B=shift([x*v for x,v in zip(b,V)],1)
    def child(v,t):
        return shift([x<<(81-i) for i,x in enumerate(v)],t)
    stack=[(A,B,0)];n=count=0
    while stack:
        a,b,d=stack.pop();n+=1
        x,y=a[0],b[0]
        for e,f in zip(a[1:],b[1:]):
            z=sign(e,f);x-=e*z;y-=f*z
        if sign(x,y)>0:
            count=max(d,count)
            continue
        check(sign(a[0],b[0])>0 and d<64)
        for t in (1,-1):
            stack.append((child(a,t),child(b,t),d+1))
    print(f"Independent success bound: 139 levels, quadratic field signs, {n} Taylor cells, depth {count}.")


def probe_ordered_splits():
    """Minimize the ratio directly for small nonsymmetric 2 by 2 matrices.

    Squared input list (1,x), split (1,y) (1,x/y), x<=y<=1.
    The minimum numerator is a+d*x + min_y(c*y+b*x/y).
    Check the value and equality case using rational signs only.
    """
    def le_root(A,B,z):
        # A+B sqrt(z)<=0 when B nonnegative
        return A<=0 and B*B*z<=A*A
    n = eq = interior = 0
    for a,b,c,d in product(range(1,9),repeat=4):
        if not (a>max(b,c) and a+b>c+d and a+c>b+d and b!=c):
            continue
        disc = (a-d)**2+4*b*c
        for t in range(25):
            x = Q(t,24)
            # Interior critical point y=sqrt(b*x/c), else use an endpoint.
            if t==0:
                u,v = a,0
            elif b*x>=c:
                u,v = a+d*x+c+b*x,0
            elif b<=c*x:
                u,v = a+d*x+c*x+b,0
            else:
                u,v = a+d*x,4*b*c*x
                interior += 1
            # 2*(u+sqrt(v)) <= (1+x)*(a+d+sqrt(disc)).
            h = 2*u-(1+x)*(a+d)
            if h<0 and h*h>=4*v:
                equality = False
            else:
                A = h*h+4*v-(1+x)**2*disc
                if h>=0:
                    check(le_root(A,4*h,v))
                else:
                    check(A<=0 or A*A<=16*h*h*v)
                equality = A*A==16*h*h*v and A*h<=0
            # Perron product b1^2/b0^2 = (rho-a)/(rho-d).
            check(equality == ((1-x)**2*disc==(1+x)**2*(a-d)**2 and a>=d))
            eq += int(equality)
            n += 1
    check(n and eq and interior)
    print(f"Ordered splits: {n} rational cases, {interior} interior minima, {eq} exact Perron equalities.")


def laguerre_checks():
    """Exact Laguerre form and a discriminant test for two optical seeds."""
    def lag(n):
        return [Q((-1)**j*comb(n,j),factorial(j)) for j in range(n+1)]
    def integ(i,j,p,s):
        return sum(a*b*Q(factorial(r+l+p),s**(r+l+p+1))
                   for r,a in enumerate(lag(i)) for l,b in enumerate(lag(j)))
    for i,j in product(range(12),repeat=2):
        check(integ(i,j,0,1)==(i==j))
        check(integ(i,j,0,2)==Q(comb(i+j,i),2**(i+j+1)))
        check(integ(i,j,1,1)==(2*i+1 if i==j else -max(i,j) if abs(i-j)==1 else 0))
    # For rank 3 and w=sqrt(s)/(1+s), let b_i=w^i v_i.
    # The Perron system becomes rational in r=w^2.
    for s,real in ((Q(1),True),(Q(1,10),False)):
        r = s/(1+s)**2
        A = [[comb(i+j,i)*r**j for j in range(3)] for i in range(3)]
        v = [Q(1)]*3
        def step(u):
            return [sum(a*b for a,b in zip(row,u)) for row in A]
        for _ in range(14):
            v = step(v)
        q = [a/b for a,b in zip(step(v),v)]
        lo,hi = min(q),max(q)
        # Normalize v0=1 and solve the last two equations.
        # v1=(lambda-3*r^2)/det, v2=(lambda+r)/det.
        def det(x):
            return (x-2*r)*(x-6*r*r)-9*r**3
        check(lo>max(2*r,6*r*r) and det(lo)>0)
        lower = [1,r*((lo-3*r*r)/det(hi))**2,r*r*((lo+r)/det(hi))**2]
        upper = [1,r*((hi-3*r*r)/det(lo))**2,r*r*((hi+r)/det(lo))**2]
        # Q(x) is proportional to sum(p)-(p1+2p2)x+p2 x^2/2.
        if real:
            check((lower[1]+2*lower[2])**2>2*upper[2]*sum(upper))
        else:
            check((upper[1]+2*upper[2])**2<2*lower[2]*sum(lower))
    print("Laguerre: 432 exact integrals; rank-three optical zeros real at s=1 and nonreal at s=1/10.")

def deterministic_witness():
    """Lower, not upper, bound on the best deterministic fidelity.

    k=2, eta=2, lambda=1. The five-ring mixture is used for right
    marginal correction, not the fixed-ceiling success witness.
    """
    from math import isqrt
    t = [Q(x,10**6) for x in (157083,941451,2534567,5305502,11762134)]
    p = [Q(x,10**8) for x in (51841584,37404505,10044553,698448,3379)]
    total = sum(p)
    s = 10**20
    a = isqrt(5*s*s)
    check(a*a<5*s*s<(a+1)**2)
    b = [Q(5*s-a-i,10*s) for i in [1,0]]
    v = [Q(0)]*55
    for radius,mass in zip(t,p):
        u = Q(1)
        # Odd Taylor degree 99 gives a global lower bound on exp(-radius).
        for j in range(99,0,-1):
            u = 1-u*radius/j
        check(u>0)
        factor = u*mass
        for j in range(len(v)):
            v[j] += factor*min(1-y+y*(j-radius)**2/radius for y in b)
            factor *= radius/(j+1)
    affinity = sum(Q(isqrt((s*s*x.numerator)//(x.denominator*2**(j+1))),s)
                   for j,x in enumerate(v))
    fidelity = Q(3*s+a,8*s)*affinity**2/total
    check(0<sum(v)<=total and fidelity>Q(6544617,10**7))
    print("Deterministic k=2: 55 photon terms on five corrected rings certify fidelity above 0.6544617.")

def main():
    check_characters()
    check_cartan()
    check_adjoint()
    check_counts()
    check_caps()
    test_spin_chain()
    test_optics()
    optical_table()
    certificate_k2()
    probe_ordered_splits()
    laguerre_checks()
    deterministic_witness()


if __name__ == '__main__':
    main()
