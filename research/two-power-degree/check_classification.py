"""Finite checks for the classification notes. No oracle or infinite claim is tested."""
from itertools import product, combinations
from math import factorial, isqrt

def polynomial_packets():
    count=0
    for degree in range(2,8):
        C=factorial(degree)
        # t^d + u t^(d-1) + v t^(d-2), translated by n.
        for u,v in product(range(-4,5),repeat=2):
            kappa=2*C*v*factorial(degree-2)-(u*factorial(degree-1))**2
            for n in (0,1,7,231,10**20):
                X=C*n+u*factorial(degree-1)
                Y=C*n*n//2+u*factorial(degree-1)*n+v*factorial(degree-2)
                assert 2*C*Y-X*X==kappa
                count+=1
    return count

def ray_filter():
    # F(n)=3^n+n*2^n. The top-base channel by itself accepts a false ray.
    # States (3^n, 2^n, (n+offset)*2^n), with scale 2 impostors as well.
    def state(n,c,d):return c*3**n,2**n,(n+d)*2**n
    def signature(v):return (v[0]%(3**20-1),)+tuple(x%5 for x in v)
    good={signature(state(n,1,0)) for n in range(20)}
    checks=0
    for c,d in product([1,2],range(5)):
        for n in range(500):
            v=state(n,c,d)
            assert (signature(v) in good)==(c==1 and d==0)
            checks+=1
    return checks

def square_crt():
    tests=0
    for a in range(2,151):
        for b in range(1,2*a*a):
            assert (b%a==0 and (b-1)%(a+1)==0)==(b==a*a)
            tests+=1
    return tests

def traces():
    # Exact integer arithmetic, (a,b) means a+b sqrt(5).
    def mul(x,y):
        a,b=x;c,d=y
        return (a*c+5*b*d,a*d+b*c)
    def sub(x,y):
        return x[0]-y[0],x[1]-y[1]
    def scale(u,x):
        return u*x[0],u*x[1]
    def sign(x):
        a,b=x
        if not b:return (a>0)-(a<0)
        if b<0:return -sign((-a,-b))
        return 1 if a>=0 or a*a<5*b*b else -1
    def floor(x,d):
        a,b=x
        h=isqrt(5*b*b)
        return (a+(h if b>=0 else -h-1))//d
    def nearest(u,v):
        # v=C^a-1 is positive, of negative norm.
        a,b=v
        norm=a*a-5*b*b
        x=mul(u,(a,-b))
        if norm<0:x=scale(-1,x);norm=-norm
        return floor((2*x[0]+norm,2*x[1]),2*norm)
    def small(x,tol):
        return sign(sub(tol,x))>0 and sign(sub((-tol[0],-tol[1]),x))<0
    powers=[(1,0)]
    C=(9,4)
    for _ in range(1010):powers.append(mul(powers[-1],C))
    for j in range(1,1000):
        x=powers[j]
        assert x[0]**2-5*x[1]**2==1
        assert nearest(x,(1,0))==2*x[0]
    count=0
    one_fooled=0
    for a in range(8,31):
        v=sub(powers[a],powers[0])
        for b in range(2*a,31*a+1):
            flags=[]
            for i in [0,1]:
                u=sub(powers[b+i],powers[a+i])
                r=nearest(u,v)-a
                assert r>=0
                residual=sub(sub(scale(r+a,v),u),(-a,0))
                # Normalized moving-reading error at e=0. Multiples
                # must have a 10-fold margin and bad pairs fail with slack.
                flags.append(small(scale(10000,residual),v))
                if b%a==0:assert small(scale(100000,residual),v)
            assert all(flags)==(b%a==0),(a,b,flags)
            one_fooled+=int(flags[0] and not flags[1])
            count+=1
    assert one_fooled>0
    return count,one_fooled

def clocks():
    # Verify normalized sums pin the digit offsets, and test the padding path.
    tr=[2,18]
    for _ in range(100):tr.append(18*tr[-1]-tr[-2])
    count=0
    for x in range(1,13):
        for offsets in combinations(range(1,x),2):
            J=5
            D=J*(x+1)
            digits=[D,D+offsets[0],D+offsets[1],D+x]
            n=sum(tr[d] for d in digits)
            assert tr[D]>20*(tr[x+3]+D)
            assert n+J*(x+1)==n+D
            assert all(n+d==n+(d-D)+D for d in digits)
            count+=1
    return count

def thin():
    # Exact signs using z^n = (3+4i)^n, no rounding of cosines.
    x,y,five=1,0,1
    last=-1
    hits=[]
    for n in range(1,4001):
        x,y=3*x-4*y,4*x+3*y
        five*=5
        v=five+2*n*(x-five)
        if v>=0:
            hits.append(n)
            if n>100:assert v>last
            last=v
    assert len(hits)>=2
    return len(hits),hits[:8],hits[-3:]

def time_colours():
    # On a complete tail period the index-to-output map mod 5^k is a
    # permutation. Check a second period for consistency, also for c=-3.
    count = 0
    for k in range(1,9):
        m = 5**k
        a,b,v = 2,6,1
        table = [-1]*m
        for n in range(k+2*m):
            if n >= k:
                z = ((1-2*n)*v + n*a) % m
                assert z == ((-3-2*n)*v+n*a) % m
                if n < k+m:
                    assert table[z] == -1
                    table[z] = n % m
                else:
                    assert table[z] == n % m
            a,b,v = b,(6*b-25*a)%m,(5*v)%m
        assert min(table) == 0
        count += m
    return count

def digit_window():
    # Enclose alpha=atan(1/2)/pi by rational alternating sums.
    from fractions import Fraction
    def atan_bounds(d):
        partial = sum(Fraction((-1)**i,(2*i+1)*d**(2*i+1)) for i in range(36))
        return partial, partial+Fraction(1,73*d**73)
    l,u=atan_bounds(2)
    a,b=atan_bounds(3)
    # atan(1/2)+atan(1/3)=pi/4.
    lo,hi=l/(4*(u+b)),u/(4*(l+a))
    q,coeff=[],[]
    prev,cur=0,1
    while not q or len(q)<3 or q[-3]<=8192:
        assert int(1/lo)==int(1/hi)
        t=int(1/lo)
        q.append(cur)
        coeff.append(t)
        prev,cur=cur,t*cur+prev
        lo,hi=1/hi-t,1/lo-t
    x,y,five=1,0,1
    hits=forced=excluded=0
    for n in range(1,8193):
        x,y,five=3*x-4*y,4*x+3*y,5*five
        hit=five+2*n*(x-five)>=0
        hits+=hit
        rem=n
        digits=[0]*len(q)
        for i in reversed(range(len(q))):
            digits[i],rem=divmod(rem,q[i])
        assert rem==0 and digits[0]<coeff[0]
        for i in range(1,len(q)):
            assert digits[i] <= coeff[i]
            assert digits[i] < coeff[i] or digits[i-1] == 0
        j=next(i for i,d in enumerate(digits) if d)
        # 2*pi < 7, so this is slightly stronger than the sufficient test.
        if q[j]**2 >= 49*n:
            forced+=1
            assert hit
        if q[j+2]**2 <= 4*n:
            excluded+=1
            assert not hit
    return hits,forced,excluded,8192-forced-excluded

def collision():
    # Build two CRT time classes with equal values at prime powers.
    # This tests the modular step, not irrational rotation in progressions.
    from math import prod
    primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
    special={2,3,7,13,17}
    K=7
    def val(n,m):
        x,y,a,b=1,0,3,4
        k=n
        while k:
            if k%2:
                x,y=(x*a-y*b)%m,(x*b+y*a)%m
            a,b=(a*a-b*b)%m,(2*a*b)%m
            k//=2
        return (pow(5,n,m)*(1-2*n)+2*n*x)%m
    d,n,t=1,0,0
    for p in primes:
        mod=p**K
        def extend(r,k):
            return r+d*((k-r)*pow(d,-1,mod)%mod)
        if p in special or p==5:
            n,t=extend(n,1),extend(t,int(p==5))
        else:
            x,y=next((x,y) for x in range(p) for y in range(p)
                     if (x or y) and val(extend(n,x),p)==val(extend(t,y),p))
            for j in range(1,K):
                x,y=next((u,v) for f in range(p)
                         for u,v in [(x+f*p**j,y),(x,y+f*p**j)]
                         if val(extend(n,u),p**(j+1))==val(extend(t,v),p**(j+1)))
            n,t=extend(n,x),extend(t,y)
        d*=mod
        assert val(n+d,d)==val(t+d,d)
    assert d==prod(primes)**K
    assert (n-t)%prod(special)==1
    assert val(n+7*d,d)==val(t+11*d,d)
    return len(primes),K,len(str(d))

def marker():
    # A finite prefix 1,...,1,100,1,... for which q_j=6765 has
    # valuation one at five. All continuations in the final cylinder
    # work for this finite check. Use only rational inequalities.
    p0,p,q0,q=1,0,0,1
    for _ in range(19):
        p0,p,q0,q=p,p+p0,q,q+q0
    assert q==6765 and q%5==0 and q%25
    step=q
    for a in [100]+[1]*40:
        p0,p,q0,q=p,a*p+p0,q,a*q+q0
    # Error of endpoint approximation p/q < 1/q^2.
    start=step*step//3
    def dist(n):
        d=(n*p)%q
        return min(d,q-d)*q
    den=q*q
    n0=next(n for n in range(start,start+102*step)
            if (dist(n)+n)*step*100<=den)
    for n in range(n0,n0+20*step+1):
        gap=dist(n)
        if (n-n0)%step==0:
            assert 49*n*(gap+n)**2 < den**2
        else:
            assert gap>n and 16*n*(gap-n)**2 > den**2
    return n0,step,21,20*(step-1)

def gaussian_frames():
    # Test the exact comparison 2 V_t / 3 < M_u < 3 V_t / 2 on
    # every slot of the proposed frame, using Gaussian integer powers.
    def mul(z,w):
        a,b=z;c,d=w
        return (a*c-b*d,a*d+b*c)
    def power(k):
        x=(2,1)
        out=(1,0)
        while k:
            if k%2:out=mul(out,x)
            x=mul(x,x);k//=2
        return out
    def norm(z):
        return max(map(abs,z))
    count=0
    for k in range(6,15):
        a=isqrt(5**k)
        if a*a<5**k:a+=1
        z=power(a)
        seq=[z]
        for j in range(2*k+1):seq.append(mul(seq[-1],(2,1)))
        for j in range(k+1):
            t=a+j
            V=t*norm(seq[j])
            hits=[u for u in (j+k-1,j+k,j+k+1) if 2*V<3*norm(seq[u]) and 2*norm(seq[u])<3*V]
            assert hits==[j+k],(k,j,hits)
            count+=1
    return count

def forbidden_table():
    from bisect import bisect_right
    # Arbitrary nonmonotone widths. A cap based only on the last width
    # would fail. Check the maximum construction for all admissible L,P.
    lengths=[0]+[j*j+3 for j in range(1,56)]
    width=lambda l: l+((l*37+11)%271)
    H=[0]+[2+max(map(width,range(lengths[1],b+1))) for b in lengths[1:]]
    checks=0
    for l in range(lengths[1],lengths[-1]):
        j=bisect_right(lengths,l)-1
        for p in range(j+1,len(lengths)):
            assert l<lengths[p] and H[p]>width(l)+1
            checks+=1
    return checks

def engine():
    import sys
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from classify import classify,dependent,extract,eval_branch
    def example(f,*roots):
        p=[1]
        for r in roots:
            p=[a-r*b for a,b in zip([0]+p,p+[0])]
        return dict(initial=[f(n) for n in range(len(roots))],coefficients=[-x for x in p[:-1]])
    plain=example(lambda n:2**n,2)
    other=example(lambda n:3**n,3)
    even=example(lambda n:2*n,1,1)
    odd=example(lambda n:2*n+1,1,1)
    weight=example(lambda n:n*2**n,2,2)
    clock=example(lambda n:2**n+n,1,1,2)
    squares=example(lambda n:n*n,1,1,1)
    def single(item):return [[item]]
    cases=[
        (single(plain),'decidable'),(single(clock),'decidable'),
        (single(weight),'two jumps'),(single(squares),'true arithmetic'),
        (single(example(lambda n:2**n+3**n,2,3)),'one jump'),
        (single(example(lambda n:2**n+4**n,2,4)),'decidable'),
        (single(example(lambda n:n*2**n+3**n,2,2,3)),'two jumps'),
        (single(example(lambda n:n*2**n+n,2,2,1,1)),'true arithmetic'),
        (single(example(lambda n:-(n+1)*2**n,2,2)),'decidable'),
        (single(example(lambda n:n*(-2)**n,-2,-2)),'two jumps'),
        (single(example(lambda n:2**n,2,2,3,1,1)),'decidable'),
        (single(dict(initial=[1,5],coefficients=[0,0])),'decidable'),
        (single(dict(initial=[1,0],coefficients=[2,0])),'decidable'),
        (single(dict(initial=[1,1],coefficients=[1,1])),'outside integer-power scope'),
        (single(dict(initial=[2,4,0,0],coefficients=[-25,40,-26,8])),'outside integer-power scope'),
        (single(dict(initial=[1,1,1,1],coefficients=[-4,0,4,0])),'decidable'),
        (single(dict(initial=[1,1,3,3],coefficients=[-4,0,4,0])),'two jumps'),
        ([[clock,weight]],'true arithmetic'),([[even,weight]],'decidable'),
        ([[even],[weight]],'two jumps'),([[odd,weight]],'two jumps'),
        ([[clock],[other]],'true arithmetic'),([[squares,even]],'true arithmetic'),
        ([[even,odd,squares,weight,clock,other]],'decidable'),
        ([[even,odd,squares],[plain,other]],'one jump'),
        (single(dict(initial=[0,0,1],coefficients=[1,0,0])),'decidable'),
        (single(dict(initial=[0],coefficients=[0])),'decidable')]
    # Additional interlaced n and n*2^n as a single predicate, and a real transient.
    def inter(n):return n//2 if n%2==0 else (n//2)*2**(n//2)
    # (X^2-1)^2 (X^2-2)^2
    cases.append((single(dict(initial=[inter(i) for i in range(8)],
                              coefficients=[-4,0,12,0,-13,0,6,0])),'decidable'))
    for data,expected in cases:
        got=classify(data)
        assert got['case']==expected,(data,got,expected)
    pairs=0
    for a,b in product(range(2,11),repeat=2):
        for d in range(4):
            seq=example(lambda n:n**d*a**n+b**n,*([a]*(d+1)+[b]))
            answer='two jumps' if d else ('decidable' if dependent(a,b) else 'one jump')
            assert classify(single(seq))['case']==answer,(a,b,d)
            branch=extract(seq)[0][0]
            assert all(eval_branch(branch,n)==(n+d+2)**d*a**(n+d+2)+b**(n+d+2) for n in (0,10))
            pairs+=1
    return len(cases),pairs

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    for test in (polynomial_packets,ray_filter,square_crt,traces,clocks,thin,time_colours,digit_window,collision,marker,engine,gaussian_frames,forbidden_table):
        print(test.__name__,test())
