"""Exact finite diagnostics for Golden.md. No floating point or external packages."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt

# An integer pair (b,c) represents b+c*phi. Multiplication uses phi^2=1+phi.
Z, ONE, PHI, ROOT, BETA, GAMMA = (0,0), (1,0), (0,1), (-1,2), (2,1), (3,-1)

def add(x,y): return x[0]+y[0],x[1]+y[1]
def sub(x,y): return x[0]-y[0],x[1]-y[1]
def scale(x,s): return s*x[0],s*x[1]
def conj(x): return x[0]+x[1],-x[1]
def mul(x,y):
    b,c=x
    d,e=y
    return b*d+c*e,b*e+c*d+c*e
def norm(x): return x[0]**2+x[0]*x[1]-x[1]**2
def nonnegative(x):
    b,c=x
    u=2*b+c
    return (u>=0 or 5*c*c>=u*u) if c>=0 else (u>=0 and u*u>=5*c*c)
def absolute(x): return x if nonnegative(x) else scale(x,-1)
def maximum(x,y): return x if nonnegative(sub(x,y)) else y
def leq(x,y): return nonnegative(sub(y,x))
def nearest(x):
    # Round (2b+c+c*sqrt(5))/2 by a strict integer bracket for the radical.
    b,c=x
    q=isqrt(5*c*c)
    return (2*b+c+1+(q if c>=0 else -q-1))//2
@lru_cache(None)
def power(x,n):
    if n<0:
        assert norm(x) in (1,-1)
        return power(scale(conj(x),norm(x)),-n)
    if n==0:return ONE
    h=power(x,n//2)
    return mul(mul(h,h),x) if n%2 else mul(h,h)
def phi(p):return power(PHI,p)
def sum_ring(xs):
    a=Z
    for x in xs:a=add(a,x)
    return a
def key(x,d):
    y=mul(x,conj(d))
    h=abs(norm(d))
    return y[0]%h,y[1]%h
def expansion(n):
    s=(5**n,0)
    out=set()
    for p in range(4*n+1,-4*n-5,-1):
        if leq(phi(p),s):
            out.add(p)
            s=sub(s,phi(p))
        if s==Z:break
    assert s==Z and not any(p+1 in out for p in out)
    assert sum_ring(phi(p) for p in out)==(5**n,0)
    return out
def window(d,p,r):return tuple(int(i in d) for i in range(p-r,p+r+1))
def upper(d,p):return sum_ring(phi(i-p) for i in d if i>=p)

def centers(rows,N):
    assert mul(BETA,GAMMA)==(5,0) and mul(ROOT,PHI)==BETA
    lifts=0
    bytime={}
    for n in range(1,N+1):
        k=2*n-1
        T=scale(phi(-k),5**n)
        assert T==mul(ROOT,power(GAMMA,k))
        X=power(BETA,k)
        Y=mul(X,BETA)
        assert conj(T)==scale(mul(ROOT,X),-1)
        U=upper(rows[n],k)
        R=sub(T,U)
        a,b=nearest(X),nearest(Y)
        assert leq(scale(absolute(sub(X,(a,0))),2),ONE)
        assert leq(scale(absolute(sub(Y,(b,0))),2),ONE)
        mu=sub((b,0),scale(BETA,a))
        assert mul(GAMMA,mu)==sub((5*(b-a),0),scale(BETA,b))
        correction=sub(mu,sub(U,T))
        assert leq(absolute(correction),(5,0)) and leq(absolute(conj(correction)),(5,0))
        v=scale(conj(U),-1)
        assert nonnegative(R)
        if k in rows[n]:
            assert leq(R,phi(-1)) and leq(scale(PHI,-1),v) and leq(v,scale(phi(-1),-1))
        else:
            assert leq(R,ONE) and leq(scale(phi(-1),-1),v) and leq(v,ONE)
        bytime[k]=(a,b,U,T,mu,correction)
    for q in range(2,19):
        # Independent construction of the two quotients using A^q-I and gamma^q-1.
        a,b,c,d=1,0,0,1
        for _ in range(q):a,b,c,d=c,d,-5*a+5*c,-5*b+5*d
        a-=1;d-=1
        det=a*d-b*c
        modulus=sub(power(GAMMA,q),ONE)
        assert det==norm(modulus)
        phase={}
        for k,(i,j,U,T,mu,correction) in bytime.items():
            phase.setdefault(k%(2*q),key(T,modulus))
            assert phase[k%(2*q)]==key(T,modulus)
            num=mul(mu,conj(modulus))
            u,w=d*i-b*j,a*j-c*i
            assert num==sub((w,0),scale(BETA,u))
            assert key(mu,modulus)==key(add(sub(U,T),correction),modulus)
            lifts+=1
    print('odd times',N,'lift comparisons',lifts)
    for r in (2,4,6,8,12,16):
        hist=Counter(window(rows[n],2*n-1,r) for n in range(1,N+1))
        total,step=2,3
        for _ in range(2*r):total,step=step,total+step
        print('radius',r,'seen',len(hist),'admissible',total,
              'unordered pairs',sum(t*(t-1)//2 for t in hist.values()))

def band(rows,N):
    for M in (32,64,128,256):
        sites=[(n,p) for n in range(M,2*M) for p in range(2*n-M//2,2*n+M//2)]
        answers=[]
        for shift in (None,(0,1),(1,2),(M//2,M),(0,-M//2)):
            if shift is None: count=sum(p in rows[n] for n,p in sites)
            else:
                dn,dp=shift
                assert 2*M-1+dn<=N
                count=sum((p in rows[n])!=(p+dp in rows[n+dn]) for n,p in sites)
            answers.append(count)
        print('band',M,len(sites),'ones, horizontal, diagonal, long diagonal, left',*answers)

def triangles(rows,M):
    # Test the triangle records witnessed by high parts on a finite subarray.
    # This need not find every small-distance point (other carries can occur).
    for shift in (None,(1,2),(0,-4),(9,18),(-1,-2)):
        if shift is not None:
            dn,dp=shift
            B=max(0,-dn)
            coeff=sub((5**B,0),scale(phi(-dp),5**(dn+B)))
        else:B,coeff=0,ONE
        records=set()
        seen=0
        for n in range(12,M+1):
            # Maintain P by shifting the cutoff by one place.
            p=n
            U=upper(rows[n],p)
            T=scale(phi(-p),5**n)
            if shift is not None:
                U=sub(U,upper(rows[n+dn],p+dp))
                T=sub(T,scale(phi(-p-dp),5**(n+dn)))
            for p in range(n,3*n):
                e=absolute(sub(T,U))
                ep=absolute(conj(U))
                if leq(scale(e,16),ONE) and leq(scale(ep,16),ONE):
                    seen+=1
                    # xi=u/5^v. Work with the least nonnegative denominator.
                    v=n
                    u=mul(U,phi(p))
                    while v and u[0]%5==u[1]%5==0:
                        v-=1
                        u=u[0]//5,u[1]//5
                    assert scale(mul(u,phi(-p)),5**(n-v))==U
                    # At the site, abs(b-xi)*phi^(-x)=e, abs(xi')*phi^(x+y)=ep.
                    num=sub(scale(coeff,5**(n-B)),scale(u,5**(n-v)))
                    assert absolute(mul(num,phi(-p)))==e
                    assert absolute(scale(mul(conj(u),phi(p)),5**(n-v)))==ep
                    records.add((u,v))
                digit=int(p in rows[n])
                if shift is not None:digit-=int(p+dp in rows[n+dn])
                U=mul(sub(U,(digit,0)),phi(-1))
                T=mul(T,phi(-1))
        assert records
        V=max(B,max(v for _,v in records))
        full=scale(coeff,5**(V-B))
        params=[]
        for u,v in records:
            z=scale(u,5**(V-v))
            params.append((absolute(sub(full,z)),absolute(conj(z)),v))
        for (f,g,v),(h,j,w) in combinations(params,2):
            # Meeting would require 256 max|b-xi| max|xi'| 5^(2 max v) <= 1.
            left=scale(mul(maximum(f,h),maximum(g,j)),256)
            assert not leq(left,(5**(2*(V-max(v,w))),0))
        print('triangle shift',shift,'hits',seen,'labels',len(records),'pairs',len(records)*(len(records)-1)//2)

def fast_windows(rows,N=65536,r=8,observe=None):
    # First N odd times. Fixed-point propagation modulo one via the matrix A.
    # Start floor(Q*beta)/Q. The unwrapped errors are e_1=O(1/Q),
    # e_k=e_1*(beta^k-gamma^k)/sqrt(5), hence <2^-190 for k<=2N.
    # Retaining 96 bits below gives a lift within 2/S in each coordinate.
    assert 8<=r<=24
    bits=4*N+192
    Q=1<<bits
    mask=Q-1
    x=((5*Q+isqrt(5<<(2*bits)))//2)&mask
    y=5*x&mask
    S=1<<96
    P=(S+isqrt(5*S*S))//2  # floor(S*phi)
    tol=1<<32
    # All comparisons that decide membership must be comfortably interior.
    # For |X|<=2 and |Y|<=1, floor-products introducing phi cost at most
    # 3/S, and the propagated coordinate errors cost at most 10/S.
    # At most 24 digit steps, each doubling the previous error and adding
    # at most 5/S. The guard tol/S is much larger than the total error.
    center=set()
    pairs=set()
    full_word=full_grid=None
    wanted,step=2,3
    for _ in range(2*r):wanted,step=step,wanted+step
    for n in range(1,N+1):
        u,w=x>>(bits-96),y>>(bits-96)
        for X in (u,u-S,u-2*S):
            first=w-((2*S+P)*X//S)
            second=w-((3*S-P)*X//S)
            Y=first//S
            R=first-Y*S
            V=second-Y*S
            if not (tol<R<S-tol):continue
            if S-P+tol<V<S-tol:break
            if -P+tol<V<S-P-tol and R<P-S-tol:break
        else:raise AssertionError(('boundary',n))
        X=-V
        right=[]
        left=[]
        for i in range(r+1):
            assert abs(X-(P-S))>tol and abs(X)<2*S
            digit=int(X>P-S)
            left.append(digit)
            X=-((X-S*digit)*P//S)
            if i==r:break
            assert abs(R)<2*S
            if abs(R-(P-S))<=tol:
                assert n<len(rows)
                digit=int(2*n-2-i in rows[n])  # exact finite tail at the boundary
            else:digit=int(R>P-S)
            right.append(digit)
            R=R*P//S-S*digit
        word=tuple(reversed(right))+tuple(left)
        assert all(not (d and f) for d,f in zip(word,word[1:]))
        if n<len(rows):assert word==window(rows[n],2*n-1,r)
        if observe is not None:observe(n,word)
        center.add(word)
        if full_word is None and len(center)==wanted:full_word=n
        # Each coordinate is safely on the reported side of the mesh boundaries.
        for j in (u,w):
            assert tol<j%(S//64)<S//64-tol
        pairs.add((64*u//S,64*w//S))
        if full_grid is None and len(pairs)==4096:full_grid=n
        # A^2 has rows (-5,5) and (-25,20)
        x,y=(5*(y-x))&mask,(5*(4*y-5*x))&mask
    print('odd indices',N,'width',2*r+1,'words',len(center),'of',wanted,
          'first full prefix',full_word,'64-grid',len(pairs),'first full prefix',full_grid)

def transition_checks():
    t=phi(-1)
    t2,t3,t4=phi(-2),phi(-3),phi(-4)
    alpha=power(GAMMA,2)
    other=conj(alpha)
    lo,hi=scale(t3,-1),mul(alpha,t3)
    low=scale(add(t4,mul(other,t3)),-1)
    high=add(t3,mul(other,t4))
    # |c|=|E-E'|/sqrt(5)<2, followed by direct lattice enumeration.
    assert not leq(scale(ROOT,2),maximum(sub(hi,low),sub(high,lo)))
    assert not leq((3,0),add(maximum(absolute(lo),absolute(hi)),PHI))
    allowed=[(b,c) for b in range(-2,3) for c in range(-1,2)
             if leq(lo,(b,c)) and leq((b,c),hi)
             and leq(low,conj((b,c))) and leq(conj((b,c)),high)]
    assert allowed==[Z]
    # Compare t*alpha^2/(alpha^3-1) to t^2 and the conjugate magnitude to t^3.
    for z,coef,bound in ((alpha,t,t2),(other,PHI,t3)):
        assert not leq(mul(bound,sub(power(z,3),ONE)),mul(coef,power(z,2)))
    print('seven-zero transitions',allowed,'six-zero strict bounds passed')

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    transition_checks()
    N=640
    rows=[expansion(n) for n in range(N+1)]
    centers(rows,N)
    band(rows,N)
    triangles(rows,120)
    fast_windows(rows)
