"""Finite checks for Period.md and Rigidity.md. Not a replay of their infinite proofs."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import check_golden as g
from math import comb,gcd,lcm,prod
from itertools import product,combinations

def divides(y,x):
    return g.key(x,y)==(0,0)

def quotient(x,y):
    # Return x/y in O, rejecting inexact quotients.
    z=g.mul(x,g.conj(y))
    n=g.norm(y)
    assert n and z[0]%n==0 and z[1]%n==0
    return (z[0]//n,z[1]//n)

def gcd_ring(x,y):
    while y!=g.Z:
        a,b=g.mul(x,g.conj(y))
        n=g.norm(y)
        r=g.sub(x,g.mul(y,(round_ratio(a,n),round_ratio(b,n))))
        assert abs(g.norm(r))<abs(n)
        x,y=y,r
    return x

def round_ratio(a,n):
    if n<0:return round_ratio(-a,-n)
    return (2*a+n)//(2*n)

def D(q):
    return g.sub(g.power(g.GAMMA,q),g.ONE)

def trace_tests():
    T=[2,5]
    for _ in range(500):T.append(5*(T[-1]-T[-2]))
    W=[i*t for i,t in enumerate(T)]
    for i in range(1,len(W)-3):
        assert 3*W[i]<W[i+1]<8*W[i]<W[i+2]
        assert W[i+3]-8*W[i+2]+20*W[i+1]-15*W[i]==5*T[i]
    print('successor and trace recoveries',len(W)-4)

def ideal_tests():
    common=g.ONE
    all_phi=g.ONE
    phis={}
    primitive={}
    for q in range(1,161):
        d=D(q)
        common=g.mul(common,quotient(d,gcd_ring(common,d)))
        part=d
        for i in range(1,q):
            if q%i==0:part=quotient(part,phis[i])
        phis[q]=part
        all_phi=g.mul(all_phi,part)
        assert abs(g.norm(quotient(common,all_phi)))==1
        # Remove every nonprimitive prime by saturation at rational primes dividing q.
        # When the residue order is q, residue characteristic cannot divide q.
        value=part
        while True:
            h=gcd_ring(value,(q,0))
            if abs(g.norm(h))==1:break
            value=quotient(value,h)
        assert divides(value,d)
        for i in range(1,q):
            assert abs(g.norm(gcd_ring(value,D(i))))==1
        primitive[q]=value
    for Q in (40,80,120,160):
        values=sorted(abs(g.norm(primitive[q])) for q in range(Q//2+1,Q+1))
        lower=prod(values[:len(values)-Q//100])
        assert lower**6>5**(Q*Q)
    print('full lcm identities',len(phis),'primitive budgets',4)
    return primitive

def amplification(primitive):
    checks=0
    for q in range(2,8):
        if abs(g.norm(primitive[q]))==1:continue
        d=D(q)
        e=4
        modulus=g.power(d,e)
        # A nonunit multiplier with genuine divisibility by some parts of D.
        M=quotient(d,primitive[q])
        assert not divides(primitive[q],M)
        expansions=set()
        powers=[[g.mul(g.power(d,j),g.power(g.GAMMA,i)) for i in range(q)] for j in range(e)]
        for indices in product(range(q),repeat=e):
            a=g.sum_ring(powers[j][i] for j,i in enumerate(indices))
            expansions.add(g.key(g.mul(a,M),modulus))
        assert len(expansions)==q**e
        checks+=len(expansions)
    assert checks
    q=7
    assert abs(g.norm(primitive[q]))>1
    d=D(q)
    modulus=g.power(d,22)
    for j in range(22):
        for i in range(1,q):
            a=g.mul(g.power(d,j),D(i))
            assert not divides(modulus,a)
    print('exhaustive digit images',checks,'power-22 first differences',22*(q-1))

def log_test():
    n=0
    for m in (3,4,7,24):
        C=lcm(*range(1,m))
        for q in range(2,7):
            d=D(q)
            modulus=g.power(d,m)
            def logarithm(u):
                return g.sum_ring(g.scale(g.power(u,j),(-1)**(j+1)*(C//j)) for j in range(1,m))
            ld=logarithm(d)
            for x in range(1,6):
                p,t=q*x,q*x*x
                P,T=D(p),D(t)
                lp,lt=logarithm(P),logarithm(T)
                assert divides(d,P) and divides(d,T)
                assert divides(modulus,g.sub(lp,g.scale(ld,x)))
                assert divides(modulus,g.sub(lt,g.scale(ld,x*x)))
                assert divides(modulus,g.sub(g.mul(lp,lp),g.mul(ld,lt)))
                n+=1
    # At small sizes exhaust the valuation implication for arbitrary p,t and M.
    implications=0
    for q in range(2,6):
        d=D(q)
        for e in (1,2,3):
            m=e+2
            C=lcm(*range(1,m))
            dm=g.power(d,m)
            xx=[D(i) for i in range(1,19)]
            ll=[logarithm(u) for u in xx]
            for p,t in product(range(1,19),repeat=2):
                P,T=xx[p-1],xx[t-1]
                err=g.sub(g.mul(ll[p-1],ll[p-1]),g.mul(ll[q-1],ll[t-1]))
                for M in (g.ONE,d,(2,1)):
                    if not divides(dm,g.mul(err,M)):continue
                    if not all(divides(dm,g.mul(M,g.mul(g.power(d,m-j-k),g.mul(g.power(P,j),g.power(T,k)))))
                               for j in range(m+1) for k in range(m+1-j)):continue
                    assert divides(g.power(d,e),g.scale(M,C**(2*e)*(p*p-q*t)))
                    implications+=1
    assert implications
    print('exact log tests',n,'accepted finite implications',implications)

def flat_test():
    for a in (1,2,22,24):
        N=60
        coeff=[0]*(N+a)
        for j in range(N):
            for i in range(a+1):
                coeff[N-1-j+i]+=comb(a+j-1,j)*comb(a,i)*(-1)**(a-i)
        assert coeff[-1]==1 and not any(coeff[-N:-1])
    print('flattened denominators',4)

def propagation():
    # A periodic rational orbit gives repeated lengths with zero-divisor
    # denominators. Use A for the paper and the golden unit matrix for a
    # mixed expanding/contracting example, no floating point comparisons.
    tests=0
    noninvertible=0
    for theta in (g.GAMMA,g.PHI):
        den=7
        # At time i take the torus representative of theta^i/7.
        # Let the scaled ambient point be coeff * theta^i/7 divisible
        # by a large modulus, so the exact rational representative is -f_i.
        modulus=None
        for period in range(20,80):
            d=g.sub(g.power(theta,period),g.ONE)
            if gcd(den,g.norm(d))==1:
                modulus=d
                break
        assert modulus is not None
        M=abs(g.norm(modulus))
        coeff=M*pow(M,-1,den)
        assert coeff%den==1
        frac=[]
        ints=[]
        for i in range(240):
            a=g.power(theta,i)
            v=tuple((u+den//2)%den-den//2 for u in a)
            frac.append(v)
            ints.append(quotient(g.sub(g.scale(a,coeff),v),(den,0)))
        classes={}
        seen={}
        for i in range(len(ints)):
            key=g.key(ints[i],modulus)
            assert classes.setdefault(frac[i],key)==key
            for h in range(1,min(90,len(ints)-i)):
                c=g.sub(ints[i+h],g.mul(g.power(theta,h),ints[i]))
                assert g.scale(c,den)==g.sub(g.mul(g.power(theta,h),frac[i]),frac[i+h])
                pair=(frac[i],frac[i+h])
                j,d=seen.setdefault(pair,(h,c))
                if h==j:
                    assert d==c
                    continue
                E=g.sub(g.power(theta,j),g.power(theta,h))
                P=g.sub(c,d)
                assert E!=g.Z
                assert g.scale(P,den)==g.scale(g.mul(E,frac[i]),-1)
                assert divides(modulus,g.sub(P,g.mul(E,ints[i])))
                noninvertible+=int(abs(g.norm(gcd_ring(E,modulus)))>1)
                tests+=1
    assert tests and noninvertible
    print('repeated-length fraction checks',tests,'noninvertible denominators',noninvertible)

def interpolation():
    count=0
    for x in range(1,8):
        for y in range(3,10):
            for i,j,k in combinations(range(6),3):
                # Vanishing at three positions determines a quadratic exactly.
                for p,t,b in ((x*y,x*x*y,x*x),(x*y+1,x*x*y,x*x),
                              (x*y,x*x*y+1,x*x),(x*y,x*x*y,x*x+1)):
                    accepted=all((p+u*x)**2==(y+u)*(t+u*b) for u in (i,j,k))
                    assert accepted==((p,t,b)==(x*y,x*x*y,x*x))
                    count+=1
    print('square interpolation including perturbed inputs',count)

def time_average():
    # Enumerate sets of rich positions on small blocks in units of L.
    # An extreme interval with at most a fixed number of exceptional sites
    # is also tested in the worst alignments for the two endpoints.
    checks=0
    for mask in range(1<<14):
        S=[i for i in range(14) if mask>>i & 1]
        bad=[i for i in S if not (i-S[0]>=4 and S[-1]-i>=4)]
        assert len(bad)<=8
        checks+=1
    for L in (1,2,3,7):
        block=128*L
        # Use the per-block bound, allowing two boundary blocks per endpoint.
        for length in (256*L,512*L,1024*L):
            for start in range(block):
                touched=1+(start+length-1)//block
                assert 2*8*L*touched<=length//2
    print('rich-site masks',checks,'pair averaging bounds passed')

def common_product(primitive):
    # Work in Z[phi]. Check the consecutive-run identity of Common.combine
    # at a least common multiple, then try the short-period condition.
    total = lost = longer = 0
    mixed = []
    for q in range(2, 61):
        # Vanishes on every primitive factor. Can still have full period.
        u = primitive[q]
        d = D(q)
        period = next(r for r in range(1,q+1) if divides(d,g.mul(D(r),u)))
        assert q % period == 0
        if period == q:
            mixed.append(q)
        else:
            assert 2*period <= q
    assert mixed and 6 in mixed
    for a in range(1,21):
        lcm0 = pref = chunk = g.ONE
        for n in range(0,20):
            right = D(a+n+1)
            lcm0 = g.mul(lcm0,quotient(right,gcd_ring(lcm0,right)))
            chunk = g.mul(chunk,right)
            if n:
                pref = g.mul(pref,D(n))
                assert g.sub(right,g.mul(g.power(g.GAMMA,n),D(a+1))) == D(n)
            assert divides(chunk,g.mul(pref,lcm0))
            total+=1
    for q in range(2,12):
        # The two complementary periods must work even when their
        # difference is not a divisor of q.
        d=D(q)
        for t in range(1,q):
            u=quotient(d,gcd_ring(d,D(t)))
            for i in range(q-t):
                x=g.mul(g.sub(g.power(g.GAMMA,i+t),g.power(g.GAMMA,i)),u)
                assert divides(d,x)
                assert divides(d,g.mul(D(min(t,q-t)),u))
                lost+=1
                longer+=int(t>q//2)
    print("common products",total,"collisions",lost,"complementary",longer,
          "full period without primitive discrepancy",mixed)

def differences():
    # Test the signed forward difference and the correction in Q(sqrt 5).
    # w can be negative, so clear the denominator by translating the
    # identity by a common power first. Test step 160*q as in Lean.
    count=0
    for q in (1,2,7):
        a=160*q
        b=g.power(g.GAMMA,a)
        delta=g.sub(b,g.ONE)
        for n in (0,1,2,22,24):
            for i in (-37,0,9,10**20):
                w=i-n*a
                # F_n(w) / gamma^w is a polynomial in gamma^a.
                value=g.sum_ring(g.mul(((-1)**(n-j)*comb(n,j)*(w+j*a),0),g.power(b,j))
                                 for j in range(n+1))
                want=g.mul(g.power(delta,n),g.add(g.mul((i,0),delta),(n*a,0)))
                assert g.mul(value,delta)==want
                count+=1
    print("signed weighted-difference identities",count)

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    trace_tests()
    primitive=ideal_tests()
    common_product(primitive)
    differences()
    amplification(primitive)
    log_test()
    flat_test()
    propagation()
    interpolation()
    time_average()
