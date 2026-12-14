"""Independent finite tests for the two-recipient reliability theorem.

The W tables are probabilities for classical fluctuation events. These
checks use no external dependencies.
"""
from fractions import Fraction
from itertools import product
from math import comb


def check(ok, claim):
    if not ok:
        raise AssertionError(claim)


def minima(n):
    """Integer masses of min(N_A,N_B) in n uniform three-letter draws."""
    bins = []
    tail, choose, diag = 1<<n, 1, 1
    for r in range(n//2+1):
        # choose=C(n,r); diag=C(n-r,r); tail=sum_{t>=r} C(n-r,t)
        count = choose*(2*tail-diag)
        check(count>0,"support")
        bins.append(count)
        if r==n//2:
            break
        a, rem = divmod((2*n-3*r)*diag,n-r)
        check(not rem and (tail-a)%2==0,"Pascal tail")
        tail = (tail-a)//2
        choose, rem = divmod(choose*(n-r),r+1)
        check(not rem,"choose")
        diag, rem = divmod(diag*(n-2*r)*(n-2*r-1),(n-r)*(r+1))
        check(not rem,"diagonal")
    check(sum(bins)==3**n,"normalization")
    return bins


def compare_small():
    for n in range(10):
        counted = [0]*(1+n//2)
        for word in product(range(3),repeat=n):
            counted[min(word.count(0),word.count(1))]+=1
        check(minima(n)==counted,"brute words")
    for n in range(1,43):
        for r,v in enumerate(minima(n)):
            closed = comb(n,r)*(2*sum(comb(n-r,j) for j in range(r,n-r+1))-comb(n-r,r))
            check(v==closed,"direct trinomial count")


def thresholds(n):
    p = minima(n)
    total = sum(p)
    right = [0]*(len(p)+1)
    for i in reversed(range(len(p))):
        right[i] = right[i+1]+p[i]
    one = right[(n+2)//3]
    crossing = (2*n+2)//3
    two = sum(c*right[min(len(p),max(0,crossing-i))] for i,c in enumerate(p))
    return Fraction(one,total),Fraction(two,total*total)


def decimal(x,digits=9):
    scale=10**digits
    return "0."+str(round(scale*x)).zfill(digits)


def sign_moment():
    """Exhaust all +/-1 coefficients on the ten pairs of five signs."""
    from itertools import combinations
    d = 5
    edges = list(combinations(range(d),2))
    patterns = [[z[i]*z[j] for i,j in edges] for z in product((-1,1),repeat=d)]
    n = len(patterns)
    least = n
    largest = Fraction()
    count = 0
    for rest in product((-1,1),repeat=len(edges)-1):
        a = (1,)+rest
        y = [sum(x*v for x,v in zip(row,a)) for row in patterns]
        v = sum(t*t for t in y)
        k = sum(t**4 for t in y)
        check(sum(y)==0 and v==n*len(edges),"quadratic signs")
        check(k*n<=15*v*v,"fourth moment")
        largest = max(largest,Fraction(k*n,v*v))
        for sign in (-1,1):
            good = sum(sign*x>0 for x in y)
            check(good*60>=n,"one-sided depth")
            least=min(least,good)
            count+=1
    return dict(forms=count,minimum_positive=str(Fraction(least,n)),maximum_ratio=str(largest))


def equal_coefficients():
    # If all coefficients are +1, Y=(S^2-d)/2 for the sign sum S.
    table=[]
    for d in (2,3,5,10,40,400,4000):
        v=k=positive=0
        count=1
        for j in range(d+1):
            y=((2*j-d)**2-d)//2
            v+=count*y*y
            k+=count*y**4
            if y>0:
                positive+=count
            count=count*(d-j)//(j+1)
        n=1<<d
        ratio=Fraction(n*k,v*v)
        a=60*d**4-312*d**3+524*d*d-272*d
        check(v==n*d*(d-1)//2 and ratio==Fraction(a,(2*d*d-2*d)**2),"dense moments")
        check(ratio<15 and 60*positive>=n,"dense depth")
        if d in (5,40,400,4000):
            table.append([d,str(ratio),decimal(Fraction(positive,n))])
    return table


def orientations():
    # Exact support of all orientations compared with the parity limit.
    rows=[]
    for n in (20,21,100,101,186,187,188,189,1000,1001,5000,5001):
        R=0
        b=1
        for k in range(n+1):
            R+=b*(1<<min(k,n-k))
            b=b*(n-k)//(k+1)
        # Compare R to 2.3 times 2^(1.5 n)/sqrt(n) by squaring.
        exceeds=100*n*R**2>529*(1<<(3*n))
        check(exceeds==(n>=188 and n%2==0),"parity crossover")
        rows.append([n,exceeds])
    return rows


def w_stationary():
    # Bracket the minimizer at full dimension without floating point.
    lo,hi=Fraction(1,3),Fraction(1,2)
    def f(x):
        return x**3-(1-x)*(1-2*x)**2
    for _ in range(52):
        y=(lo+hi)/2
        if f(y)<0:
            lo=y
        else:
            hi=y
    check(f(lo)<0<=f(hi) and hi-lo<Fraction(1,10**15),"stationary equation")
    return [str(lo),str(hi)]


def binned_optimum(masses,target):
    # Slopes of the least concave majorant, pooling consecutive intervals.
    check(sum(masses)==sum(target)==1 and min(masses)>=0 and min(target)>0,"probability lists")
    check(len(masses)==len(target),"same bins")
    blocks=[]
    for i,(p,q) in enumerate(zip(masses,target)):
        blocks.append((i,i+1,p,q))
        while len(blocks)>1:
            a,b,u,v=blocks[-2]
            c,d,x,y=blocks[-1]
            if u*y>=v*x:
                break
            blocks[-2:]=[(a,d,u+x,v+y)]
    result=[]
    for a,b,u,v in blocks:
        result.extend(t*u/v for t in target[a:b])
    check(sum(result)==1,"normalization")
    required=actual=0
    for i,probability in enumerate(result):
        required+=masses[i]
        actual+=probability
        check(actual>=required,"prefix dominance")
        if i+1<len(target):
            diff=probability*target[i+1]-result[i+1]*target[i]
            check(diff>=0 and (diff==0 or actual==required),"supporting slope")
    return result


def pooled_checks():
    def laws(d,p):
        for row in product(range(1 if p else 0,d+1),repeat=4):
            if sum(row)==d:
                yield [Fraction(x,d) for x in row]
    trials=0
    for masses in laws(6,False):
        for target in laws(7,True):
            binned_optimum(masses,target)
            trials+=1
    return trials


def w_curve():
    """Numerical illustration only. x = requested offset in units of 2/3."""
    from math import asin, erf, erfc, exp, fsum, pi, sqrt
    def gaussian(x,n):
        # The normal tail past z=10 is smaller than 1e-22.
        h = (10-2*x)/n
        def term(i):
            z = 2*x+h*i
            return exp(-z*z/2)*erf((z-2*x)/sqrt(6))**2
        return h*fsum((1 if j in (0,n) else 4 if j%2 else 2)*term(j)
                      for j in range(n+1))/(3*sqrt(2*pi))
    rows=[]
    for j in range(-30,21):
        x=j/10
        single=erfc(x/sqrt(2))/2
        joint=gaussian(x,2048)
        check(abs(joint-gaussian(x,1024))<2e-9 and 0<=joint<=single,"curve")
        if j==0:
            check(abs(joint-asin(.25)/pi)<1e-10,"exact solid angle")
        rows.append([j,round(10**6*single),round(10**6*joint)])
    check(all(a[1]>b[1] and a[2]>=b[2] for a,b in zip(rows,rows[1:])),"decreasing tails")
    return rows


def w_constant():
    """Rational bounds on the W exponent, independent of the graph quadrature."""
    from math import isqrt
    Q=Fraction
    def atan_bounds(x):
        # Alternating remainder on (0,1).
        a=sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(25))
        return a-x**51/51,a
    a,b=atan_bounds(Q(1,5))
    u,v=atan_bounds(Q(1,239))
    pi0,pi1=16*a-4*v,16*b-4*u
    scale=10**22
    c0=Q(isqrt(int(2*scale**2/pi1)),scale)
    c1=Q(1+isqrt(int(2*scale**2/pi0)),scale)
    check(c0*c0*pi1<=2 and c1*c1*pi0>=2,"normalization")
    def exp_pair(x):
        check(0<=x<=2,"series interval")
        term=total=Q(1)
        for k in range(1,34):
            term=term*x/k
            total+=term
        return total,total+term*x/34/(1-x/35)
    def value(t):
        # Enclose integral, value, and derivative of the positive function.
        x=t*t/2
        check(x<1,"alternating integral")
        term=I=t
        for j in range(1,33):
            term=-term*x/j
            I+=term/(2*j+1)
        I0=I-term*x/(33*67)
        tail0=1-c1*I
        tail1=1-c0*I0
        check(tail0>0,"positive tail")
        a,b=exp_pair(4*x/3)
        f0,f1=a*tail0,b*tail1
        g0,g1=exp_pair(x/3)
        return f0,f1,4*t*f0/3-c1*g1,4*t*f1/3-c0*g0
    l,r=Q(1374403850,10**9),Q(1374403851,10**9)
    f0,f1,dl,du=value(l)
    check(du<0<value(r)[2],"minimum bracket")
    # A supporting line at l gives a global lower bound on [l,r].
    check(Q(59650807028,10**11)<f0+dl*(r-l) and
          f1<Q(59650807029,10**11),"exponential base")
    return {"minimum":["0.59650807028","0.59650807029"],
            "location":["1.374403850","1.374403851"]}


def lattice_flags():
    """Exhaust closed families on three helpers and exact flag dimensions."""
    count=cov=0
    words=range(8)
    for mask in range(1,256):
        L={i for i in words if (mask>>i)&1}
        if any((x&y) not in L or (x|y) not in L for x in L for y in L):
            continue
        def b(a,j):
            return (a>>j)&1
        H=range(3)
        must=[j for j in H if all(b(x,j) for x in L)]
        out=[j for j in H if not any(b(x,j) for x in L)]
        free=[j for j in H if j not in must+out]
        links=[(i,j) for i in free for j in free if i!=j and
               all(b(x,i)>=b(x,j) for x in L)]
        def penalty(x):
            return (sum(1-b(x,j) for j in must)+sum(b(x,j) for j in out)+
                    sum(abs(b(x,i)-b(x,j))+b(x,j)+1-b(x,i) for i,j in links))
        check({x for x in words if penalty(x)==len(links)}==L,"exact penalty graph")
        reps=[j for j in free if not any(i<j and (i,j) in links and (j,i) in links
                                        for i in free)]
        d=1+len(reps)
        vecs=[[1+int(i==j) for j in range(d)] for i in range(d)]
        signs=[[s*a for a in v] for v in vecs for s in (-1,1)]
        M=2*d
        logs={}
        for x in words:
            logs[x]=[]
            for z in signs:
                powers=[(max(-u,0),max(u,0)) for u in z[1:]]
                direct=M+z[0]-sum(a for a,_ in powers)
                check(direct>=0,"integral dimensions")
                rank=(2**direct)
                for j,pair in zip(reps,powers):
                    rank*=2**pair[b(x,j)]
                check(rank==2**(M+z[0]+sum(z[i+1]*b(x,j) for i,j in enumerate(reps))),
                      "crossing rank")
                logs[x].append(rank.bit_length()-1-M)
            check(sum(logs[x])==0,"unchanged mean")
        for x,y in product(L,repeat=2):
            def dot(v,t):
                return v[0]+sum(v[i+1]*b(t,j) for i,j in enumerate(reps))
            lhs=sum(a*c for a,c in zip(logs[x],logs[y]))
            rhs=sum(dot(v,x)*dot(v,y) for v in vecs)
            check(lhs==2*rhs,"Gram realization")
            cov+=1
        count+=1
    return {"closed_families":count,"covariances":cov}


def affine_ideals():
    """Enumerate all ideals of three ordered groups with opposite increments."""
    from itertools import combinations
    slopes,shifts=(0,1,4),(2,3,1)
    rows=0
    for g,a,b in product(range(-3,4),repeat=3):
        value=slopes[0]*g
        values=[]
        for i,k in enumerate(shifts):
            if i:
                value+=(slopes[i]-slopes[i-1])*g
            w=[k*a,-k*a,k*b,-k*b]
            for size in range(5):
                values.extend(value+sum(t) for t in combinations(w,size))
            value+=sum(w)
        check(max(values)==max(c*g+k*(abs(a)+abs(b)) for c,k in zip(slopes,shifts)),
              "affine envelope")
        rows+=1
    return rows


def run():
    compare_small()
    rows=[]
    for n in (3,30,300,3000,24000):
        x,y=thresholds(n)
        rows.append([n,decimal(x),decimal(y)])
    return {"fluctuations":rows,"curve":w_curve(),"w_constant":w_constant(),"signs":sign_moment(),"dense":equal_coefficients(),
            "parity":orientations(),"optimizer":w_stationary(),"pooled":pooled_checks(),
            "flags":lattice_flags(),"affine":affine_ideals()}


if __name__=="__main__":
    print(run())
