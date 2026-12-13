"""Independent finite tests for the two-recipient reliability theorem.

The W tables are classical fluctuation events. The graph checks use
finite flow and fidelity bounds. No external dependencies.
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


def flow_test(table,k):
    """Test the rectangular cuts by exact flow and constructive matching removal."""
    from itertools import combinations, permutations
    from math import lcm
    r,c=len(table),len(table[0])
    check(k>0 and all(len(row)==c and min(row)>=0 for row in table),"flow inputs")
    p=sum(map(sum,table))
    check(p>0,"positive mass")
    best=Fraction(p,k)
    for a in range(min(r,k-1)+1):
        for I in combinations(range(r),a):
            for b in range(min(c,k-1-a)+1):
                for J in combinations(range(c),b):
                    cut=sum(table[i][j] for i in range(r) if i not in I
                            for j in range(c) if j not in J)
                    best=min(best,Fraction(cut,k-a-b))
    # Reverse check at the bound and at a strictly larger rational.
    scale=lcm(best.denominator,2)
    u=int(scale*best)
    def flow(t):
        source=r+c
        sink=source+1
        size=sink+1
        cap=[[0]*size for i in range(size)]
        for i in range(r):
            cap[source][i]=t
            for j in range(c):
                cap[i][r+j]=scale*table[i][j]
        for j in range(c):
            cap[r+j][sink]=t
        total=0
        while total<k*t:
            prev={source:source}
            queue=[source]
            for a in queue:
                for b in range(size):
                    if b not in prev and cap[a][b]>0:
                        prev[b]=a
                        queue.append(b)
            if sink not in prev:
                break
            amount=k*t-total
            b=sink
            while b!=source:
                amount=min(amount,cap[prev[b]][b])
                b=prev[b]
            b=sink
            while b!=source:
                a=prev[b]
                cap[a][b]-=amount
                cap[b][a]+=amount
                b=a
            total+=amount
        return total,[[cap[r+j][i] for j in range(c)] for i in range(r)]
    total,x=flow(u)
    check(total==k*u and flow(u+1)[0]<k*(u+1),"rectangular min cut")
    # Each matching of weight one removes one unit from all tight vertices.
    while u:
        rows=[sum(row) for row in x]
        cols=[sum(col) for col in zip(*x)]
        check(sum(rows)==k*u and max(rows+cols)<=u,"intermediate capacities")
        pair=next((list(zip(I,J)) for I in combinations(range(r),k)
                   for J in permutations(range(c),k)
                   if all(x[i][j] for i,j in zip(I,J))
                   and all(v<u or i in I for i,v in enumerate(rows))
                   and all(v<u or j in J for j,v in enumerate(cols))),None)
        check(pair is not None,"saturated matching")
        for i,j in pair:
            x[i][j]-=1
        u-=1
    check(not any(map(any,x)),"decomposition")
    return k*best/p


def same_spectra(k):
    """Eight rows, two heavy columns, eight private leaves, one helper per group."""
    check(k in (0,2,4),"three graph parameters")
    active=4-k
    leaves=iter(range(2,10))
    table=[(0,1)]*k+[(next(leaves),next(leaves)) for _ in range(k)]
    table.extend((i,next(leaves)) for i in range(2) for _ in range(active))
    pairs=[(i,j) for i,row in enumerate(table) for j in row]
    check(len(pairs)==len(set(pairs))==16,"orthogonal edge labels")
    check(all(len(row)==2 for row in table),"uniform first marginal")
    check([sum(j==b for i,j in pairs) for b in range(10)]==[4]*2+[1]*8,
          "common second marginal")
    bias=[sum(1 if j>=2 else -1 for j in row) for row in table]
    check(sum(bias)==0 and sum(i*i for i in bias)==8*k,"compressed variance")
    return table


def tensor_success(table,n):
    """Find the exact full-row success for a uniform edge law from sparse cuts.

    Repeatedly replace a failed demand by the ratio of a violated cut.
    The start is the trivial upper bound. Stop with a matching feasible flow.
    No conjectured value, optimizing rectangle or answer enters this routine.
    """
    check(n>=1 and table and all(row and len(set(row))==len(row) for row in table),
          "simple graph")
    a,b=len(table),1+max(max(row) for row in table)
    left,right=a**n,b**n
    size=sum(map(len,table))**n
    edges=[]
    for i,letters in enumerate(product(table,repeat=n)):
        for destination in product(*letters):
            j=0
            for d in destination:
                j=j*b+d
            edges.append((i,left+j))
    check(len(edges)==size,"all tensor edges")
    source=left+right
    sink=source+1
    answer=Fraction(1)
    while answer:
        # In integer units a middle capacity is answer.denominator*left.
        u,v=answer.numerator*size,answer.denominator*left
        adj=[[] for _ in range(sink+1)]
        cap=[]
        def arc(i,j,w):
            k=len(cap)
            adj[i].append((j,k))
            adj[j].append((i,k+1))
            cap.extend((w,0))
        for i in range(left):
            arc(source,i,u)
        for i,j in edges:
            arc(i,j,v)
        for j in range(left,source):
            arc(j,sink,u)
        sent=0
        while sent<left*u:
            level=[-1]*(sink+1)
            level[source]=0
            queue=[source]
            for i in queue:
                for j,k in adj[i]:
                    if cap[k] and level[j]<0:
                        level[j]=level[i]+1
                        queue.append(j)
            if level[sink]<0:
                break
            pos=[0]*(sink+1)
            def push(i,limit):
                if i==sink:
                    return limit
                while pos[i]<len(adj[i]):
                    j,k=adj[i][pos[i]]
                    if cap[k] and level[j]==level[i]+1:
                        amount=push(j,min(limit,cap[k]))
                        if amount:
                            cap[k]-=amount
                            cap[k^1]+=amount
                            return amount
                    pos[i]+=1
                return 0
            while (delta:=push(source,left*u-sent)):
                sent+=delta
        if sent==left*u:
            return answer
        deficit=sum(l>=0 for l in level[:left])-sum(l>=0 for l in level[left:source])
        crossing=sum(level[i]>=0>level[j] for i,j in edges)
        check(deficit>0 and sent==(left-deficit)*u+crossing*v,"residual cut certificate")
        upper=Fraction(left*crossing,size*deficit)
        check(upper<answer,"strict demand improvement")
        answer=upper
    return answer


def graph_formula(k,n):
    if k==4:
        return Fraction(0)
    if k==2:
        return Fraction(1,2**n)
    check(k==0 and n>=1,"graph formula domain")
    # H columns have at most half their letters in the leaf alphabet.
    count=sum(comb(n,s)*2**(n-s)*8**s for s in range(n//2+1))
    above=Fraction(sum(comb(n,s) for s in range(n//2+1,n+1)),2**n)
    return above/(1-Fraction(count,8**n))


def fidelity_one(k):
    """Primal and dual rational bounds at one copy, target dimension eight."""
    from math import isqrt, sqrt
    graph=same_spectra(k)
    # First propose a feasible r=8q with a common value u on mixed heavy edges.
    # Bisection only proposes it. Both certificates below use rational arithmetic.
    u=r=Fraction(1,4)
    if k==2:
        lo,hi=0.,.5
        for _ in range(40):
            v=(lo+hi)/2
            if 1/sqrt(v)>1/sqrt(.5-v)+1/sqrt(1-v):
                lo=v
            else:
                hi=v
        u=Fraction(lo)
        r=Fraction(1,2)-u
    scale=10**14
    def down(x):
        return Fraction(isqrt(x*scale**2//1),scale)
    a=1/(2*down(1-u))
    row_price=[0]*k+[1/(2*down(Fraction(1,2)))]*k+[a]*(8-2*k)
    col_price=[1/(2*down(r)) if k else 1-a]*2+[0]*8
    check(min(row_price+col_price)>=0,"nonnegative dual prices")
    lo,hi=Fraction(0),sum(row_price)+sum(col_price)
    col=[0]*10
    for i,neighbors in enumerate(graph):
        total=0
        for j in neighbors:
            x=r if i<k else Fraction(1,2) if i<2*k else u if j<2 else 1-u
            total+=x
            col[j]+=x
            lo+=down(x)
            h=row_price[i]+col_price[j]
            check(x>=0 and h>0 and down(x)**2<=x,"certified edge terms")
            # sqrt(x) <= h*x+1/(4*h), with equality at the stationary point.
            hi+=1/(4*h)
        check(total<=1,"feasible row")
    check(max(col)<=1,"feasible column")
    lo,hi=lo**2/128,hi**2/128
    check(0<=lo<=hi<=1 and hi-lo<Fraction(1,10**11),"one-copy fidelity interval")
    unit=10**11
    return [str(Fraction(int(lo*unit),unit)),str(Fraction(int(hi*unit)+1,unit))]


def graph_flows():
    results=[]
    for k in (0,2,4):
        graph=same_spectra(k)
        actual=[tensor_success(graph,n) for n in range(1,5)]
        check(actual==[graph_formula(k,n) for n in range(1,5)],"tensor optimum")
        results.append([str(x) for x in actual])
    return results


def flow_suite():
    from itertools import product
    count=0
    for r,c,h in ((2,3,3),(3,3,2)):
        for t in product(range(h),repeat=r*c):
            if not any(t):
                continue
            table=[t[i*c:i*c+c] for i in range(r)]
            for k in range(1,r+2):
                flow_test(table,k)
                count+=1
    cases=[]
    for a in (0,1,2,3,4):
        # c=a/4. Multiply the joint distribution by 128.
        table=[[4*(4+b)]+[4-b]*4 for b in (a,a,-a,-a)]
        value=flow_test(table,4)
        check(value==min(Fraction(2,3),1-Fraction(a,4)),"atom family flow")
        cases.append(str(value))
    return dict(binary_and_ternary=count,atom_family=cases,equal_marginals=graph_flows(),
                fidelity=[fidelity_one(k) for k in (0,2,4)])


def run():
    compare_small()
    rows=[]
    for n in (3,30,300,3000,24000):
        x,y=thresholds(n)
        rows.append([n,decimal(x),decimal(y)])
    return {"flows":flow_suite(),"fluctuations":rows,"curve":w_curve(),"w_constant":w_constant(),"signs":sign_moment(),"dense":equal_coefficients(),
            "parity":orientations(),"optimizer":w_stationary(),"pooled":pooled_checks()}


if __name__=="__main__":
    print(run())
