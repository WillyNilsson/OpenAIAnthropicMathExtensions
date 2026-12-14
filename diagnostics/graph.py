"""Exact checks for Graph entropy and entanglement of assistance.

The price solver suggests rational vertex weights. All reported bounds
are independently evaluated with rational arithmetic and log remainders.
The finite flow solver uses integer residual graphs. No third-party packages.
"""
from fractions import Fraction
from itertools import product
from functools import lru_cache
from math import comb, isqrt


def check(ok, claim):
    if not ok:
        raise AssertionError(claim)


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
    return weighted_flow([1]*left,[1]*right,[(i,j,1) for i,j in edges],left,size)


def weighted_flow(rows,cols,edges,K,size):
    """Integer ratio cuts. Column nodes in the edge list start at len(rows)."""
    left,right=len(rows),len(cols)
    check(0<K<=min(sum(rows),sum(cols)) and size>=1,"vertex caps")
    source=left+right
    sink=source+1
    answer=Fraction(sum(w for _,_,w in edges),size)
    while answer:
        u,v=answer.numerator*size,answer.denominator*K
        adj=[[] for _ in range(sink+1)]
        cap=[]
        def arc(i,j,w):
            k=len(cap)
            adj[i].append((j,k))
            adj[j].append((i,k+1))
            cap.extend((w,0))
        for i,k in enumerate(rows):
            arc(source,i,u*k)
        for i,j,w in edges:
            arc(i,j,v*w)
        for j,k in enumerate(cols,left):
            arc(j,sink,u*k)
        sent=0
        while sent<K*u:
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
            while (delta:=push(source,K*u-sent)):
                sent+=delta
        if sent==K*u:
            return answer
        deficit=K-sum(w for i,w in enumerate(rows) if level[i]<0)
        deficit-=sum(w for j,w in enumerate(cols,left) if level[j]>=0)
        crossing=sum(w for i,j,w in edges if level[i]>=0>level[j])
        check(deficit>0 and sent==(K-deficit)*u+crossing*v,"residual cut certificate")
        upper=Fraction(K*crossing,size*deficit)
        check(upper<answer,"strict demand improvement")
        answer=upper
    return answer


def word_type_comparison(table,n,demands):
    """Compare exact word, type and matching-support flows at arbitrary ranks."""
    from itertools import permutations
    from math import prod
    d=len(table)
    words=list(product(range(d),repeat=n))
    D=len(words)
    size=sum(map(sum,table))**n
    core=set()
    for perm in permutations(range(d)):
        if all(table[i][j] for i,j in enumerate(perm)):
            core.update(enumerate(perm))
    check(all((i,i) in core for i in range(d)),"diagonal support")
    ids={}
    index=[]
    for word in words:
        kind=tuple(word.count(i) for i in range(d))
        index.append(ids.setdefault(kind,len(ids)))
    counts=[index.count(i) for i in range(len(ids))]
    raw=[]
    all_types={}
    kept={}
    for i,x in enumerate(words):
        for j,y in enumerate(words):
            w=prod(table[a][b] for a,b in zip(x,y))
            if w:
                raw.append((i,D+j,w))
                key=index[i],len(ids)+index[j]
                all_types[key]=all_types.get(key,0)+w
                if all(e in core for e in zip(x,y)):
                    kept[key]=kept.get(key,0)+w
    def compressed(E,K):
        return weighted_flow(counts,counts,[(i,j,v) for (i,j),v in E.items()],K,size)
    total=forward=gains=0
    for K in demands:
        p=weighted_flow([1]*D,[1]*D,raw,K,size)
        check(p==compressed(all_types,K),"word/type flow equality")
        p0=compressed(kept,K)
        check(p0<=p,"monotonicity")
        total+=1
        gains+=int(p0<p)
        k=K-n*(d-1)*(D-K)
        if k>0:
            check(k*p<=K*compressed(kept,k),"cost of deleting forward edges")
            forward+=1
    return total,forward,gains


def merged_tables():
    out=[0,0,0]
    def trial(t,n,ranks):
        for i,r in enumerate(word_type_comparison(t,n,ranks)):
            out[i]+=r
    for a,d in product((1,2),repeat=2):
        for b,c in product(range(3),repeat=2):
            for n in (1,2,3):
                trial([[a,b],[c,d]],n,range(1,2**n+1))
    for k,bits in enumerate(product((0,1),repeat=6)):
        it=iter(bits)
        t=[[i+1 if i==j else next(it)*(1+(3*i+j)%5)
            for j in range(3)] for i in range(3)]
        for n in (1,2):
            trial(t,n,range(1,3**n+1))
        if k%5==0:
            trial(t,3,[1,7,18,24,25,26,27])
    check(out[2]>0,"the discarded entries can matter at finite rank")
    return dict(word_and_type=out[0],positive_reduced_demand=out[1],strict_gains=out[2])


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


def ln_small(x,terms=24):
    """Bounds for ln(x), 1 <= x <= 2, using the atanh series."""
    x=Fraction(x)
    check(1<=x<=2 and terms>=1,"logarithm series domain")
    z=(x-1)/(x+1)
    v=z
    a=Fraction(0)
    for k in range(terms):
        a+=2*v/(2*k+1)
        v*=z*z
    return a,a+2*v/((2*terms+1)*(1-z*z))


@lru_cache(maxsize=16384)
def log_bounds(x):
    """Enclose log2 of a positive rational. Round the two ends outwards."""
    x=Fraction(x)
    check(x>0,"positive log argument")
    n=x.numerator.bit_length()-x.denominator.bit_length()
    if x<Fraction(2)**n:
        n-=1
    t=x/Fraction(2)**n
    lo,hi=ln_small(t)
    a,b=ln_small(2)
    u=10**22
    return n+Fraction(lo*u//b,u),n-Fraction((-hi)*u//a,u)


def price_bounds(table,x,y):
    """Rigorous bit interval from trial prices for any finite nonzero table."""
    a,b=len(x),len(y)
    check(len(table)==a>0 and b>0 and all(len(row)==b for row in table),"shape")
    x,y=list(map(Fraction,x)),list(map(Fraction,y))
    total=sum(x)+sum(y)
    check(total>0 and min(x+y)>=0,"nonnegative nonzero prices")
    table=[[Fraction(v) for v in row] for row in table]
    mass=sum(map(sum,table))
    check(mass>0 and min(map(min,table))>=0,"nonnegative nonzero table")
    lo=hi=Fraction(0)
    r=[Fraction(0)]*a
    c=[Fraction(0)]*b
    for i,row in enumerate(table):
        for j,t in enumerate(row):
            if not t:
                continue
            p=t/mass
            z=(x[i]+y[j])/total
            check(z>0,"positive on support")
            lower,upper=log_bounds(1/z)
            lo+=p*lower
            hi+=p*upper
            r[i]+=p/z
            c[j]+=p/z
    u=max(r+c)
    check(u>=1,"dual averaging")
    lo=max(Fraction(0),lo-log_bounds(u)[1])
    check(lo<=hi,"consistent bounds")
    return lo,hi


def solve(table,steps=2500):
    """Price proposals via updating to the selected-endpoint distribution.

    The interval remains valid without a convergence assumption. Increase
    steps if a narrower interval is needed. Use price_bounds for custom inputs.
    """
    a,b=len(table),len(table[0])
    check(steps>=0 and all(len(row)==b and min(row)>=0 for row in table),"solver input")
    total=sum(map(sum,table))
    check(total>0,"positive mass")
    edges=[(i,a+j,float(z/total)) for i,row in enumerate(table) for j,z in enumerate(row) if z]
    w=[1/(a+b)]*(a+b)
    for _ in range(steps):
        new=[0.]*(a+b)
        for i,j,p in edges:
            z=w[i]+w[j]
            new[i]+=p*(w[i]/z)
            new[j]+=p*(w[j]/z)
        gap=max(abs(x-y) for x,y in zip(new,w))
        w=[max(x,1e-30) for x in new]
        if gap<1e-16:
            break
    prices=[max(1,round(v*10**17)) for v in w]
    return price_bounds(table,prices[:a],prices[a:])


def table_for_graph(k):
    return [[int(j in row) for j in range(10)] for row in same_spectra(k)]


def square_as_radical():
    """The two-copy example, in the order 00, 01, 10, 11 at each terminal."""
    table=[[int(i & j == 0) for j in range(4)] for i in range(4)]
    u=10**20
    root=Fraction(isqrt(7*u*u),u)
    a=(1+2*root)/18
    b=(4-root)/18
    return table,price_bounds(table,[a,b,b,0],[a,b,b,0])


def bracket(lo,hi,places=11):
    u=10**places
    l,r=lo*u//1,-((-hi)*u//1)
    check(0<=r-l<=1,"one unit at displayed precision")
    def fmt(x):
        return f"{x//u}.{x%u:0{places}d}"
    return [fmt(l),fmt(r)]


def entropy_checks():
    old,exact=square_as_radical()
    values=[]
    def record(label,table,h):
        interval=solve(table)
        check(max(interval[0],h[0])<=min(interval[1],h[1]),"independent prices agree")
        values.append([label,*bracket(*h)])
    record("1998, one",[[1,1],[1,0]],(Fraction(2,3),)*2)
    record("1998, two",old,exact)
    for k in (0,2,4):
        if k==0:
            x,y=[1]*8,[2,2]+[0]*8
        elif k==4:
            x,y=[0]*4+[1]*4,[2,2]+[0]*8
        else:
            u=10**20
            root=Fraction(isqrt(3*u*u),u)
            x=[0]*2+[2]*2+[3-root]*4
            y=[2*root]*2+[0]*8
        graph=table_for_graph(k)
        record("Eight rows, "+str(k),graph,price_bounds(graph,x,y))
    return values


def scaled_graphs(q):
    """Two uniform laws with identical marginals at growing dimensions."""
    check(q>=2,"dimension")
    n=q+q*q
    one=[[0]*n for _ in range(n)]
    two=[[0]*n for _ in range(n)]
    for i in range(q):
        for j in range(q):
            one[i][j]=1
            r=q+i*q+j
            one[r][r]=1
            two[i][r]=two[r][i]=1
    return one,two


def scaling_test():
    for q in (2,3,4,5,8,16):
        one,two=scaled_graphs(q)
        d=[q]*q+[1]*(q*q)
        w=[1]*q+[0]*(q*q)
        for table in (one,two):
            check(list(map(sum,table))==list(map(sum,zip(*table)))==d,"same marginals")
            check(sum(map(sum,table))==2*q*q,"same rank at helper")
        a=price_bounds(one,d,[0]*len(d))
        b=price_bounds(two,w,w)
        lo,hi=log_bounds(q)
        check(a[0]-b[1]<=hi/2 and lo/2<=a[1]-b[0],"predicted rate difference")
    return 6


def rational_qubits():
    """Compare the dual certificate with the binary entropy identity."""
    count=0
    for a,b,c,d in product(range(4),repeat=4):
        total=a+b+c+d
        if not total:
            continue
        x=Fraction(a,a+d) if a+d else Fraction(1,2)
        y=Fraction(b,b+c) if b+c else Fraction(1,2)
        bounds=price_bounds([[a,b],[c,d]],[x*y,(1-x)*(1-y)],[x*(1-y),y*(1-x)])
        lower=upper=Fraction(0)
        for z,r in ((a,a+d),(b,b+c),(c,b+c),(d,a+d)):
            if z:
                lo,hi=log_bounds(Fraction(r,z))
                lower+=z*lo/total
                upper+=z*hi/total
        check(max(lower,bounds[0])<=min(upper,bounds[1]),"two-qubit overlap")
        check(bounds[1]-bounds[0]<Fraction(1,10**18),"tight binary estimate")
        count+=1
    return count


def spectrum_gap_checks():
    """Lists of the smaller sizes per pattern for the scalable construction."""
    for q in (2,3,7):
        for n in range(1,21):
            gain=Fraction(0)
            for t in range(n+1):
                # The exponent of q in each dimension is an integer.
                aligned=n+t
                split=min(n+t,2*n-t)
                check(q**split==min(q**(n+t),q**(2*n-t)) and q**aligned==q**n*q**t,
                      "conditional dimensions")
                gain+=Fraction(comb(n,t)*(aligned-split),2**n)
            alternative=Fraction(n*comb(n-1,(n-1)//2),2**n)
            check(gain==alternative,"central binomial loss")
            if n==1:
                check(q**(n+1)*q**n>q**(2*n) and gain==Fraction(1,2),"one-block scaling")
    return 60


def auxiliary_example():
    """Equal optimal spectra can fail the simultaneous tail condition."""
    from itertools import combinations as choose
    x=[Fraction(j,40) for j in (10,3,6,1)]
    y=[Fraction(j,40) for j in (10,6,1,3)]
    def val(e):
        return x[e[0]]+y[e[1]]
    first=list(enumerate((0,1,2,3)))
    second=list(enumerate((0,2,3,1)))
    eta=sorted(map(val,first),reverse=True)
    check(eta==sorted(map(val,second),reverse=True),"same spectra")
    p={e:val(e)*Fraction((e in first)+(e in second),2) for e in set(first+second)}
    check(sum(p.values())==1,"matching mixture")
    chosen=[(0,0),(1,1),(2,3)]
    check(all(e in p and val(e)>=eta[1] for e in chosen)
          and len({i for i,j in chosen})==len({j for i,j in chosen})==3,"larger matching")
    # Exhaust every cover size and compute the upper concave envelope.
    hull=[]
    for r in range(5):
        h=max(sum((mass for (i,j),mass in p.items() if i in J or j+4 in J),Fraction(0))
              for J in choose(range(8),r))
        while len(hull)>=2:
            (a,s),(b,t)=hull[-2:]
            if (t-s)/(b-a)>(h-t)/(r-b):
                break
            hull.pop()
        hull.append((r,h))
    lam=[]
    for (a,s),(b,t) in zip(hull,hull[1:]):
        lam.extend([(t-s)/(b-a)]*(b-a))
    check(lam==[Fraction(j,10) for j in (5,2,2,1)],"envelope")
    def top(m):
        return sum(sorted([q*t for q in m.values()
                   for t in (Fraction(3,5),Fraction(2,5))],reverse=True)[:3])
    for eps in (Fraction(1,100),Fraction(1,1000),Fraction(1,10**6)):
        groups=[{e:val(e)/2 for e in M} for M in (first,second)]
        old=sum(map(top,groups))
        extra={}
        for e in chosen:
            delta=eps*val(e)
            next(m for m in groups if e in m)[e]-=delta
            extra[e]=delta
        groups.append(extra)
        check(all(min(m.values())>=0 for m in groups)
              and all(sum(m.get(e,0) for m in groups)==p[e] for e in p),"mass transferred")
        new=sum(map(top,groups))
        check(old==Fraction(127,200) and old-new==eps*Fraction(27,200),"strict tail gain")
    return dict(envelope=list(map(str,lam)),before=str(old),gain_per_unit="27/200")


def feedback_threshold():
    """Strict separation at R=118/125 by a rational matrix scaling."""
    x=Fraction(11,20)
    tr=(2-x)/(3*x*(1-x))
    det=1/(9*x*(1-x))
    L=Fraction(1233,200)
    check(tr==Fraction(580,297) and det==Fraction(400,891),"scaled singular data")
    check(L>tr and (L-tr)**3>27*det*L,"strict cubic bound")
    ratio=3*L/5
    check(ratio**125<2**236,"strict rate separation")
    return dict(trace=str(tr),product=str(det),upper=str(L),threshold="118/125")


def rank_boundary():
    """Cut and filter bounds for the transition, using integer word weights."""
    from math import prod
    checks=blocks=0
    for table,nmax in [(((4,3),(0,1)),8),(((3,4,0),(0,2,1),(0,0,6)),5)]:
        d=len(table)
        for n in range(1,nmax+1):
            D=d**n
            def kind(x):
                return (sum(x),tuple(x.count(i) for i in range(d)))
            words=sorted(product(range(d),repeat=n),key=kind)
            def weight(x,y):
                return prod(table[i][j] for i,j in zip(x,y))
            z=sorted([weight(x,x) for x in words],reverse=True)
            sizes=[]
            start=0
            while start<D:
                end=start+1
                while end<D and kind(words[end])==kind(words[start]):
                    end+=1
                size=end-start
                mass=sum(weight(x,y) for x in words[start:] for y in words[:end])
                check(mass==size*weight(words[start],words[start]) and mass>0,
                      "isolate exactly one type of the matching")
                sizes.append((size,mass))
                start=end
                blocks+=1
            for K in range(1,D+1):
                for L,W in sizes:
                    if L>D-K:
                        check(z[K-1]*(L-(D-K))<=W,"filter respects rectangle")
                checks+=1
            check(z[-1]==min(table[i][i] for i in range(d))**n,"last dimension")
    # Full size and geometric means for the rational three-cell example.
    p=Fraction(2*min(4,1),8)
    c=Fraction(2*isqrt(4*1),8)
    check(p==Fraction(1,4) and c==Fraction(1,2),"distinct success roots")
    return dict(targets=checks,types=blocks,full=str(p),near=str(c))


def delayed_gains():
    """Unnormalized capacities use rational q >= 2, clearing its denominator."""
    trials=[Fraction(j,4) for j in range(8,72)]+[Fraction(j) for j in (20,100,1000,10**6)]
    for q in trials:
        u,v=q.numerator,q.denominator
        table=[[v if i<2 and j<2 else u for j in range(3)] for i in range(3)]
        one=flow_test(table,3)
        w=list(product(range(3),repeat=2))
        edges=[(i,9+j,table[a][c]*table[b][d])
               for i,(a,b) in enumerate(w) for j,(c,d) in enumerate(w)]
        two=weighted_flow([1]*9,[1]*9,edges,9,(4*v+5*u)**2)
        check(one==12/(5*q+4) and two==48*(q+1)/(5*q+4)**2,"corner flows")
        check(two/one**2==(q+1)/3,"fixed-size unbounded ratio")
    # Integer test of the size threshold, independent of logarithm evaluation.
    for m in range(2,102):
        d=next(d for d in range(2,4*m) if 2*(d-1)**(m-1)>d**(m-1))
        check(2*(d-1)**m<=d**m,"threshold witness")
    return {"rational_flows":len(trials),"sizes":100}


def run():
    return dict(capacities=entropy_checks(),scaling=scaling_test(),flows=flow_suite(),
                replacement=auxiliary_example(),feedback=feedback_threshold(),boundary=rank_boundary(),
                merged=merged_tables(),delayed=delayed_gains(),
                diagonal_qubits=rational_qubits(),pattern_gaps=spectrum_gap_checks())


if __name__=="__main__":
    print(run())
