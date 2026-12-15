"""Exact finite checks for Returns.md. Mesh sizes are deliberately much coarser than (1)."""
from itertools import combinations
from math import gcd,isqrt,lcm,prod
from collections import Counter, defaultdict

def points(N,levels):
    # beta=(5+sqrt(5))/2. Compute strict lower and upper dyadic endpoints.
    # beta^k=u+v*beta with v positive for k>=1, so a one-unit interval for
    # sqrt(5)*2^precision gives certified endpoints. No floating point.
    precision=2*N+128
    Q=1<<(precision+1)
    root=isqrt(5<<(2*precision))
    assert root*root<5<<(2*precision)<(root+1)**2
    u,v=0,1
    for k in range(1,N+2):
        lo=u*Q+v*((5<<precision)+root)
        hi=lo+v
        assert v>0
        m=(lo+Q//2)//Q
        assert m==(hi+Q//2)//Q
        bins=[]
        for B in levels:
            c=((lo-m*Q+Q//2)*B)//Q
            assert c==((hi-m*Q+Q//2)*B)//Q and 0<=c<B
            bins.append(c)
        yield m,bins
        u,v=-5*v,u+5*v

def powers(q):
    # rows of A^q
    a,b,c,d=1,0,0,1
    for _ in range(q):a,b,c,d=c,d,-5*a+5*c,-5*b+5*d
    return a,b,c,d

def cover(q,data,levels,N):
    a,b,c,d=powers(q)
    a-=1;d-=1
    det=a*d-b*c
    assert det>0
    cells=[defaultdict(Counter) for B in levels]
    samples=0
    for k in range(10*q*q,N+1):
        m,col=data[k-1]
        n,other=data[k]
        x=(d*m-b*n)%det
        y=(a*n-c*m)%det
        assert (a*x+b*y)%det==0 and (c*x+d*y)%det==0
        for hist,k1,k2 in zip(cells,col,other):hist[k1,k2][x,y]+=1
        samples+=1
    results=[]
    for hist in cells:
        mult=max(len(v) for v in hist.values())
        collapsed=samples-sum(len(v) for v in hist.values())
        periods=set()
        # Examine the fullest cell, with ties broken by ordered insertion.
        for u,v in combinations(max(hist.values(),key=len),2):
            x=(u[0]-v[0])%det
            y=(u[1]-v[1])%det
            assert x or y
            xx,yy=x,y
            for period in range(1,q+1):
                xx,yy=yy,(-5*xx+5*yy)%det
                if (xx,yy)==(x,y):break
            assert (xx,yy)==(x,y) and q%period==0
            periods.add(period)
        all_pairs=sum(sum(counts.values())**2 for counts in hist.values())
        same_pairs=sum(n*n for counts in hist.values() for n in counts.values())
        assert samples<=same_pairs<=all_pairs<=same_pairs*mult
        results.append((mult,collapsed,sorted(periods),all_pairs,same_pairs))
    return det,samples,results

def packing_test():
    for r in range(3,8):
        for a in range(1,151):
            for shifts in combinations(range(8),r):
                qs=[a+i for i in shifts]
                parts=[q//gcd(q,6) for q in qs]
                bound=prod(abs(i-j) for i,j in combinations(shifts,2))
                assert lcm(*parts)*bound>=prod(parts)
                for q,d in zip(qs,parts):
                    assert (a*a-(q-a)**2)%d==0
    print('Neighboring-modulus checks passed')

def translated_boxes(data,q=8,B=4096):
    # A finite analogue of Section 4. A quarter-width box in the finite
    # cover is used only for testing the packing and lifting identities.
    a,b,c,d=powers(q)
    a-=1;d-=1
    det=a*d-b*c
    G=set()
    # Enumerate ker D_q with a BFS under the two adjugate columns.
    todo=[(0,0)]
    while todo:
        x,y=todo.pop()
        if (x,y) in G:continue
        G.add((x,y))
        todo.extend([((x+d)%det,(y-c)%det),((x-b)%det,(y+a)%det)])
    assert len(G)==det
    subset=[(x,y) for x,y in G if x*4<det and y*4<det]
    cells={}
    for i in range(10*q*q-1,len(data)-1):
        col=(data[i][1][-1],data[i+1][1][-1])
        cells.setdefault(col,i+1)
    assert len(subset)*len(cells)>4*B*B
    # Use cell centers to exercise the exact pigeonhole argument.
    # Actual orbit positions differ by at most 1/(2B) per coordinate.
    positions={}
    for x,y in subset:
        for (u,v),index in cells.items():
            dest=(((2*u+1)*det+2*B*x)//(2*det)%B,((2*v+1)*det+2*B*y)//(2*det)%B)
            if dest not in positions:
                positions[dest]=(x,y,index,u,v)
                continue
            h,j,prev,h1,j1=positions[dest]
            if (h,j)==(x,y):continue
            dx,dy=h-x,j-y
            assert prev!=index and (dx or dy) and max(abs(dx),abs(dy))*4<det
            assert (a*dx+b*dy)%det==0 and (c*dx+d*dy)%det==0
            for gap,z in ((u-h1,dx),(v-j1,dy)):
                residue=(gap*det-z*B)%(det*B)
                assert min(residue,det*B-residue)<det
            print('packing sample',q,B,len(cells),len(subset),'pair',prev,index)
            return
    raise AssertionError('packing contradiction')


def partial_square_tests():
    count=0
    for L in range(2,12):
        for a in range(35,115):
            for i in range(26):
                q=L*a+i
                u=(i-L*a)%(L*L)
                for error in (-5,0,9):
                    p,rem=divmod(L*L*(a*a+error)+u*q-i*i,L*L)
                    assert rem==0 and p>0
                    assert (p-error)%q==0
                    assert error%gcd(p,q)==0
                    count+=1
    # All small sets exceeding the difference threshold.
    rectangles=0
    for F in range(5,14):
        for size in range(2,F+1):
            if size*(size-1)//2<=F:continue
            for labels in combinations(range(F),size):
                starts={}
                for x,y in combinations(labels,2):
                    d=y-x
                    if d in starts:
                        t=starts[d]
                        e=x-t
                        assert d>0 and e>0 and t+d+e==y
                        for n in (1,5,12):
                            h=t*n+1
                            delta=h*h-(h+d*n)**2-(h+e*n)**2+(h+(d+e)*n)**2
                            assert delta==2*d*e*n*n
                        rectangles+=1
                        break
                    starts[d]=x
                else:raise AssertionError('no equal differences')
    print('rescaled certificates',count,'equal-difference sets',rectangles)

def grid_tests():
    cases=0
    for N in range(1,13):
        for size in range(1,N+1):
            for S in combinations(range(N),size):
                delta={(x-y)%N for x in S for y in S}
                step=gcd(N,*delta)
                assert step*size<=N
                H={0}
                for _ in range((2*N+size-1)//size+1):
                    T={(x+y)%N for x in H for y in delta}
                    if T==H:break
                    H=T
                assert H==set(range(0,N,step))
                cases+=1
    for q in range(1,41):
        a,b,c,d=powers(q)
        a-=1;d-=1
        N=a*d-b*c
        assert N%5==1
        for step in range(1,8):
            if N%step:continue
            x,y=step*d,-step*c
            assert a*x+b*y==step*N and c*x+d*y==0
            assert (-5*(y*pow(-5,-1,N)))%N==y%N
            if q>=12:assert 0<max(abs(x),abs(y))<N//2
    print('grid subsets',cases,'matrix exponents',40)

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    packing_test()
    partial_square_tests()
    grid_tests()
    N=8192
    levels=[16,32,64,4096]
    data=list(points(N,levels))
    print('q, determinant, samples, (max distinct lifts, collapsed repeats, periods in a fullest cell, all box pairs, same-class pairs) for',levels[:3])
    for q in (1,2,4,8,12,16,20,24):
        print(q,*cover(q,data,levels[:3],N))
    translated_boxes(data)
