"""Finite checks for the synchronized projection proposal, standard library only."""
from itertools import product, combinations
from bisect import bisect_left, bisect_right
from math import isqrt

def recover():
    count=0
    for a,b in combinations(range(2,12),2):
        for j in range(120):
            x=a**j+b**j
            y=a**(j+1)+b**(j+1)
            assert b*x-y==(b-a)*a**j
            assert y-a*x==(b-a)*b**j
            z=lambda i:b**i+i*a**i
            diff=lambda i:z(i+1)-b*z(i)
            assert diff(j)==((a-b)*j+a)*a**j
            assert diff(j+1)-a*diff(j)==a*(a-b)*a**j
            count+=1
    return count

def exclusions():
    # Exhaust every unary support and forbidden subset on eight positions.
    # Split the latter between two masks and include all closed subintervals.
    N=8
    sets=[{j for j in range(N) if i>>j&1} for i in range(1<<N)]
    count=0
    for U in sets:
        seq=sorted(U)
        for mask in sets:
            left={x for x in mask if x%2==0}
            right=mask-left
            # Deliberately allow an overlap of the two exclusion predicates.
            if 0 in left:right.add(0)
            candidates=set()
            for group in (left,right):
                for w in group:
                    i=bisect_right(seq,w)
                    if i<len(seq):candidates.add(seq[i])
            allowed=sorted(U-(left|right))
            for lo in range(N):
                cands=candidates.copy()
                p=bisect_left(seq,lo)
                if p<len(seq):cands.add(seq[p])
                valid=sorted((cands&U)-(left|right))
                i,j=bisect_left(allowed,lo),bisect_left(valid,lo)
                x=allowed[i] if i<len(allowed) else N
                y=valid[j] if j<len(valid) else N
                # Equality of minima is equivalent to agreement for all upper bounds.
                assert x==y,(lo,U,mask,x,y)
                count+=N-lo
    return count

def mask_join():
    # Positive anchors and two negatives. The two masks may be witnessed
    # by different candidates. Also exercise the inactive order-mask case.
    N=5
    sets=[{j for j in range(N) if i>>j&1} for i in range(1<<N)]
    count=0
    for anchor in sets:
        baseline=min(anchor,default=0)
        for neg1,neg2 in product(sets,repeat=2):
            a=bool(neg1&anchor)
            b=bool(neg2&anchor)
            for u in range(-1,N+1):
                change=any((x<=u)!=(baseline<=u) for x in anchor)
                if change:assert min(anchor)<=u<=max(anchor)
                expected=any(x<=u for x in anchor-neg1-neg2)
                seen=any((x<=u if change else baseline<=u)
                         and (not a or x not in neg1) and (not b or x not in neg2)
                         for x in anchor)
                assert seen==expected
                count+=1
    return count

def f(n):
    # floor(n log_2 3) on the nonnegative indices used here
    return (3**n).bit_length()-1

def g(n):
    # floor(n log_3 2) by exact integer comparisons
    lo,hi=0,n+1
    while lo+1<hi:
        m=(lo+hi)//2
        if 3**m<=2**n:lo=m
        else:hi=m
    return lo

def paths():
    count=0
    for x in range(200):
        for y in range(200):
            assert (f(x)<=y)==(3**x<2**(y+1))
            assert (g(y)>=x)==(f(x)<y or x==y==0)
            assert (g(f(x))==x-1 if x else g(f(x))==0)
            count+=1
    return count

def quadratic():
    # rho=(5+sqrt(5))/2, conjugate beta=(5-sqrt(5))/2, both > 1.
    # A+B*rho is represented by (A,B). Work entirely with integers.
    coeff=[(1,0)]
    for _ in range(100):
        a,b=coeff[-1]
        coeff.append((-5*b,a+5*b))
    def trace(v):return 2*v[0]+5*v[1]
    def sign(v):
        a,b=2*v[0]+5*v[1],v[1]
        if b==0:return (a>0)-(a<0)
        if b<0:return -sign((-v[0],-v[1]))
        return 1 if a>=0 or 5*b*b>a*a else -1
    for n in range(99):
        for j in (0,1):
            assert coeff[n+2][j]-5*coeff[n+1][j]+5*coeff[n][j]==0
        assert trace(coeff[n+2])-5*trace(coeff[n+1])+5*trace(coeff[n])==0
    # A near-cancellation with a varying integer can reverse the sign.
    # It must not be discarded by an unrestricted leading-term heuristic.
    for a,b in coeff[1:]:
        above=(2*a+5*b+isqrt(5*b*b))//2+1
        assert sign((a-above,b))<0<trace((a,b))-above
    return 99,100

def bottom_block():
    # A cutoff below a freely varying parameter does not certify high dominance.
    count = 0
    for m in range(2, 101):
        param = 2**m + 1
        height = param.bit_length()
        for i in range(1, m):
            terms = [(m, 2**m), (height, -param), (i, 2**i)]
            old_high = sum(v for h, v in terms if h >= m)
            bottom = sum(v for h, v in terms if h <= height)
            assert old_high == -1 and bottom == 2**i - 1 > 0
            # Above the input, a separate nonzero high group can dominate.
            for sign in (-1, 1):
                high = sign * 2**(height+2)
                assert sign*(high+bottom) > 0
            count += 1
    assert count == 4950
    return count

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    for test in (recover,exclusions,mask_join,paths,quadratic,bottom_block):
        print(test.__name__,test())
