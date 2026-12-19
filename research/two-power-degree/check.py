"""Finite diagnostics for One jump for two sets of powers. Python 3.11+, no packages.
These calculations do not use or certify the unbounded Diophantine estimates."""
from bisect import bisect_right
from itertools import product, combinations_with_replacement

def small(x, unit, k, H):
    # x < (kH + sqrt(2))*unit, exactly
    delta = abs(x) - k*H*unit
    return delta <= 0 or delta*delta < 2*unit*unit

def points(a,b,M):
    bins=[a**i for i in range(M+2)]
    out=[]
    for base in (a,b):
        x=1
        while x < bins[-1]:
            out.append((bisect_right(bins,x)-1,x))
            x*=base
    return sorted(out)

def cut_check(a,b,M,R=4,k=3,H=1):
    # Here every summand is bounded by the horizon M. Compute the exact
    # finite good bits from high sums, including repeated slots and zeros.
    pts=points(a,b,M)
    weighted=[(i,x*c) for i,x in pts for c in range(-H,H+1) if c]
    min_by_low=[None]*(M+1)
    tests=0
    for length in range(1,k+1):
        for terms in combinations_with_replacement(weighted,length):
            lo=terms[0][0]
            total=abs(sum(x for i,x in terms))
            if total and (min_by_low[lo] is None or total<min_by_low[lo]):
                min_by_low[lo]=total
            tests+=1
    cuts=[]
    for t in range(1,M+1):
        if all(v is None or not small(v,a**t,k,H) for v in min_by_low[t+R:]):
            cuts.append(t)
    # Sentinel in block zero. Force both signs, exact zeros and mixed slots.
    signs=lambda x:(x>0)-(x<0)
    table=[(bisect_right(cuts,i),x) for i,x in weighted]
    splits=cases=0
    for length in range(1,k+1):
        for terms in combinations_with_replacement(table,length):
            sums=[0]
            prev=0
            for block,x in terms:
                if block-prev>R:sums.append(0)
                sums[-1]+=x
                prev=block
            splits+=len(sums)>1
            rest=next((v for v in reversed(sums[1:]) if v),0)
            for constant in (-a,0,a):
                expected=signs(constant+sum(sums))
                predicted=signs(rest or (sums[0]+constant))
                assert expected==predicted,(a,b,terms,constant,sums)
                cases+=1
    assert splits>0
    return tests,cases,splits

def distant(a=2,b=3,R=4):
    # Find a real obstruction to trusting a short search horizon.
    for t in range(2,451):
        hits=[]
        for i in range(t+R,t+31):
            x=a**i
            y=1
            while y*b<=x:y*=b
            for z in (y,y*b):
                if z>=a**(t+R) and x!=z and small(x-z,a**t,2,1):
                    d=0
                    while a**(t+d+1)<=max(x,z):d+=1
                    hits.append((d,i,z,abs(x-z)))
        if hits and min(hits)[0]>=10:
            d,i,z,diff=min(hits)
            j,y=0,z
            while y>1:
                assert y%b==0
                y//=b
                j+=1
            assert 0<diff==abs(a**i-b**j)
            # Same-base differences are divisible by a high power.
            # Cross-base non-neighbors cannot be closer than the neighbors tested.
            return t,d,i,j,diff
    raise AssertionError('no delayed cancellation in this finite search')

def finite_graph():
    # All complete three-state binary automata and all periodic words with
    # a displayed period of length 1..5. Check every possible prefix state.
    Q=range(3)
    runs=sync=0
    for trans in product(product(Q,repeat=2),repeat=3):
        for length in range(1,6):
            for word in product((0,1),repeat=length):
                images=tuple(Q)
                seen=set()
                t=0
                row=[]
                while (t%length,images) not in seen:
                    seen.add((t%length,images))
                    images=tuple(trans[q][word[t%length]] for q in images)
                    t+=1
                    row.append((t,images))
                wlen,im=min(row,key=lambda pair:len(set(pair[1])))
                I=set(im)
                for q in I:
                    # Actual recurrent states by cycle detection on the product.
                    path=[]
                    index={}
                    s=q
                    i=wlen
                    while (i%length,s) not in index:
                        index[i%length,s]=len(path)
                        path.append(s)
                        s=trans[s][word[i%length]]
                        i+=1
                    actual=set(path[index[i%length,s]:])
                    assert set(path)==actual
                    runs+=1
                # Check return permutations for both overlapping and other copies.
                for delta in range(1,2*length+1):
                    if any(word[(j+delta)%length]!=word[j%length] for j in range(wlen)):
                        continue
                    check=set(I)
                    for j in range(wlen,wlen+delta):
                        check={trans[s][word[j%length]] for s in check}
                    assert check==I
                    sync+=1
    return runs,sync

def interlace(a,b):
    f=[2*a**(j//2) if j%2==0 else 2*b**(j//2)+1 for j in range(106)]
    assert all(f[j+6]-(1+a+b)*f[j+4]+(a+b+a*b)*f[j+2]-a*b*f[j]==0
               for j in range(100))
    assert {x//2 for x in f if x%2==0}=={a**i for i in range(53)}
    assert {(x-1)//2 for x in f if x%2==1}=={b**i for i in range(53)}

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    for a,b in [(2,3),(2,5),(4,6),(6,12)]:
        interlace(a,b)
        print((a,b),'lists, signs, splits',cut_check(a,b,24))
    print('first delayed witness (t, d, i, j, difference)',distant())
    print('recurrent state and synchronization checks',finite_graph())
