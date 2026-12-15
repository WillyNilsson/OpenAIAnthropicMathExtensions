"""Exact finite checks for Strip.md. No infinite complexity claim is tested."""
from itertools import combinations
from math import gcd,lcm,prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import check_golden as g

def multiplication():
    # Simulate the weak periods. Do not assume the hidden divisors equal q.
    periods=0
    injective=0
    for y in range(260,341):
        for shifts in combinations(range(9),5):
            qs=[y+i for i in shifts]
            ds=[q//gcd(q,6) for q in qs]
            assert all(d*d>=q for q,d in zip(qs,ds))
            D=lcm(*ds)
            assert D*prod(abs(i-j) for i,j in combinations(shifts,2))>=prod(ds)
            for x in (2,7,13):
                assert all((x*y+i*x)%d==0 for i,d in zip(shifts,ds))
                # All false candidates must differ by at least D.
                assert all(((x*y+D)+i*x)%d==0 for i,d in zip(shifts,ds))
                if D>14*y*y:
                    assert 0<=x*y<14*y*y and x*y-D<0 and x*y+D>14*y*y
                    injective+=1
                periods+=1
    assert injective>0
    print('weak-period products, unique by direct lcm test',periods,injective)
    # All small subsets of one residue progression with at least two successes.
    recovery=0
    for mask in range(1,1<<10):
        labels=[i for i in range(10) if mask>>i & 1]
        if len(labels)<2:continue
        for x in (3,17,28,63):
            y=x**4+labels[0]*x
            k=labels[-1]-labels[0]
            w0=x*y
            w1=x*(y+k*x)
            assert (w1-w0)==k*x*x
            assert k and (w1-w0)!=k*(x*x+1)
            recovery+=1
    print('square recoveries',recovery)

def algebra():
    def op(X):return X[1],5*(X[1]-X[0])
    def mirror(X):return -X[0],X[1]-5*X[0]
    def coord(X):return X[1]-2*X[0],-X[0]
    def U(X):return g.sub(g.scale(X,3),op(X))
    def V(X):return g.sub(g.scale(X,2),op(X))
    for X in ((1,0),(0,1)):
        assert mirror(mirror(X))==X
        assert mirror(op(mirror(X)))==g.sub(g.scale(X,5),op(X))
        assert U(V(X))==V(U(X))==X
        assert g.conj(coord(X))==coord(mirror(X))
        assert coord(V(X))==g.mul(g.phi(-1),coord(X))
        assert coord(U(X))==g.mul(g.PHI,coord(X))
    orig=g.sub(g.power(g.GAMMA,2),g.ONE)
    other=g.conj(orig)
    assert g.norm(orig)==g.norm(other)==11
    assert g.key(orig,other)!=(0,0)
    print('two conjugate ideals',orig,other,'norm 11, distinct')
    for j in range(-20,21):
        # The eigenvalue of V^j is (-phi)^j on (1,beta).
        c=g.scale(g.phi(j),(-1 if j%2 else 1))
        a,b=c[0]-2*c[1],c[1]
        assert g.add((a,0),g.scale(g.BETA,b))==c
        assert g.norm(c) in (-1,1)
    pairs=0
    for q in range(1,41):
        for r in range(1,8):
            low=3
            high=low+r*q
            div=g.sub(g.power(g.BETA,q),g.ONE)
            num=g.sub(g.power(g.BETA,high),g.power(g.BETA,low))
            quotient=g.sum_ring(g.power(g.BETA,low+i*q) for i in range(r))
            assert g.mul(quotient,div)==num
            assert g.mul(g.conj(quotient),g.conj(div))==g.conj(num)
            assert g.add(quotient,g.conj(quotient))[1]==0
            pairs+=1
    print('trace quotient comparisons',pairs)

def strips(rows):
    for radius,J in ((2,4),(4,6),(6,2),(8,8)):
        plus=set()
        minus=set()
        wide=set()
        checks=0
        for n in range(1,641):
            k=2*n-1
            d=rows[n]
            ext=g.window(d,k,radius+J)
            wide.add(ext)
            for j in range(-J,J+1):
                hit=g.window(d,k+j,radius)
                assert ext[J+j:J+j+2*radius+1]==hit
                plus.add(hit)
                minus.add(g.window(d,-k+j,radius))
                src=g.scale(g.phi(-k+j),5**n)
                dst=g.scale(g.phi(k-j),5**n)
                assert dst==g.scale(g.conj(src),1 if j%2 else -1)
                checks+=1
        assert len(plus)<=(2*J+1)*len(wide)
        print('radius, half-width, plus, minus, union, wide, checks',
              radius,J,len(plus),len(minus),len(plus|minus),len(wide),checks)

def growth(rows):
    # The horizon is 2^r, and here the offset menu is [-floor(r/2),floor(r/2)].
    # This is sampling, not an asymptotic lower bound.
    data=[None]
    g.fast_windows(rows,r=24,observe=lambda n,w:data.append(bytes(w)))
    print('radius, rows, exact, strip, containing center, equal unordered pairs')
    for r in range(6,17,2):
        J=r//2
        R=r+J
        exact=set()
        strip=set()
        contain=set()
        from collections import Counter
        hist=Counter()
        for w in data[1:(1<<r)+1]:
            big=w[24-R:25+R]
            contain.add(big)
            mid=w[24-r:25+r]
            exact.add(mid)
            hist[mid]+=1
            for i in range(2*J+1):strip.add(big[i:i+2*r+1])
        assert exact<=strip and len(strip)<=(2*J+1)*len(contain)
        print(r,1<<r,len(exact),len(strip),len(contain),sum(v*(v-1)//2 for v in hist.values()))

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    multiplication()
    algebra()
    rows=[g.expansion(n) for n in range(641)]
    strips(rows)
    growth(rows)
