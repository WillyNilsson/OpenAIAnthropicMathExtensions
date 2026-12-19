"""Finite diagnostics for Offsets.md, no claim of an infinite estimate."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import check_golden as g
from collections import Counter

def sample():
    rows=[g.expansion(n) for n in range(641)]
    w=24
    data=[None]
    def collect(n,word):
        assert len(data)==n
        data.append(bytes(word))
    g.fast_windows(rows,r=w,observe=collect)
    wanted=4181
    print('row interval | distinct length-17 words at offsets 0 through J for J=0,1,2,4,8,16 | first full J')
    for n0,n1 in [(1,65536)]+[(2**j,2**(j+1)-1) for j in range(10,16)]:
        hit=set()
        results=[]
        first=None
        for offset in range(17):
            hit.update(data[n][w+offset-8:w+offset+9] for n in range(n0,n1+1))
            if len(hit)==wanted and first is None:first=offset
            assert len(hit)<=wanted
            if offset in (0,1,2,4,8,16):results.append(len(hit))
        print((n0,n1),results,first)
        if n0==1:assert results[0]==wanted
    print('nontrivial pairs and all ordered pairs at fixed radii, last dyadic block, offsets 0..16')
    for r in (2,4,6,8):
        hist=Counter(data[n][w+j-r:w+j+r+1] for n in range(32768,65536) for j in range(17))
        print(r,len(hist),sum(v*(v-1) for v in hist.values()),sum(hist.values())**2)
    # Check that every sufficiently long single band sample here contains the three short patterns.
    for p in (bytes([0,0]),bytes([0,1]),bytes([1,0])):
        good=[i for i in range(1,len(data)) if p in data[i][w:w+11]]
        gap=max(y-x-1 for x,y in zip([0]+good,good+[len(data)]))
        print('two-digit words',tuple(p),'rows with hit',len(good),'longest miss',gap)

def residue_diagnostic():
    # Keep both row and offset progressions to hold S constant modulo the ideal.
    q=2
    ideal=g.sub(g.power(g.GAMMA,q),g.ONE)
    N=abs(g.norm(ideal))
    assert N==11
    order=next(i for i in range(1,N+1) if g.key(g.phi(i),ideal)==g.key(g.ONE,ideal))
    shifted=set()
    phase=set()
    centered=set()
    for n in range(1,641,q):
        row=g.expansion(n)
        for j in range(0,order*4+1,order):
            p=2*n-1+j
            W=g.window(row,p,2)
            P=g.upper(row,p)
            S=g.scale(g.phi(-p),5**n)
            phase.add(g.key(S,ideal))
            H=g.key(P,ideal)
            shifted.add((W,H))
            if j==0:centered.add((W,H))
    assert len(phase)==1 and len(centered)<=len(shifted)<=13*N
    print('modulus, order, exact pairs, shifted pairs, possible pairs',q,order,len(centered),len(shifted),13*N)

def displacement_test():
    from math import prod
    # Positive generator of an ideal in this Euclidean ring is not needed.
    # Check the elementary log norm estimate using the integer product loss.
    norms=[0]+[g.norm(g.sub(g.power(g.GAMMA,q),g.ONE)) for q in range(1,513)]
    for Q in (100,200,300,400,500):
        selected=range(Q//2+1,Q+1-Q//100)
        numerator=prod(norms[q] for q in selected)
        denominator=prod(norms[d] for q in range(1,Q+1) for d in range(1,q) if q%d==0)
        assert numerator**32>denominator**32*5**(Q*Q)
    # Matrix quotient by the difference of two integral lifts.
    data=[]
    for k in range(1,1801):
        a,b=g.nearest(g.power(g.BETA,k)),g.nearest(g.power(g.BETA,k+1))
        data.append(g.sub((b,0),g.scale(g.BETA,a)))
    for s in (1,3,7,24,51):
        C=[g.sub(y,g.mul(g.power(g.GAMMA,s),x)) for x,y in zip(data,data[s:])]
        ideals=[g.sub(g.power(g.GAMMA,q),g.ONE) for q in range(10,21)]
        seen={}
        for value in C:
            assert abs(g.norm(value))<=30*5**s
            signature=tuple(g.key(value,B) for B in ideals)
            assert seen.setdefault(signature,value)==value
        print('displacement length, distinct',s,len(seen))

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    residue_diagnostic()
    displacement_test()
    sample()
