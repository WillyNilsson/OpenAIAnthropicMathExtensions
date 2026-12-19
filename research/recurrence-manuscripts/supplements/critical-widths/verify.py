"""Finite diagnostics for the research note. Standard Python 3.10+."""
from itertools import product
from pathlib import Path
from math import isqrt
import json

LIMIT = 1_000_000
T = 10**39
# The four coordinates at time n equal the indicated circle coordinates
# times T, with Euclidean error <= 2*n in each complex pair. The two
# transformations preserve Euclidean norm before the rounding step.
def hits():
    exponents = [(1,2),(2,3),(3,4),(4,5),(1,1)]
    out = {str(a)+'/'+str(b): [] for a,b in exponents}
    x,y,z,t = T,0,T,0
    exact1,exact2,s1,s2 = (1,0),(1,0),1,1
    for n in range(1,LIMIT+1):
        x,y = (3*x-4*y)//5,(4*x+3*y)//5
        z,t = (5*z-12*t)//13,(12*z+5*t)//13
        err=4*n
        v=abs(x+z-T)
        lo,hi=max(0,v-err),v+err
        if n<=2000:
            a,b=exact1
            c,d=exact2
            exact1=(3*a-4*b,4*a+3*b)
            exact2=(5*c-12*d,12*c+5*d)
            s1*=5
            s2*=13
            assert lo*s1*s2<=T*abs(exact1[0]*s2+exact2[0]*s1-s1*s2)<=hi*s1*s2
        # The common width constant in this test is 1/sqrt(2).
        if 2*n*lo**2>T*T:
            continue
        for a,b in exponents:
            # |F| < n^(-a/b) / sqrt(2)
            coef=2**b*n**(2*a)
            if coef*hi**(2*b)<T**(2*b):
                out[str(a)+'/'+str(b)].append(n)
            else:
                assert coef*lo**(2*b)>T**(2*b)
    return out

def difference_region():
    # 2K contains h*theta iff the two nonnegative half-angle cosines
    # sum to at least 1. Square only after the sign test.
    a,b,c,d,D1,D2=1,0,1,0,1,1
    out=[]
    for h in range(1,201):
        a,b=3*a-4*b,4*a+3*b
        c,d=5*c-12*d,12*c+5*d
        D1*=5
        D2*=13
        D=D1*D2
        p,q=a*D2,c*D1
        L=isqrt((D+p)*T*T//(2*D))+isqrt((D+q)*T*T//(2*D))
        assert L>=T or L+2<T
        test=p+q>=0 or 4*(D+p)*(D+q)>(p+q)**2
        assert test==(L>=T)
        if test:
            out.append(h)
    return out

def sample(values):
    S=set(values)
    progs=[]
    for i,a in enumerate(values):
        for j in range(i+1,len(values)):
            b=values[j]-a
            if a+5*b>LIMIT:
                break
            if all(a+r*b in S for r in (2,3,4,5)):
                progs.append([a,b])
    # Test all differences up to 200, with two distinct lower cutoffs.
    def diffs(lower):
        return [h for h in range(1,201) if any(n>=lower and n+h in S for n in values)]
    return dict(count=len(values),six_term=progs,differences_100=diffs(100),
                differences_10000=diffs(10000),values=values)

def widths():
    # A finite portion of the signed three-term test and a functional
    # subrelation using adjacent observations in increasing order.
    result=[]
    for X in (16,32,64,128):
        for affine in (0,1):
            high=[2**j+affine*j for j in range(X+2) if 2**j+affine*j>=X**2]
            # z = a+b-c, all slots high. Count the distinct z in [0,X].
            small={a+b-c for a,b,c in product(high,repeat=3) if 0<=a+b-c<=X}
            outputs=[2*a-b+1 for a,b in zip(high,high[1:]) if 0<=2*a-b+1<=X]
            if affine:
                start=(X**2-1).bit_length()
                assert outputs==list(range(start,X+1))
                assert set(z-1 for z in outputs)<=small
            else:
                assert small=={0} and set(outputs)=={1}
            result.append(dict(X=X,affine=affine,small=sorted(small),
                               distinct_outputs=len(set(outputs))))
    return result

def main():
    H=hits()
    reg=difference_region()
    print('Difference region among h=1..200:',len(reg))
    curves={key:sample(values) for key,values in H.items()}
    for key,v in curves.items():
        print(key,'hits',v['count'],'progressions',len(v['six_term']),
              'distinct gaps <= 200 above 100 and 10000:',
              len(v['differences_100']),len(v['differences_10000']))
    rows=widths()
    print('Number of adjacent-pair outputs for X=16,32,64,128 by weight:')
    for a in (0,1):
        print(a,[r['distinct_outputs'] for r in rows if r['affine']==a])
    payload=dict(cutoff=LIMIT,curves=curves,difference_region=reg,widths=rows)
    Path('examples.json').write_text(json.dumps(payload,indent=2,sort_keys=True)+'\n')

if __name__=='__main__':
    main()
