"""Finite checks for hidden-indices. Run with Python 3.11+ and assertions enabled."""
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")
from fractions import Fraction as F
from math import isqrt, gcd
from random import Random
from itertools import product
import json
from pathlib import Path
rng=Random(17017)

def err(x):
    return x-round(x)

def conv(a):
    p,q,r,s=0,1,1,0
    for d in a:
        p,r,q,s=d*p+r,p,d*q+s,q
    return p,q,r,s

def step(alpha,N):
    x=alpha
    p,q,r,s=0,1,1,0
    while True:
        t=1/x
        d=int(t)
        if d*q+s>N:return q
        p,r,q,s=d*p+r,p,d*q+s,q
        x=t-d
        if not x:return q

def guards():
    counts=[0,0,0]
    A=16;D=2**20;B=8*D
    for case,j in product(range(3),range(60)):
        T=4**(10+j%17)
        ds=[rng.randint(2,7)]
        while conv(ds)[1]<isqrt(T):ds.append(rng.randint(1,6))
        p,h,r,s=conv(ds)
        assert h<A*isqrt(T) and abs(p*s-h*r)==1
        target=[A*isqrt(T),2*T,128*B*T*T][case]
        P,Q,_,_=conv(ds+[(target+h-1)//h])
        theta=F(3*P+p,3*Q+h)
        assert abs(h*theta-p)<F(1,Q) and Q>=A*isqrt(T)
        if case<2:
            assert Q<=4*B*T and (Q<=T//2)==(case==0)
            beta=F(rng.randrange(1,10**9),10**9)
            # Rational translated grid for the block beginning at T.
            k=round(Q*(beta-T*theta))
            n=T+(k*pow(P,-1,Q))%Q
            assert abs(err(n*theta-beta))<F(2,Q)
        else:
            assert Q>4*B*T
            u=D*T+rng.randrange(T)
            v=u+((2*u+h-1)//h)*h
            beta=u*theta+F(2,isqrt(D*T))
            assert 2*u<=v<=B*T
            eu,ev=err(u*theta-beta),err(v*theta-beta)
            assert eu*eu*u<=9
            # Use two errors within the prescribed outer bound.
            if ev*ev*v>9:
                beta=u*theta+F(3,2*isqrt(u))
                eu,ev=err(u*theta-beta),err(v*theta-beta)
            assert eu*eu*u<=9 and ev*ev*v<=9
            assert h*(ev-eu)==(v-u)*(h*theta-p)
            n=T+(u-T)%h
            for z in (n,n+h):
                assert err(z*theta-beta)==eu+F(z-u,v-u)*(ev-eu)
        assert n>=T and n+h<=(4*B+3)*T
        for z in (n,n+h):assert err(z*theta-beta)**2*z<1
        counts[case]+=1
    return counts

def units():
    count=0
    for j in range(10,21):
        q=2**(8*j)
        for t in (4*j,5*j,6*j,7*j,8*j):
            L=2**t
            M=2**min(7*j,max(t,5*j))
            for _ in range(5):
                p=rng.randrange(1,q,2)
                assert gcd(p,q)==1
                theta=F(p,q)+F(1,3*q*q)
                b=step(theta,isqrt(L**3))
                assert b*b<=L**3 and err(b*theta)**2*L**3<=4
                for unit,scale in [(b,L),(b,M),(q,M),(q,2**(6*j))]:
                    assert 1000*unit<=scale**2
                    assert 1000*abs(err(unit*theta))*scale<=1
                count+=1
    return count

def scalars():
    count=0
    for d,repeat in product(range(2,7),range(100)):
        b=rng.randint(1,1000); q=rng.randint(1,1000); h=rng.randint(1,1000)
        # Ordinary outputs of calls on known token roots.
        level=7
        cap=rng.choice([1,1,2,3,101,10**10])
        a=rng.randint(-6*cap,6*cap)
        k=(1 if a>=0 else -1)*(abs(a)//level)
        e=a-level*k
        assert abs(k)<=cap and abs(e)<level
        r=rng.randint(-10**6,10**6)
        assert (r*q)*b**(d-1)==q*(r*b)*b**(d-2)
        ordinary=level*(r*b)*(k*h)*b**(d-2)+e*(r*b)*h*b**(d-2)
        assert ordinary==r*a*h*b**(d-1)
        # Arbitrary token roots must still mean the SAME rational in both readings.
        l=rng.randint(-999,999)
        s=rng.randint(-999,999)
        W=h*rng.randrange(1,10**9)
        rational=level*F(l,h)+e
        assert (level*l+e*h)*(W//h)==rational*W
        assert (level*l+e*h)*s*b**(d-2)==F(s,b)*rational*h*b**(d-1)
        count+=1
    return count
out=dict(pair_cases=guards(),unit_cases=units(),scalar_cases=scalars())

def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return v

def nonsingular(seq,prime=10**9+7):
    n=17
    matrix=[[seq[i+j]%prime for j in range(n)] for i in range(n)]
    for j in range(n):
        k=next(i for i in range(j,n) if matrix[i][j])
        matrix[j],matrix[k]=matrix[k],matrix[j]
        inverse=pow(matrix[j][j],-1,prime)
        for i in range(j+1,n):
            c=matrix[i][j]*inverse%prime
            matrix[i]=[(a-c*b)%prime for a,b in zip(matrix[i],matrix[j])]
    return n

def check17():
    pol=[1]
    for factor in [[-1,1]]*3+[[1,1]]*3+[[-5,1]]*2+[[5,1]]+[[625,0,-30,0,1]]*2:
        pol=mul(pol,factor)
    assert len(pol)==18 and pol[-1]==1
    for bit in (0,1):
        seq=[]
        x,y=1,0
        for t in range(500):
            v=5**t+2*t*(x-5**t)
            a=5**t*v+t*t
            seq.extend([a,5*a+bit*t*t])
            assert v%2==1 and seq[-1]-5*seq[-2]==bit*t*t
            x,y=3*x-4*y,4*x+3*y
        assert nonsingular(seq)==17
        for i in range(len(seq)-17):
            assert sum(a*b for a,b in zip(pol,seq[i:i+18]))==0
    return {"terms_per_sequence":1000,"updates_per_sequence":983,"ranks_mod_1000000007":[17,17]}

assert out==dict(pair_cases=[60]*3,unit_cases=275,scalar_cases=500)
out['recurrences']=check17()
print(json.dumps(out,sort_keys=True))
