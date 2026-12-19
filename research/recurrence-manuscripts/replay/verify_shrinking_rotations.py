"""Finite checks for shrinking-rotations. Run with Python 3.11+ and assertions enabled."""
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")
from pathlib import Path
import math, json, itertools
from fractions import Fraction
M=10**36
def around(x):
    j=round(x)
    assert abs(x-j)<=Fraction(1,2)
    return j
def grid(P,K):
    # successive convergents of P/M, including zero
    a,c=P,M
    h,p,k,q=1,0,0,1
    while q<K:
        d,r=divmod(c,a)
        a,c=r,a
        h,p,k,q=p,h+d*p,q,k+d*q
    return p,q

def hits(angle,b,limit):
    assert b==1
    P=around(M*angle)
    # Strictly enclosing constants for 1/(2 pi)
    lo=15915494309
    # The classical bounds 3.14159265358 < pi < 3.14159265360
    # suffice for the following coarse enclosure.
    assert 2*314159265360*lo < 10**22 < 2*314159265358*(lo+1)
    direct=0
    data=[]
    for j in range(limit):
        N=1<<j
        K=1<<(j//(2*b))
        p,q=grid(P,K)
        assert math.gcd(p,q)==1 and abs(q*P-p*M)*q<=M
        inv=pow(p,-1,q)
        # Within each q-block the distance to the translated rational
        # grid is <1/q+2N/M. The search radius is at most 1/(6K).
        assert 2*N*q<M
        J=3+q//(6*K)
        for u in range(N,2*N,q):
            center=-(u*P*q//M)
            for i in range(-J,min(J+1,q-J)):
                n=u+((center+i)*inv)%q
                if n>=2*N:continue
                l,y=divmod(n*P+M//2,M)
                y=abs(y-M//2)
                if (y-n)*6*K>M:continue
                # arcsin(x)/x lies between 1 and (1-x^2)^(-1/2).
                # Require conclusive integer inequalities at every candidate.
                if ((y+n)*10**11)**2*n < (lo*M)**2:
                    ok=True
                elif ((y-n)*10**11)**2*(4*n-1)>4*((lo+1)*M)**2 and y>n:
                    ok=False
                else:
                    # Lower bound for sin(pi * distance) near the cutoff.
                    z=Fraction(314159265358*(y-n),10**11*M)
                    assert 0<z<1 and 4*n*(z-z**3/6)**2>1
                    ok=False
                if ok:
                    assert 2*(y+n)<M
                    data.append((n,l))
    data.sort()
    assert all(v[0]>u[0] for u,v in zip(data,data[1:]))
    return data,direct


def recover(colors):
    # Return the last zero before the next gap 2 or 3, labelled by that gap.
    pending=None
    reported=[]
    for i,(a,b) in enumerate(zip(colors,colors[1:])):
        gap=(b-a)%5
        if gap==0:pending=i
        elif gap in (2,3) and pending is not None:
            reported.append((pending,i,'+' if gap==2 else '-'))
            pending=None
    return reported

def rotation_test(lengths,limit):
    # Convert the step stream to its angle by inverting each subtraction.
    # After the finite instructions, use the fixed point of AB.
    E='A'+''.join('A'*5+'AB'*l for l in lengths)
    scale=10**55
    h=math.isqrt(5*scale*scale)
    x=Fraction(h-scale,2*scale)
    # This underestimates the golden tail by < 1/(2*scale).
    # Inverse steps preserve [0,1] and are 1-Lipschitz there.
    # Rounding to 1/M therefore leaves total error below 1/M.
    for bit in reversed(E):
        x=1/(2-x) if bit=='A' else x/(1+x)
    data,_=hits(x,1,limit)
    reports=recover([n%5 for n,_ in data])
    expected=[]
    # Independent reference, accumulating integer lattice basis times
    s=t=1
    for j,ch in enumerate(E):
        if j==1 or (j>1 and E[j-1]=='B'):
            if E[j:j+5]=='AAAAA':
                expected.append((s+3*t,'+' if t%5==1 else '-'))
        if ch=='A':s+=t
        else:t+=s
    recorded=[(data[i+1][0]-data[i][0],v) for i,k,v in reports]
    return dict(lengths=lengths,limit=(1<<limit)-1,hits=len(data),expected=expected,
           recorded=recorded,observed_times=[data[i][0] for i,k,v in reports])


ID=(1,0,0,1)
A=(1,0,1,1) # acts on the right, (s,t) A = (s+t,t)
B=(1,1,0,1)
def mul(g,h,m):
    a,b,c,d=g
    x,y,z,t=h
    return tuple(i%m for i in (a*x+b*z,a*y+b*t,c*x+d*z,c*y+d*t))
def power(g,n,m):
    h=ID
    while n:
        if n&1:h=mul(h,g,m)
        g=mul(g,g,m)
        n//=2
    return h
def order(g,m):
    h=g
    for j in range(1,m**4+1):
        if h==ID:return j
        h=mul(h,g,m)
    raise AssertionError
def matrices(m):
    Z=power(A,5,m)
    P=mul(A,B,m)
    V=mul(Z,P,m)
    return P,Z,V,mul(V,Z,m)
def check_cycles():
    # Compute simultaneous period choices for a finite set of moduli.
    result=[]
    K=H=2
    for m in range(2,33):
        P,Z,V,R=matrices(m)
        periods=[order(g,m) for g in (P,Z,V,R)]
        H=math.lcm(H,periods[0])
        K=math.lcm(K,*periods[1:])
        for r in range(2,m+1):
            p,z,v,w=matrices(r)
            for d in (0,1):
                for L in (H*m+d,H*(m+1)+d):
                    assert mul(z,power(p,L,r),r)==(z,v)[d]
            for g in (v,w):
                assert mul(power(z,K,r),power(g,K,r),r)==ID
        result.append(dict(m=m,orders=periods,K=K,H=H))
    return result
def sign_check():
    words=0
    reports=0
    for bits in itertools.product((0,1),repeat=8):
        s,t=2,1
        signs=''
        for bit in bits:
            d='0'*6+('1','10')[bit]*6
            for char in d:
                assert t in (1,4) and s==2*t%5
                signs+='+' if t==1 else '-'
                # Every stage contributes every support symbol in this
                # finite simulation. Interleave repeats in reverse order.
                letters=[]
                for ch in 'AAAAA'+'AB'*(2+int(char)):
                    v=[s,t,(s+t)%5]
                    letters+=v+v[::-1]
                    s,t=((s+t)%5,t) if ch=='A' else (s,(s+t)%5)
                c=[0]
                for x in letters:c.append((c[-1]+x)%5)
                assert [z for i,j,z in recover(c)]==[signs[-1]]
            assert (s,t)==(2,1)
        out=[int(signs[j+1]=='-') for j in range(3,len(signs))
             if signs[j-3:j+1]=='+++-']
        assert out==list(bits)
        words+=1
        reports+=len(out)
    return dict(words=words,decoded_bits=reports)
if __name__=="__main__":
    result=dict(cycles=check_cycles(),codes=sign_check())
    examples=[rotation_test(ls,34) for ls in [[1]*8,[2,1,1,2,1,2]]]
    for r in examples:
        print(r,flush=True)
        a,b=r['expected'],r['recorded']
        assert len(b)>=3 and b==a[2:2+len(b)]
    result['hits']=examples
    print(result['cycles'][-1],result['codes'])
    assert [r['hits'] for r in examples]==[83445,83448]
    assert result['codes']==dict(words=256,decoded_bits=2048)
    assert result['cycles'][-1]['orders']==[24,32,8,24]
    assert [len(r['recorded']) for r in examples]==[4,3]
