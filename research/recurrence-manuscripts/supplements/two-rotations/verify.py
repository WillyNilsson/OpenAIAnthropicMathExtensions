"""Exact example for the unlabelled union with r=1. Python 3.10+, standard library.
Run without -O. unit.json supplies integer data only. No floating point tests.
"""
from pathlib import Path
from math import gcd, isqrt
from itertools import product
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
B=10**1100
def ceil(a,b):
    return -((-a)//b)

def atan_inv(n):
    """Integer bounds for B*atan(1/n), alternating series with outward rounding."""
    s=0
    j=0
    power=n
    while True:
        t=B//(power*(2*j+1))
        if not t:
            return s-j-1, s+j+1
        s += (-1)**j*t
        j += 1
        power *= n*n

p,q=atan_inv(5)
r,s=atan_inv(239)
pil,pih=16*p-4*s,16*q-4*r
a,b=atan_inv(2)
c,d=atan_inv(8)
# Arguments in turns, using atan(2/3)=atan(1/2)+atan(1/8).
theta=[(a*B//pih,ceil(b*B,pil)),((a+c)*B//pih,ceil((b+d)*B,pil))]
w=isqrt(1025*B*B)
# f(t)=asin(sqrt(1025/(4t)))/pi. g(t)=c0/sqrt(t), c0=sqrt(1025)/(2*pi).
cl=w*B//(2*pih)
ch=ceil((w+1)*B,2*pil)

def cubert(a):
    x=1<<ceil(a.bit_length(),3)
    while True:
        y=(2*x+a//(x*x))//3
        if y>=x:
            return x
        x=y

def last_pair(limit):
    """Seeds only. The direction at each resulting step is certified below."""
    n,m=sum(theta[0]),2*B
    p0,p1,q0,q1=0,1,1,0
    while m:
        u,n,m=n//m,m,n%m
        if q0+u*q1>limit:
            return (q1,p1),(q0,p0)
        q0,q1=q1,q0+u*q1
        p0,p1=p1,p0+u*p1
    raise AssertionError("precision exhausted")

def add(v,w,k=1):
    return (v[0]*k+w[0],v[1]*k+w[1])

M=6
certs={}
def select(j,pair):
    """Check all offsets in [0,M*q] by enclosures over the entire interval."""
    q,p=pair
    if (j,q,p) in certs:
        return q
    a,b=theta[j]
    assert q>0 and gcd(q,p)==1
    # Change signs to make theta-p/q negative.
    if q*a>p*B:
        p=-p
        a,b=-b,-a
    el,eh=p*B-q*b,p*B-q*a
    assert 0<el<=eh<B//2
    # Work with B*q*F(v). Locate a point just beyond the minimum.
    g=lambda v:isqrt((q*cl)**2//v)
    val=lambda v:g(v)+el*v
    T=cubert((q*cl)**2//(4*el**2))
    k=ceil(val(T),B)
    goal=k*B+B//8
    # Newton iterations for g(v)+el*v=goal to the right of T.
    v=T+2*isqrt(T*(goal-val(T))//el)+2
    for _ in range(40):
        diff=val(v)-goal
        if diff<=0:
            break
        der=2*v*el-g(v)
        assert der>0
        v-=max(1,2*v*diff//der)
    t=v+(pow(p,-1,q)*k-v)%q
    L,R=t-M*q,t+(M+2)*q
    assert L>1025
    def g_hi(x):
        return isqrt((q*ch)**2//x)+1
    def top(x):
        # y <= asin(y) <= y*(1+y^2) for 0 <= y <= 1/2.
        return ceil(g_hi(x)*(4*x+1025),4*x)
    assert g(R)>B and 8*top(L)<B*q
    # Lower tangent at L to the convex g term, with el*v added.
    low=g(L)+el*L+min(0,(R-L)*(2*L*el-g_hi(L))//(2*L))
    # Convexity of f gives the upper bound from the endpoints.
    high=max(top(x)+eh*x for x in (L,R))
    assert k*B<low<=high<k*B+B//4
    assert (p*t-k)%q==0
    # Exclude two hits of the other angle at a fixed signed offset.
    a,b=theta[1-j]
    for m in (q,2*q):
        h=m*a//B
        assert min(m*a-h*B,(h+1)*B-m*b)*q>2*top(L)
    certs[j,q,p]=dict(angle=j+1,step=q,numerator=p,first=t,intercept=k,
                      margin_millionths=min(low-k*B,k*B+B//4-high)*10**6//B)
    return q

def progression(a,i):
    return [t*a for t in range(i+1)]

def near(a,b,i,j):
    A=progression(a,i)
    C=progression(b,j)
    pairs=[(u,v) for u in A for v in C if 3*abs(u-v)<min(a,b)]
    return len(pairs)==len(A)==len(C) and len({u for u,v in pairs})==len(A) and len({v for u,v in pairs})==len(C)

def sumtest(a,b,i,j,l):
    c=a+b
    if i*a+j*b!=l*c:
        return False
    return (set(progression(c,l)) & (set(progression(a,i)) | set(progression(b,j))))=={0}

def witness():
    data=json.loads(Path("unit.json").read_text())
    bases,coeffs=data["bases"],data["coeffs"]
    size=len(bases)
    assert len(coeffs)==size*2
    R=[10**(159+6*i) for i in range(size)]
    groups=[]
    for i,(v,w) in enumerate(bases):
        a,b=coeffs[2*i:2*i+2]
        K,L=R[i]//v[0],R[i]//w[0]
        g=[select(i%2,x) for x in (add(v,w,K+a),add(v,w,K),add(w,v,L+b),add(w,v,L))]
        groups.append(g)
    links=[]
    sums=[]
    for i in range(size-1):
        v,w=last_pair(R[i]//10**4)
        q=select(0,v)
        for j in [i,i+1]:
            z=add(v,w,R[j]//q)
            b=select(0,z)
            assert select(0,add(v,z))==q+b
            sums.append((q,b))
            links.append((b,groups[j][0]))
        if i==0:
            Q,H=v,w
    q,h=select(0,Q),select(0,H)
    assert select(0,add(Q,H))==q+h
    sums.append((q,h))
    links += [(g[0],b) for g in groups for b in g[1:]]
    def endpoints(n):
        return sum(n*a-n*b+n*c-n*d for a,b,c,d in groups)
    assert endpoints(1)==1
    for m in range(7):
        assert all(near(a,b,m,m) for a,b in links)
        assert all(sumtest(a,b,m,m,m) for a,b in sums)
    edges = links+[(v,a+b) for a,b in sums for v in (a,b)]
    all_steps = {v for e in edges for v in e}
    assert all(v in all_steps for g in groups for v in g)
    reached={q}
    for _ in range(len(all_steps)):
        for a,b in edges:
            if a in reached or b in reached:
                reached.update((a,b))
    assert reached==all_steps
    tested=accepted=0
    for i,j,l in product(range(7),repeat=3):
        x,y,z=map(endpoints,(i,j,l))
        b=select(0,add(Q,H,x))
        assert b==q*i+h
        assert select(0,add(Q,H,x+1))==q+b
        assert sumtest(q,b,j,j,j)
        passed=(b*j==q*l+h*j)
        assert passed==(x*y==z)
        tested+=1
        accepted+=passed
    print("Signed identity equals 1 using",4*size,"terms in",size,"groups")
    print("Connected comparison graph",len(all_steps),"steps,",len(links),"near tests,",len(sums),"sum tests")
    print("Certified tangent selections",len(certs),"at lengths 0 to",M)
    print("Smallest boundary margin in millionths of 1/q",min(e["margin_millionths"] for e in certs.values()))
    print("Products accepted",accepted,"out of",tested,"triples including 2 x 3 = 6, no errors")
    artifact={"groups":groups,"links":links,"sums":sums,"q":q,"h":h,"codes":list(certs.values())}
    Path("witness.json").write_text(json.dumps(artifact,indent=2)+"\n")

def small_anchors():
    # r=1. For larger indices see Section 20 of the note.
    anchors={}
    for u,v,b in [(3,4,5),(5,12,13)]:
        a,c=1,0
        for n in range(100):
            G=(1025*b**n-2*n*(b**n-a))*4**n
            assert G>0 and G<=2**(7*n+11)
            assert G//(4**n)%2==1
            if G in anchors:
                assert anchors[G]==n
            for y,m in anchors.items():
                if y!=G:
                    assert abs(y-G)>4*max(m,n)
            anchors[G]=n
            a,c=u*a-v*c,u*c+v*a
    print("Distinct positive anchors at indices 0 to 99 separated",len(anchors))


def adversarial():
    n=m=bad=0
    for a,b in product(range(1,21),repeat=2):
        for i,j in product(range(9),repeat=2):
            n+=1
            if near(a,b,i,j):
                assert i==j
            for l in range(9):
                m+=1
                if i*a+j*b==l*(a+b) and i!=j:
                    bad+=1
                if sumtest(a,b,i,j,l):
                    assert i==j==l
    print("Length comparisons checked",n,"near and",m,"sum tests")
    print("Unequal lengths passing only the endpoint equation rejected",bad)

if __name__=="__main__":
    small_anchors()
    witness()
    adversarial()
