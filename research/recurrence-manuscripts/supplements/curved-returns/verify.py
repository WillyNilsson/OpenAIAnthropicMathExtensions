"""Finite diagnostics for Multiplication from curved return sets.
Python 3.10+ standard library, run without -O. No sampling of real boundary arcs.
"""
from pathlib import Path
from math import isqrt, comb
from itertools import product, combinations
import json

if not __debug__:
    raise RuntimeError("Enable assertions for this checker.")

# True turn coordinates sqrt(2)-1 and sqrt(3)-1. All comparisons below
# involve 0 or 1/2 plus j times ONE of these angles, reduced modulo 1.
# Integer proxies preserve the ordering. Certification precedes use.
DEN=10**30
HALF=DEN//2
ALPHA,BETA=[isqrt(d*DEN**2)-DEN for d in (2,3)]
LIMIT=4000
def check_order(A):
    endpoints=sorted((r+j*A)%DEN for j in range(-LIMIT,LIMIT+1) for r in (0,HALF))
    assert endpoints[0]==0
    assert min(y-x for x,y in zip(endpoints,endpoints[1:]+[DEN]))>2*LIMIT+2
for A in (ALPHA,BETA):
    check_order(A)

def in_half(t):
    return 0<t%DEN<HALF

def P(n):
    assert 0<n<=LIMIT
    return in_half(n*ALPHA) and in_half(n*BETA)

def face_segments(side,axis,b,t):
    # A patch along a vertical or horizontal face of the unshifted square.
    # Return open intervals with exactly one changed sign in the 3 label tests.
    A,B=(ALPHA,BETA) if axis==0 else (BETA,ALPHA)
    cuts={0,HALF}
    for j in range(3):
        for h in (b+j,b+j+t):
            for r in (0,HALF):
                y=(r-h*B)%DEN
                if y<HALF:
                    cuts.add(y)
    cuts=sorted(cuts)
    for left,right in zip(cuts,cuts[1:]):
        y=(left+right)//2
        def sign(h):
            return in_half(side+h*A) and in_half(y+h*B)
        flips=[j for j in range(3) if sign(b+j)!=sign(b+j+t)]
        if len(flips)==1:
            yield flips[0],(A,B,side,left,right)

def patches():
    for b,t in product(range(1,21),repeat=2):
        faces=[[] for _ in range(3)]
        for axis,side in product(range(2),(0,HALF)):
            for e,loc in face_segments(side,axis,b,t):
                faces[e].append(loc)
        if all(faces):
            return b,t,faces
    raise AssertionError("no patches")

def addresses(c,n):
    out=[1]
    for j in range(1,n+1):
        out.append(2*out[-1]+P(c+j))
    return out

def patch_addresses(face,s,D):
    # Exact interval subdivision along one shifted face. All endpoints are
    # among the certified cuts. Isolated vertices give no boundary crossing.
    A,B,side,left,right=face
    pieces=[(left,right,1)]
    for j in range(1,D+1):
        assert s+j<=LIMIT
        h=s+j
        if not in_half(side+h*A):
            pieces=[(l,r,2*w) for l,r,w in pieces]
            continue
        new=[]
        for l,r,w in pieces:
            cuts=[l]+sorted(c for c in ((-h*B)%DEN,(HALF-h*B)%DEN) if l<c<r)+[r]
            for a,b in zip(cuts,cuts[1:]):
                new.append((a,b,2*w+in_half((a+b)//2+h*B)))
        pieces=new
    return [w for l,r,w in pieces]

def longest(i,a):
    assert i<a
    j=1
    while P(i+j)==P(a+j):
        j+=1
    return j-1

def coding(D=28,depth=12):
    b,t,faces=patches()
    print("Rectangle label shifts",b,t,"open pieces",list(map(len,faces)))
    recs={}
    for l in range(0,depth+1):
        for a in range(depth+1,250):
            records=[]
            best=-1
            for i in range(l,depth+1):
                u=longest(i,a)
                if u>best:
                    best=u
                    records.append(i)
                    recs.setdefault(tuple(records),a)
    # prefix words begin with a fixed 1 to keep the depth.
    first=[{} for _ in range(3)]
    choices=[{} for _ in range(3)]
    for s in range(1,240):
        for e in range(3):
            words=set()
            for f in faces[e]:
                for w in patch_addresses(f,s,D):
                    while w and w not in words:
                        words.add(w)
                        w//=2
            choices[e][s]=words
            for w in words:
                if w.bit_length()<=depth+1:
                    first[e].setdefault(w,s)
    results={"empty":{"empty_flag":True}}
    for c in range(400):
        cc=addresses(c,D)
        valid={}
        for d in range(depth+1):
            shifts=[first[e].get(cc[d]) for e in range(3)]
            if None in shifts:
                continue
            for k in range(d,D+1):
                active=[e for e in range(3) if cc[k] in choices[e][shifts[e]]]
                if len(active)==1:
                    valid[d]=dict(e=active[0],d=d,k=k,shifts=shifts)
                    break
                if not active:
                    break
        for ix,a in recs.items():
            if not all(d in valid for d in ix):
                continue
            steps=[valid[d] for d in ix]
            labels=sorted(set(x['e'] for x in steps))
            tag=''.join(map(str,labels))
            results.setdefault(tag,dict(a=a,c=c,l=ix[0],u=ix[-1],outputs=steps))
        if len(results)==8:
            break
    print('Subsets of three labels explicitly realized',sorted(results))
    assert len(results)==8
    return dict(b=b,t=t,results=results)

def mul(z,w):
    a,b=z
    c,d=w
    return (a*c-b*d,a*d+b*c)

def power(z,n):
    t=(1,0)
    while n:
        if n%2:
            t=mul(t,z)
        n//=2
        if n:
            z=mul(z,z)
    return t

def poly(A,B):
    C=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            C[i+j]+=a*b
    return C

def positive(n):
    return 3*65**n+power((39,52),n)[0]+power((25,60),n)[0]+n

def Q(h):
    A=[-65**h,1]
    for g in [(39,52),(25,60)]:
        A=poly(A,[65**(2*h),-2*power(g,h)[0],1])
    return A

def blocks():
    ann=poly(Q(1),[1,-2,1])
    U=[positive(i) for i in range(400)]
    for i in range(len(U)-7):
        assert sum(a*U[i+j] for j,a in enumerate(ann))==0
    data=[]
    for h in (1,2,3):
        q=Q(h)
        d=poly(q,[-1,1])
        target=h*sum(q)
        N=23
        tab={}
        for I in product(range(N),repeat=3):
            tab.setdefault(sum(d[j]*U[i] for j,i in enumerate(I)),[]).append(I)
        matched=wrong=proper=0
        for J in product(range(N),repeat=4):
            rem=target-sum(d[3+j]*U[i] for j,i in enumerate(J))
            for I in tab.get(rem,[]):
                ids=I+J
                terms=[d[j]*U[i] for j,i in enumerate(ids)]
                assert sum(terms)==target
                matched+=1
                genuine=all(i==ids[0]+j*h for j,i in enumerate(ids))
                if min(U[i] for i in ids)*10**50>=max(U[i] for i in ids):
                    proper+=1
                    if not genuine:
                        wrong+=1
                if genuine:
                    assert sum(q[j]*U[i] for j,i in enumerate(ids[:6]))==ids[0]*sum(q)+h*sum(j*a for j,a in enumerate(q))
        assert not wrong and proper>=1
        data.append(dict(stride=h,tuples=N**7,equation=matched,passed=proper,wrong=wrong))
    print("Order-seven recurrence, tuples checked",sum(x["tuples"] for x in data))
    print("Accepted with size comparison",sum(x["passed"] for x in data),"false accepts",sum(x["wrong"] for x in data))
    return dict(annihilator=ann,counts=data)

def repeated():
    # One repeated exponential root and a nonlinear reading.
    # u_n=(n+1)*3^n-2^n+2*n^2-5*n+7
    N=30
    U=[(n+1)*3**n-2**n+2*n*n-5*n+7 for n in range(N)]
    P=lambda t: 2*t*t-5*t+7
    out=[]
    for h in (1,2,3):
        q=poly(poly([-3**h,1],[-3**h,1]),[-2**h,1])
        d=poly(q,[1,-2,1])
        table={}
        for I in product(range(N),repeat=3):
            table.setdefault(sum(d[j]*U[n] for j,n in enumerate(I)),[]).append(I)
        paths=[]
        for J in product(range(N),repeat=3):
            rest=4*h*h*sum(q)-sum(d[j+3]*U[n] for j,n in enumerate(J))
            paths.extend(I+J for I in table.get(rest,[]))
        raw=len(paths)
        # Keep all matches. Join adjacent windows by their literal overlap.
        for _ in range(3):
            follow={}
            for row in paths:
                follow.setdefault(row[:-1],[]).append(row[-1])
            paths=[row+(a,) for row in paths for a in follow.get(row[1:],[])]
        offset=sum(c*(P((j+1)*h)-P(j*h)) for j,c in enumerate(q))
        constant=sum(c*P(j*h) for j,c in enumerate(q))
        linear=sum(c*(4*j*h-5) for j,c in enumerate(q))
        for row in paths:
            start=row[0]
            assert all(n==start+j*h for j,n in enumerate(row))
            reading=sum(c*U[row[j]] for j,c in enumerate(q))
            diff=sum(c*(U[row[j+1]]-U[row[j]]) for j,c in enumerate(q))
            assert diff==offset+4*h*sum(q)*start
            assert reading==constant+linear*start+2*sum(q)*start**2
        assert len(paths)==N-8*h
        out.append(dict(h=h,tuples=N**6,first_window=raw,overlaps=len(paths)))
    print("Repeated root and two moduli, candidates",3*N**6,"surviving overlaps",sum(x['overlaps'] for x in out))
    return out

def curved():
    # Test the phase-difference region on small h in two ways. The input
    # numerator has denominator 65^n. Half-angle cosines are nonnegative
    # on the fundamental cube.
    z=w=(1,0)
    A=B=1
    H=[]
    inside=[]
    for n in range(1,5001):
        z=mul(z,(3,4))
        w=mul(w,(5,12))
        A*=5
        B*=13
        D=A*B
        p=z[0]*B
        q=w[0]*A
        v=D*D-2*n*(p+q-D)**2
        assert v%2==1 and ((v>0)==((v<<(2*n))+n>0))
        if v>0 and n>=500:
            H.append(n)
        if n<=200:
            # sqrt((D+p)/(2D))+sqrt((D+q)/(2D)) >= 1
            by_squares=(p+q>=0 or 4*(D+p)*(D+q)>=(p+q)**2)
            # Compare with integer enclosures rather than floating angles.
            T=10**30
            L=isqrt((D+p)*T*T//(2*D))+isqrt((D+q)*T*T//(2*D))
            assert L>=T or L+2<T
            assert by_squares==(L>=T)
            if by_squares:
                inside.append(n)
    print("Curved hits in [500,5000]",len(H), "phase differences inside the region among 1 to 200",len(inside))
    return dict(hits=H,difference_region=inside)

if __name__=="__main__":
    data=dict(rectangle=coding(),blocks=blocks(),repeated=repeated(),curve=curved())
    Path('examples.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
