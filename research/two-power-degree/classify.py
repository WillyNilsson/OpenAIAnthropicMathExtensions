"""Exact case selection for the proposed integer-power-stride theorem.

Input is JSON with "pools", a list of lists. Each inner list supplies the ranges
whose union forms one named predicate. A sequence has equal-length integer
arrays "initial" and "coefficients" in increasing-time order, so
u[n+d] = sum(coefficients[i]*u[n+i] for i in range(d)).
No approximate root tests. Finite, potentially very expensive, searches.
This is a research classifier, not a proof checker or a solver for sentences.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, lcm
import json
import sys

def solve(rows, rhs):
    a=[[F(x) for x in row]+[F(b)] for row,b in zip(rows,rhs)]
    d=len(a[0])-1
    for i in range(d):
        j=next((k for k in range(i,len(a)) if a[k][i]),None)
        if j is None:return None
        a[i],a[j]=a[j],a[i]
        p=a[i][i]
        a[i]=[x/p for x in a[i]]
        for k,r in enumerate(a):
            if k!=i and r[i]:
                a[k]=[x-r[i]*y for x,y in zip(r,a[i])]
    if any(row[-1] for row in a[d:]):return None
    return [a[i][-1] for i in range(d)]

def extend(u,c,n):
    d=len(c)
    while len(u)<n:
        u.append(sum(x*y for x,y in zip(c,u[-d:])))

def minimal(u,d):
    if not any(u[:d]):return [1]
    for k in range(1,d+1):
        cs=solve([u[j:j+k] for j in range(d)],u[k:k+d])
        if cs is not None:
            if not all(x.denominator==1 for x in cs):raise ArithmeticError
            return [-int(x) for x in cs]+[1]
    raise ArithmeticError('no recurrence')

def divmod_monic(p,q):
    p=list(p)
    out=[0]*(len(p)-len(q)+1)
    for k in reversed(range(len(out))):
        x=p[k+len(q)-1]
        out[k]=x
        for i,b in enumerate(q):p[k+i]-=x*b
    return out,p[:len(q)-1]

def divisors(x):
    for d in range(1,isqrt(x)+1):
        if x%d==0:
            yield d
            if x!=d*d:yield x//d

def factor(p):
    # Kronecker interpolation of possible integral monic factors.
    d=len(p)-1
    if not d:return
    if d>1 and p[0]:
        for u in divisors(abs(p[0])):
            for t in (u,-u):
                q,r=divmod_monic(p,[-t,1])
                if not any(r):
                    yield [-t,1]
                    yield from factor(q)
                    return
    for k in range(2,d//2+1):
        points=list(range(k))
        vals=[abs(sum(c*t**i for i,c in enumerate(p))) for t in points]
        options=[[s*z-t**k for z in divisors(v) for s in (-1,1)] for t,v in zip(points,vals)]
        matrix=[[t**i for i in range(k)] for t in points]
        for rhs in product(*options):
            cs=solve(matrix,rhs)
            if not all(x.denominator==1 for x in cs):continue
            f=list(map(int,cs))+[1]
            q,rem=divmod_monic(p,f)
            if not any(rem):
                yield from factor(f)
                yield from factor(q)
                return
    yield p

def stride_for(f):
    # If alpha has a positive integer power, alpha^d/abs(norm alpha)
    # is torsion of degree <= d. Its order q is <= 2*d^2.
    d=len(f)-1
    v=[1]
    for s in range(1,2*d**3+1):
        v=divmod_monic([0]+v,f)[1]
        if v[0]>0 and not any(v[1:]):return s,v[0]
    return None

def eval_branch(branch,n):
    return sum(sum(c*n**i for i,c in enumerate(co))*b**n for b,co in branch.items())

def extract(data):
    u=list(data['initial']);c=list(data['coefficients']);d=len(c)
    if d<1 or d!=len(u) or any(type(x) is not int for x in u+c):raise ValueError('bad recurrence')
    extend(u,c,3*d+1)
    p=minimal(u[d:],d)
    if p==[1]:return [],None
    if not p[0]:raise ArithmeticError('transient remained')
    pieces={}
    for f in factor(p):
        key=tuple(f)
        pieces[key]=pieces.get(key,0)+1
    stride=1
    roots={}
    for f in pieces:
        hit=stride_for(f)
        if hit is None:return None,list(f)
        stride=lcm(stride,hit[0])
        roots[f]=hit
    multiplicity={}
    for f,m in pieces.items():
        s,b=roots[f]
        root=b**(stride//s)
        multiplicity[root]=max(multiplicity.get(root,0),m)
    columns=[(b,i) for b in sorted(multiplicity) for i in range(multiplicity[b])]
    size=len(columns)
    extend(u,c,d+(size+2)*stride)
    matrix=[[b**n*n**i for b,i in columns] for n in range(size)]
    branches=[]
    for j in range(stride):
        ys=u[d+j::stride]
        coeff=solve(matrix,ys[:size])
        if coeff is None:raise ArithmeticError('singular packet')
        branch={}
        for (b,i),x in zip(columns,coeff):
            if x:
                arr=branch.setdefault(b,[])
                arr.extend([F(0)]*(i+1-len(arr)))
                arr[i]=x
        if any(eval_branch(branch,n)!=ys[n] for n in range(size+2)):
            raise ArithmeticError('packet mismatch')
        if not branch:continue
        biggest=max(branch)
        if branch[biggest][-1]>0 and (biggest>1 or len(branch[biggest])>1):branches.append(branch)
    return branches,None

def unmasked(branch,masks):
    if not masks:return True
    D=lcm(*(x.denominator for co in branch.values() for x in co))
    mod=D*lcm(*(step for step,_ in masks))
    bases=list(branch)
    seen={}
    powers=[1%mod]*len(bases)
    history=[]
    i=0
    while True:
        key=(i%mod,*powers)
        if key in seen:return any(history[seen[key]:])
        seen[key]=i
        n=i%mod
        v=sum(z*sum(int(D*x)*pow(n,j,mod) for j,x in enumerate(branch[b])) for z,b in zip(powers,bases))%mod
        if v%D:raise ArithmeticError('nonintegral')
        history.append(not any((v//D-offset)%step==0 for step,offset in masks))
        powers=[z*b%mod for z,b in zip(powers,bases)]
        i+=1

def dependent(a,b):
    # Positive integers >=2. If a and b are dependent, reducing their
    # exponents to coprime values gives a common integral base >=2.
    small={a**j for j in range(1,b.bit_length()+1)}
    return any(b**j in small for j in range(1,a.bit_length()+1))

def classify(pools):
    live=[]
    for group in pools:
        branches=[]
        for item in group:
            data,problem=extract(item)
            if problem is not None:
                return dict(case='outside integer-power scope',factor_low_first=problem,
                            status='No conclusion from this classifier')
            branches+=data
        masks=[]
        for f in branches:
            if max(f)==1 and len(f[1])==2:
                off,step=f[1]
                if not off.denominator==step.denominator==1:raise ArithmeticError
                masks.append((int(step),int(off)))
        live.extend(f for f in branches if unmasked(f,masks))
    powers=sorted({b for f in live for b in f if b>1})
    independent=any(not dependent(powers[0],b) for b in powers[1:])
    indexed=any(len(f.get(1,[]))==2 and max(f)>1 for f in live)
    weighted=any(b>1 and len(co)>1 for f in live for b,co in f.items())
    nonlinear=any(len(f.get(1,[]))>2 for f in live)
    if nonlinear or indexed and (weighted or independent):case='true arithmetic'
    elif weighted:case='two jumps'
    elif independent:case='one jump'
    else:case='decidable'
    return dict(case=case,status='Predicted by the proposed classification, pending proof review',
                nonlinear=nonlinear,indexed=indexed,weighted=weighted,independent=independent,
                bases_after_stride=powers,unmasked_branches=len(live))

if __name__=='__main__':
    data=json.load(sys.stdin)
    print(json.dumps(classify(data['pools']),indent=2))
