"""Reproducible finite checks for Moving indices in exact cancellations.

Python 3.10+ and SymPy. The pair (q,Q) list is used only to choose integer
test inputs. All signs, cancellations, and size comparisons use integers.
No test of an infinitude or Turing degree claim is intended.
"""
from itertools import combinations
import json
from pathlib import Path
import sympy as sp

X,Y,Z = sp.symbols("X Y Z")


def cmul(x,y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def gaussian_power(n):
    z=(1,0)
    a=(3,4)
    while n:
        if n%2:
            z=cmul(z,a)
        n//=2
        a=cmul(a,a)
    return z


def check_elimination():
    # A nontrivial common factor in two coefficient polynomials.
    f=(X-7)*((X+1)+(X-2)*Y)
    g=(X-7)*((X+1)+(X-2)*Z)
    assert sp.resultant(f,g,X)==0
    coeff=sp.Poly(f,Y).all_coeffs()
    common=sp.gcd(*coeff)
    assert sp.expand(common-(X-7))==0
    elim=sp.resultant(sp.cancel(f/common),sp.cancel(g/common),X)
    assert sp.expand(elim-3*(Y-Z))==0
    # 3+4i and 3-4i are independent. Compare conjugate powers exactly.
    n=0
    for j in range(1,101):
        a,b=gaussian_power(j)
        assert b and elim.subs({Y:a+sp.I*b,Z:a-sp.I*b})==6*sp.I*b
        n+=1
    # With a reciprocal conjugate the two indeterminates need not be
    # independent. After clearing denominators the equations can agree.
    reciprocal=X-Y-1/Y
    assert sp.cancel(reciprocal.subs(Y,1/Y)-reciprocal)==0
    return dict(conjugate_checks=n, primitive_resultant=str(elim))


def check_moving():
    checks=0
    for b in (2,3,4,7):
        for d in range(1,18):
            n=b**d
            if n>100000:
                break
            assert n*b**n==b**(n+d)
            checks+=1
    traces=[2,3]
    for _ in range(50000):
        traces.append(3*traces[-1]-traces[-2])
        if traces[-1]>100000:
            break
    tested=[(d,n) for d,n in enumerate(traces) if d and n+d<=100000]
    # Matrix-vector powering in Z[u], u^2=3u-1.
    def ring(x,y):
        a,b=x
        c,d=y
        return (a*c-b*d,a*d+b*c+3*b*d)
    def power(m):
        z,u=(1,0),(0,1)
        while m:
            if m&1:
                z=ring(z,u)
            u=ring(u,u)
            m>>=1
        return z
    def trace(x):
        return 2*x[0]+3*x[1]
    for d,n in tested:
        a,b,c=power(n),power(n+d),power(n-d)
        assert tuple(n*v for v in a)==tuple(x+y for x,y in zip(b,c))
        assert n*trace(a)+n-(trace(b)+n+d)-trace(c)==-d
        assert min(trace(b),trace(c))>0
    return dict(integer_examples=checks, quadratic_examples=len(tested),
                largest_quadratic_time=max(n for d,n in tested))


def C(r):
    return 8*128**r+1


def numerator(n,r):
    a=gaussian_power(n)[0]
    p=5**n
    return C(r)*p**r-2*n*(p-a)**r


def G(n,r):
    v=numerator(n,r)
    assert v%2
    return v << (2*n)


def annihilator(r):
    # The central factor and the polynomial reading. Add every pair
    # of non-real conjugate roots by an exact quadratic in X^2.
    scale=4*5**r
    p=sp.Poly(((X**2-1)*(X**2-scale))**2,X)
    for j in range(1,r+1):
        a=4*5**(r-j)*gaussian_power(j)[0]
        p*=sp.Poly((X**4-2*a*X**2+scale**2)**2,X)
    coefs=[int(a) for a in p.all_coeffs()[::-1]]
    assert len(coefs)==8*r+9 and coefs[-1]==1
    return coefs


def check_rows():
    output=[]
    for r in (1,2,3,4):
        coeff=annihilator(r)
        u=[]
        for n in range(250):
            a=G(n,r)
            assert abs(a)>=4**n and (a>0)==(a+n>0)
            u.extend([a,a+n])
        for offset in range(len(u)+1-len(coeff)):
            assert sum(a*u[offset+j] for j,a in enumerate(coeff))==0
        output.append(dict(r=r,order=len(coeff)-1,shifts=len(u)+1-len(coeff),
                           initial_values=u[:len(coeff)-1],ascending_annihilator=coeff))
    Path("recurrences.json").write_text(json.dumps(output,indent=2)+"\n")
    return [{k:d[k] for k in ("r","order","shifts")} for d in output]


def witness(q,Q,r):
    # Choose the closest phase using exact rational comparison by
    # maximizing Re(w^n), w=(3+4i)/5. No floating point angle is needed.
    first=Q**(2*r)
    a=gaussian_power(first)
    best=a[0]
    n=first
    for j in range(1,Q):
        a=cmul(a,(3,4))
        best*=5
        if a[0]>best:
            n=first+j
            best=a[0]
    low,high=G(n,r),G(n+q,r)
    assert low>0 and high>0
    signed=[high+n+q,-high,-low-n,low]
    assert sum(signed)==q
    sizes=list(map(abs,signed))
    for j in (1,2,3):
        assert all(sum(ss)!=0 for ss in combinations(signed,j))
    assert min(sizes)**2>=max(sizes)
    return dict(r=r,q=q,Q=Q,n=n,min_bits=min(sizes).bit_length(),
                max_bits=max(sizes).bit_length(),output=sum(signed))


def check_scale():
    # Check every unordered pair of distinct surviving hits up to time 1150.
    # Compare the four observations by the exact R <= m^2 test.
    hits=[(i,G(i,1)) for i in range(1,1151) if G(i,1)>0]
    total=inside=0
    for (n,x),(m,y) in combinations(hits,2):
        total+=1
        assert (y+m)-y-(x+n)+x==m-n
        if min(x,y)**2>=max(x+n,y+m):
            inside+=1
    # Also search three-term lists with one exactly cancelled pair and
    # one smaller observation. This is diagnostic only.
    v=G(0,1)
    triples=[]
    for n,x in hits:
        if abs(n-v)<20:
            triples.append((n,v,n-v))
            assert (x+n)-x-v==n-v and x>v**2
    assert 0<inside<total and triples
    return dict(pairs=total,comparable=inside,noncomparable=total-inside,
                small_mixed_examples=triples[:4])


def main():
    report={"elimination":check_elimination(),"drift":check_moving(),
            "annihilators":check_rows(),"scale_test":check_scale(),
            "witnesses":[witness(q,Q,r) for q,Q,r in [
                (1,6,1),(6,7,1),(7,27,1),(27,61,1),(61,332,1),
                (1,6,2),(6,7,2),(1,6,3)]]}
    txt=json.dumps(report,indent=2)+"\n"
    Path("examples.json").write_text(txt)
    print("All finite checks passed.")
    print(txt,end="")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep the assertions active.")
    main()
