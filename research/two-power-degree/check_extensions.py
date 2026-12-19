"""Independent finite sanity checks for Extensions.md. No infinite conclusion follows."""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import prod

def degree_tests():
    # Recover T_n, n*T_n from fixed shifts, including rational coefficients,
    # an additive constant, and a subdominant repeated root.
    total=0
    def shift(v,b):return [y-b*x for x,y in zip(v,v[1:])]
    for B in (2,3,7):
        for d in range(1,7):
            for q in (-11,0,9):
                f=[(n**d+7*n+2)*B**n+q for n in range(40)]
                g=shift(f,1)
                for _ in range(d-1):g=shift(g,B)
                a=F(g[1],B)-g[0]
                b=g[0]
                assert a!=0
                for n,w in enumerate(shift(g,B)):
                    T=F(w)/(a*B)
                    assert T==B**n and (g[n]-b*T)/a==n*B**n
                    total+=1
                for n in range(6,34):
                    # Only test the separation pattern once the two-step
                    # and one-step ratios pass the actual guard.
                    eta=F(B+B**2,2)
                    if 0<f[n]<f[n+1]<eta*f[n] and f[n+2]>=eta*f[n]:
                        assert [i for i in range(n+1,40) if f[i]<eta*f[n]]==[n+1]
    sub=[3**n+n*2**n for n in range(48)]
    h=shift(sub,3)
    for n,z in enumerate(h):
        assert z==(2-n)*2**n
        x=2**n+n
        y=2**(n+1)+(n+1)
        assert 1+2*x-y==n
    return total

def gaussian():
    r,i=1,0
    u=[]
    for n in range(512):
        u.append(2*r)
        assert r*r+i*i==5**n
        r,i=2*r-i,r+2*i
    assert u[:2]==[2,4] and min(u)<0<max(u)
    assert all(z==4*y-5*x for x,y,z in zip(u,u[1:],u[2:]))
    return len(u)

def phase_offsets():
    # floor(t log_b 2) by exact integer comparison; no floating-point rotation.
    tests=0
    for bases in [(2,3,6),(4,6,9,10),(2,5,7,11,13)]:
        exponents=[]
        for b in bases:
            ns=[]
            n=0
            for t in range(241):
                while b**(n+1)<=2**t:n+=1
                ns.append(n)
            exponents.append(ns)
        for h in range(5,69):
            shifts={tuple(row[i+h]-row[i] for row in exponents) for i in range(241-h)}
            assert len(shifts)<=2**len(bases)
            for vec in shifts:
                assert min(vec)>0
                values=[b**v for b,v in zip(bases,vec)]
                assert len(set(values))==len(values)
                # Eliminate every possible pivot. Multiplying both rows by
                # a common positive constant does not affect the identity.
                for pivot in range(len(values)):
                    coeff=[(j+1)*(-1)**j for j in range(len(bases))]
                    first=sum(coeff)
                    second=sum(a*b for a,b in zip(coeff,values))
                    new=[a*(b-values[pivot]) for a,b in zip(coeff,values)]
                    assert sum(new)==second-values[pivot]*first
                    assert new.count(0)==1
                    tests+=1
    return tests

def det(M):
    def sign(p):
        return (-1)**sum(p[i]>p[j] for i,j in combinations(range(len(p)),2))
    return sum(sign(p)*prod(M[i][p[i]] for i in range(len(p)))
               for p in permutations(range(len(M))))

def matrices():
    tests=0
    for bases in ((2,3,6),(4,6,9),(3,5,7),(2,3,5,6)):
        for y in (0,15,37,240):
            for space in (24,65,112):
                scales=[y+j*space for j in range(len(bases))]
                def index(b,t):
                    n=0
                    while b**(n+1)<=2**t:n+=1
                    return n
                div=[b**index(b,y) for b in bases]
                M=[[b**index(b,t) for b in bases] for t in scales]
                N=[[x//q for x,q in zip(row,div)] for row in M]
                assert det(M)==det(N)*prod(div)
                assert det(N)!=0
                for j in range(len(bases)):
                    U=[r.copy() for r in N]
                    for i,row in enumerate(U):row[j]=sum(M[i])
                    assert det(U)==div[j]*det(N)
                tests+=1
    return tests

def thinning():
    # Adversarially remove one child in each parent. Exhaust all removal
    # schedules in a 3-ary depth-two tree. Each leaf holds three actual starts.
    count=0
    for pattern in product(range(3),repeat=4):
        live=[x for x in range(27) if x//9!=pattern[0] and x//3%3!=pattern[1+x//9]]
        assert len(live)==12
        for depth in (0,1,2,3):
            size=3**depth
            for u in range(0,27,size):
                members=[x for x in live if u<=x<u+size]
                if not members:continue
                per_point=F(1,len(members))
                assert per_point<=F(3,2)**depth/size
                for off in range(5):
                    bad={x for x in range(u,u+size) if (x+off)%5<=1}
                    assert F(len(bad.intersection(members)),len(members))<=F(len(bad),size)*F(3,2)**depth
                    count+=1
    return count

def coverage():
    tests=0
    # Intervals within 4B*s of a packed center, including backward offsets.
    for width in range(2,61):
        for point in range(width):
            for h in (0,width-1):
                cells={t//width for t in range(point-4*width-h,point+4*width+1)}
                assert len(cells)<=12
                tests+=1
    return tests

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    for test in (degree_tests,gaussian,phase_offsets,matrices,thinning,coverage):
        print(test.__name__,test())
