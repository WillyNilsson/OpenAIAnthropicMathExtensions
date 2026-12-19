"""Finite checks for recurrence-ranges. Run with Python 3.11+ and assertions enabled."""
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")
from math import isqrt


def cmul(u,v):
    x,y = u
    a,b = v
    return x*a-y*b,x*b+y*a


def raw(n,phase=(3,4),D=5):
    x,y = 1,0
    for _ in range(n):
        x,y = cmul((x,y),phase)
    den = D**n
    # F = (den^2 - 77*(64Gnum)^2)/den^2.
    g = (512*n*n+1)*den-512*n*n*x-32*n*y
    f = den**2 - 77*(64*g)**2
    assert f!=0
    return den*f,(3*den+x)*f,(6*den+y)*f


def poly_mul(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return out


def input105(phase=(3,4),D=5,count=400):
    assert sum(x*x for x in phase)==D**2
    R = D**3
    f = [-R,1]
    z = (1,0)
    for k in range(1,4):
        z = cmul(z,phase)
        f = poly_mul(f,[R*R,-2*z[0]*(R//D**k),1])
    g = [1]
    for _ in range(5):
        g = poly_mul(g,f)
    p = [0]*106
    p[::3] = g
    seq = [t for n in range(count) for t in raw(n,phase,D)]
    assert len(p)==106 and p[-1]==1
    for i in range(len(seq)-105):
        assert sum(x*y for x,y in zip(p,seq[i:i+106]))==0
    return dict(coefficients=[-v for v in p[:-1]],initial=seq[:105])


def primes():
    yield 2
    n = 3
    while True:
        if all(n%d for d in range(3,isqrt(n)+1,2)):
            yield n
        n+=2


def select(ell,a):
    # Specialization to w=(3+4i)/5. Test the order condition directly.
    for p in primes():
        if p%4!=1 or p==5 or (p-1)%(ell**a) or pow(77,(p-1)//2,p)!=p-1:
            continue
        u = next(j for j in range(2,p) if pow(j,(p-1)//2,p)==p-1)
        i = pow(u,(p-1)//4,p)
        w = ((3+4*i)*pow(5,-1,p))%p
        d = p-1
        while d%ell==0:
            d//=ell
        x = pow(w,d,p)
        if pow(x,ell**(a-1),p)==1:
            continue
        # The map w^n -> n mod ell^a is well-defined.
        tab = {}
        z = 1
        while z not in tab:
            tab[z] = len(tab)%ell**a
            z = z*w%p
        assert z==1 and len(tab)%ell**a==0
        return p,i,w,tab


def modular_tests():
    moduli = [(2,k) for k in range(1,9)]+[(3,k) for k in range(1,6)]
    moduli += [(p,k) for p in [5,7,11,13,17,19,23,29,31] for k in [1,2]]
    headers = []
    terms = [raw(n) for n in range(500)]
    for ell,a in moduli:
        p,i,w,tab = select(ell,a)
        assert i*i%p==p-1
        for n,(x,y,z) in enumerate(terms):
            inv = pow(x,-1,p)
            r = (y*inv-3+i*(z*inv-6))%p
            assert r==pow(w,n,p) and tab[r]==n%(ell**a)
        headers.append(dict(modulus=ell**a,prime=p,i=i,w=w,order=len(tab)))
    print(len(moduli),"prime powers,",len(terms)*len(moduli),"residue recoveries including negative rows.")
    return headers

if __name__=="__main__":
    data=input105()
    assert len(data['initial'])==len(data['coefficients'])==105
    print("Order 105. Checked 1200 terms and 1095 recurrence updates.")
    examples=modular_tests()
    assert len(examples)==31
    print("All checks passed.")
