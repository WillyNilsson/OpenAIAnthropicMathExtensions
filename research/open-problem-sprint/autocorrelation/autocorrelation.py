"""Exact lower bound certificate. Run with Python 3.9+ (standard library).
All proof arithmetic is rational. The printed decimals are for convenience only.
"""
from fractions import Fraction as Q
from math import comb
from bisect import bisect_right

def check(ok):
    if not ok:
        raise ArithmeticError("certificate failed")

a = Q(6266007739099346, 10**16)
b = Q(16019716, 10**8)
z = [b, 2*b, 3*b, 1-3*b, 1-2*b, 1-b, Q(1)]
scale = 10**16
coef = [
    0, 307413638168476, 624427771572865, 949790871844788, 1282203666180282,
    1620330944146492, 1962813621093741, 2308280780360196, 2655361421331890, 3002695669698613,
    3348945250068404, 3695194830438247, 4040359742810335, 4383101711797005, 4722104060902538,
    5056084307893085, 5383806260863498, 5704091344202270, 6015828911605543, 6317985351690969,
    6609611851009499, 6680275260330283, 6750320423910033, 6819733843306871, 6888502312396850,
    6956612923859211, 7024053075386205, 7090810475621327, 7156873149802073, 7222229445119507,
    7286868035776017, 7553630227060425, 7808168496582876, 8049686747340358, 8277483744425141,
    8490959171789366, 8689618352281234, 8873075496028584, 9041055388564810, 9193393490678466,
    9330034482671988, 9466675474665514, 9587619356538698, 9692810808594804, 9782272515768724,
    9856106636408436, 9914495416432852, 9957700873712272, 9986063504465164, 9999999999999996,
    scale]
d = 10
check(coef == sorted(coef) and coef[0] == 0 and coef[-1] == scale and len(coef) == 51)
check(z == sorted(set(z)) and a > 0)
pieces = [coef[j:j+d+1] for j in range(0,50,d)] + [[scale]*(d+1)]

def phi(x):
    if x < b or x > 1:
        return Q(0)
    if x >= 1-b:
        return Q(1)
    j = bisect_right(z,x)-1
    s = (x-z[j])/(z[j+1]-z[j])
    p, q = s.numerator, s.denominator
    return Q(sum(v*comb(d,i)*p**i*(q-p)**(d-i) for i,v in enumerate(pieces[j])), scale*q**d)

def interpolate(vals):
    """Power coefficients of p on [0,1] given p(i/n), via forward differences."""
    n = len(vals)-1
    ans = [Q(0)]*(n+1)
    base = [Q(1)]
    for j in range(n+1):
        for i,v in enumerate(base):
            ans[i] += v*vals[0]
        vals = [y-x for x,y in zip(vals,vals[1:])]
        # Multiply binomial(n*x,j) by (n*x-j)/(j+1).
        base = [(n*l-j*r)/(j+1) for l,r in zip([Q(0)]+base,base+[Q(0)])]
    return ans

def integrate(c):
    return sum(v/(i+1) for i,v in enumerate(c))

# Closed quadrature exact through degree 2d by integrating the Lagrange basis.
weights = [integrate(interpolate([Q(int(i==j)) for i in range(2*d+1)]))
           for j in range(2*d+1)]
def overlap(t):
    grid = sorted({x for u in z for x in (u,u-t) if b <= x <= 1-t})
    total = Q(0)
    for l,r in zip(grid,grid[1:]):
        for i,w in enumerate(weights):
            x = l+(r-l)*i/(2*d)
            total += (r-l)*w*phi(x)*phi(x+t)
    return phi(t)+total/a**2

def bernstein(c):
    n = len(c)-1
    return [sum(c[j]*Q(comb(k,j),comb(n,j)) for j in range(k+1))
            for k in range(n+1)]

gamma = 1-Q(1,10**14)
def prove(v,depth=0):
    if min(v) >= gamma:
        return 1
    check(depth < 25)
    # Exact de Casteljau subdivision at the midpoint.
    left, right = [], []
    while v:
        left.append(v[0])
        right.append(v[-1])
        v = [(x+y)/2 for x,y in zip(v,v[1:])]
    return prove(left,depth+1)+prove(right[::-1],depth+1)

def verify():
    cuts = sorted(set(z) | {x-y for x in z for y in z if x>=y})
    n = 2*d+1
    count = 0
    for l,r in zip(cuts,cuts[1:]):
        values = [overlap(l+(r-l)*i/n) for i in range(n+1)]
        count += prove(bernstein(interpolate(values)))
    mass = a + sum((r-l)*sum(v) for l,r,v in zip(z,z[1:],pieces))/((d+1)*scale*a)
    eps = Q(1,10**16)
    lower = gamma/(mass+eps/a)**2
    check(lower > Q("0.41037819572251"))
    check(mass**2/gamma < Q("2.43677663780213"))
    print("PASS.",len(cuts)-1,"polynomial intervals,",count,"certified pieces")
    print("Ordinary-function bound >", "0.41037819572251")
    print("Exact fraction", lower)
    print("Squared mass after scaling <", "2.43677663780213")

if __name__ == "__main__":
    verify()
