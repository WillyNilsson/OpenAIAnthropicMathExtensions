"""Exact controls for memory.tex. Python 3.11+, no packages or network.

These are finite checks of identities and examples, not automated proofs
of the asymptotic or dimension-uniform statements.
"""
from functools import cache
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb, factorial, prod


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def diagrams(n, d, cap=None):
    if d == 0:
        if n == 0:
            yield ()
        return
    for a in range(min(n, n if cap is None else cap), -1, -1):
        for rest in diagrams(n-a, d-1, a):
            yield (a,) + rest


def add(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


def dims(shape):
    xs = [x+len(shape)-1-i for i, x in enumerate(shape)]
    v = prod(x-y for x, y in combinations(xs, 2))
    dim, rem = divmod(v, prod(factorial(i) for i in range(len(xs))))
    check(not rem)
    f, rem = divmod(factorial(sum(shape))*v, prod(map(factorial, xs)))
    check(not rem)
    return dim, f


@cache
def schur(shape, t):
    """Gelfand-Tsetlin branching with integral, unnormalized input."""
    if len(shape) == 1:
        return t[0]**shape[0]
    return sum(schur(row, t[:-1])*t[-1]**(sum(shape)-sum(row))
               for row in product(*(range(y, x+1)
                                    for x, y in zip(shape, shape[1:]))))


def check_characters():
    terms = products = curvature = heights = laws = 0
    for d in (2, 3, 4):
        inputs = [(1,)*d, tuple(range(d, 0, -1)), (7,)+(2,)*(d-1),
                  (9,)+(1,)*(d-2)+(0,), (1,)+(0,)*(d-1)]
        for n in range(13):
            rows = list(diagrams(n, d))
            for z in rows:
                dim, _ = dims(z)
                check(schur(z, (1,)*d) == dim)
                # Principal specialization tested against direct branching.
                for base in (2, 3):
                    b = Q(1, base)
                    lhs = Q(schur(z, tuple(base**j for j in reversed(range(d)))),
                            base**sum((d-1-i)*a for i, a in enumerate(z)))
                    rhs = prod((1-b**(z[i]-z[j]+j-i))/(1-b**(j-i))
                               for i, j in combinations(range(d), 2))
                    check(lhs == rhs, z, base)
                    heights += 1
            for t in inputs:
                weights = {z:dims(z)[1]*schur(z,t) for z in rows}
                check(sum(weights.values()) == sum(t)**n)
                laws += 1
                for z in rows:
                    terms += 1
                    for a in range(4):
                        for u in diagrams(a,d):
                            w = prod(p**k for p,k in zip(t,u))
                            check(schur(add(z,u),t) >= w*schur(z,t))
                            products += 1
                    # Remove the factorial and squared Vandermonde factors.
                    def orbital(y):
                        return Q(weights[y]*prod(factorial(y[i]+d-1-i)
                                                 for i in range(d)), dims(y)[0]**2)
                    for i,j in combinations(range(d),2):
                        move = tuple((k==i)-(k==j) for k in range(d))
                        left, right = add(z,move), add(z,tuple(-v for v in move))
                        if left in weights and right in weights:
                            check(orbital(z)**2 <= orbital(left)*orbital(right), z,t)
                            curvature += 1
    print(f"Characters: {laws} normalized laws, {terms} blocks, {products} additions, "
          f"{curvature} curvature inequalities and {heights} height identities.")


def check_cartan():
    def spin(a,x,y):
        row = [x**(a-i)*y**i for i in range(a+1)]
        return [Q(z,sum(row)) for z in row]
    cases = sharp = 0
    for a,b in product(range(11),repeat=2):
        c = a+b
        # The squares of the actual coefficients of Sym^(a+b) in Sym^a x Sym^b.
        overlap = [[Q(comb(a,i)*comb(b,j-i),comb(c,j))
                    if i <= j <= i+b else Q(0) for i in range(a+1)]
                   for j in range(c+1)]
        ratio = Q(a+1,c+1)
        check(all(sum(row)==1 for row in overlap))
        check(all(sum(col)*ratio==1 for col in zip(*overlap)))
        for x,y in [(1,0),(1,1),(3,2),(11,1),(1001,1000)]:
            p, q = spin(a,x,y),spin(c,x,y)
            up = [ratio*sum(u*v for u,v in zip(row,p)) for row in overlap]
            down = [sum(u*v for u,v in zip(col,q)) for col in zip(*overlap)]
            check(sum(up)==sum(down)==1)
            check(all(u>=ratio*v for u,v in zip(up,q)))
            check(all(u>=ratio*v for u,v in zip(p,down)))
            if y == 0 and b:
                check(sum(abs(u-v) for u,v in zip(up,q))==2*(1-ratio))
                sharp += 1
            cases += 1
    print(f"Cartan channels: {cases} two-way spin conversions, {sharp} sharp upward errors.")


def multiply(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def positive(a):
    """Exact Schur complements including singular pivots."""
    while a:
        x = a[0][0]
        if x < 0:
            return False
        if not x:
            if any(a[0]) or any(r[0] for r in a):
                return False
            a = [r[1:] for r in a[1:]]
        else:
            a = [[a[i][j]-a[i][0]*a[0][j]/x for j in range(1,len(a))]
                 for i in range(1,len(a))]
    return True


def check_adjoint():
    # In V_(1) x V_(1^(d-1)), the Cartan component is the orthogonal
    # complement of the vectorized identity, in the signed dual basis.
    cases = 0
    for d in (3,4,5):
        n = d*d
        I = list(range(n))
        P = [[Q(i==j)-Q(i%(d+1)==j%(d+1)==0,d) for j in I] for i in I]
        check(multiply(P,P)==P)
        ratio = Q(d,n-1)
        for t in [(1,)*d,tuple(range(d,0,-1)),(2,)+(1,)*(d-1),(100,)+(1,)*(d-1),
                  (7,)*(d-1)+(0,)]:
            u = [prod(t[:j]+t[j+1:]) for j in range(d)]
            y = [a*b for a in t for b in u]
            z = sum(P[i][i]*y[i] for i in I)
            target = [[P[i][j]*y[j]/z for j in I] for i in I]
            check(target==list(map(list,zip(*target))))
            C = multiply([[ratio*P[i][j]*t[j//d]/sum(t) for j in I] for i in I],P)
            S = [[sum(target[d*i+k][d*j+k] for k in range(d))
                  for j in range(d)] for i in range(d)]
            check(sum(C[i][i] for i in I) == sum(S[i][i] for i in range(d)) == 1)
            check(positive([[C[i][j]-ratio*target[i][j] for j in I] for i in I]))
            check(positive([[Q(t[i]*(i==j),sum(t))-ratio*S[i][j]
                             for j in range(d)] for i in range(d)]))
            cases += 1
    print(f"Cartan matrices: {cases} exact pairs of operator inequalities in dimensions 3 to 5.")


def hats(x,w):
    i,r = divmod(x,w)
    if r:
        return [(i*w,Q(w-r,w)),((i+1)*w,Q(r,w))]
    return [(x,Q(1))]


def spread(p,w):
    a = {}
    for x,val in p.items():
        for i,b in hats(x,w):
            for d in range(1-w,w):
                a[i+d] = a.get(i+d,0)+val*b*Q(w-abs(d),w*w)
    return a


def check_counts():
    cases = moments = posterior = 0
    for w in range(1,8):
        for x in range(-2*w,2*w+1):
            p = spread({x:1},w)
            check(sum(p.values()) == 1 and sum(j*v for j,v in p.items()) == x)
            moments += 1
        for n in (6,21,32,49):
            for a,b in [(1,8),(2,5),(9,2)]:
                def prob(a,b):
                    return {j:Q(comb(n,j)*a**j*b**(n-j),(a+b)**n)
                            for j in range(n+1)}
                p,q = prob(a,b),prob(a+1,b)
                f = {j:q[j]/(p[j]+q[j]) for j in p}
                # Send any extrapolated knot output to the closest endpoint.
                def clipped(j):
                    return min(n,max(0,j))
                def induced(arr):
                    z = {j:Q(0) for j in arr}
                    for i,v in spread(arr,w).items():
                        z[clipped(i)] += v
                    return z
                err = max(sum(abs(v-law[j]) for j,v in induced(law).items())/2
                          for law in (p,q))
                cost = sum((p[j]+q[j])/2*sum(
                    z*(f[j]-f[clipped(i)])**2 for i,z in spread({j:1},w).items())
                           for j in p)
                check(cost<=3*err)
                posterior += 1
                y = spread(p,w)
                check(sum(y.values()) == 1)
                tv2 = sum(abs(y.get(i,0)-p.get(i,0)) for i in set(p)|set(y))
                curv = sum(abs(p.get(i-1,0)+p.get(i+1,0)-2*p.get(i,0))
                            for i in range(-1,n+2))
                check(tv2<=10*w*w*curv)
                cases += 1
    print(f"Rounding: {moments} affine reproductions, {cases} curvature and {posterior} posterior checks.")


def check_caps():
    # Q of a diagonal spin operator by beta integrals on the two-sphere.
    def loss(n,k,soft):
        # A hard projection or the linear taper (1-i/k)_+. Both have rank k.
        weight = [k-i if soft else 1 for i in range(k)]
        c = [w*comb(n,i) for i,w in enumerate(weight)]
        avg2 = sum(Q(sum(c[i]*c[j-i] for i in range(max(0,j-k+1),min(j+1,k))),
                     (2*n+1)*comb(2*n,j)) for j in range(2*k-1))
        value = 1-(n+1)*avg2/sum(w*w for w in weight)
        check(0<=value<=1)
        return value
    cases = 0
    for k in (1,2,4,8,16,32,64):
        for n in (k,2*k,4*k,8*k,10*k):
            sharp,soft = loss(n,k,False),loss(n,k,True)
            if n==k*8 and k>=4:
                check(soft < sharp)
            if n == 8*k and k in (8,32,64):
                print(f"Spin n={n}, rank {k}, loss in millionths rounded down: "
                      f"sharp {sharp*10**6//1}, triangular {soft*10**6//1}.")
            cases += 1
    print(f"Spin localization: {cases} exact pairs of coherent-state integral losses.")


def main():
    check_characters()
    check_cartan()
    check_adjoint()
    check_counts()
    check_caps()


if __name__ == '__main__':
    main()
