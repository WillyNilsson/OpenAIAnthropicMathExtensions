"""An integer rank list depending only on the number of generators.

Run with --check to reproduce the exact finite tests, --count M to see
the number of entries, or --emit M to stream the integer tuples as JSON
arrays. Tuples are allowed to repeat. The stream can be very large.
No numerical rank tolerances or external dependencies are used.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
import json


def require(ok, *msg):
    if not ok:
        raise AssertionError(msg)


def binary_remainder(v, f):
    """Polynomial division in F_2[X], with the coefficient of X^j in bit j."""
    while v.bit_length() >= f.bit_length():
        v ^= f << (v.bit_length()-f.bit_length())
    return v


def multiply(x, y, f):
    p = 0
    while y:
        if y & 1:
            p ^= x
        x <<= 1
        y >>= 1
    return binary_remainder(p, f)


@cache
def irreducible(r):
    # Polynomial in the size of the *field*, not in the number of bits.
    for f in range((1 << r)+1, 2 << r, 2):
        if all(binary_remainder(f, g) for g in range(2, 1 << (r//2+1))):
            return f
    raise AssertionError("Could not find a field modulus")


def sidon_points(m):
    """Coordinates of (x,0) in the order-four basis of the group in the proof."""
    r = max(1, (m-1).bit_length())
    f = irreducible(r)
    inv = {multiply(y,y,f): y for y in range(1 << r)}
    require(len(inv)==1 << r)
    pts = []
    for x in range(m):
        cross = 0
        for i in range(r):
            if (x >> i) & 1:
                cross ^= multiply(1 << i, x % (1 << i), f)
        hi = inv[cross]
        pts.append(tuple(((x >> i) & 1)+2*((hi >> i) & 1) for i in range(r)))
    return pts


# Gaussian integers are stored as ordered pairs of Python integers.
UNITS = ((1,0),(0,1),(-1,0),(0,-1))


def character_classes(m):
    """Characters with the same restriction to the subgroup of doubles."""
    if m < 1:
        raise ValueError("the tuple must be nonempty")
    pts = sidon_points(m)
    r = len(pts[0])
    for low in product(range(2),repeat=r):
        points = []
        for high in product(range(2),repeat=r):
            h = tuple(i+2*j for i,j in zip(low,high))
            points.append(tuple(UNITS[sum(u*v for u,v in zip(h,x)) % 4] for x in pts))
        yield tuple(points)


def directions(m):
    # The theoretical axis class is sqrt(m) times these unit vectors.
    # Within-class testing lets us drop that common factor.
    yield from character_classes(m)
    yield tuple(tuple((int(j==i),0) for j in range(m)) for i in range(m))


def gaussian_list(m):
    for points in directions(m):
        yield from points
        for x,y in product(points,repeat=2):
            for a,b in UNITS:
                yield tuple((u+a*p-b*q,v+b*p+a*q) for (u,v),(p,q) in zip(x,y))


def slopes(m):
    """First 2m+2 distinct rational slopes of bounded height."""
    height = isqrt(8*(m+1)-1)+1
    pts = []
    for a,b in product(range(1,height+1),repeat=2):
        if gcd(a,b)==1:
            pts.append((a,b))
        if len(pts)==2*(m+1):
            return pts
    raise AssertionError("not enough slopes")


def integer_list(m):
    """Stream universal scalar probes for a homogeneous linear matrix."""
    if m == 1:
        yield (1,)
        return
    grid = slopes(m)
    for z in gaussian_list(m):
        for a,b in grid:
            yield tuple(a*u+b*v for u,v in z)


def count(m):
    if m < 1:
        raise ValueError("positive generator count required")
    if m == 1:
        return 1
    q = 1 << (m-1).bit_length()
    return (q*q+m+4*(q*q*q + m*m))*2*(m+1)


def rank(rows):
    a = [list(row) for row in rows]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r,len(a)) if a[i][j]),None)
        if pivot is None:
            continue
        a[r],a[pivot] = a[pivot],a[r]
        for i in range(r+1,len(a)):
            if a[i][j]:
                p, q = a[r][j],a[i][j]
                row = [p*x-q*y for x,y in zip(a[i],a[r])]
                scale = gcd(*row) or 1
                a[i] = [x//scale for x in row]
        r += 1
    return r


def witness(matrices, target=None):
    """Return the largest observed rank and its integer tuple.

    Setting target returns upon reaching that rank. Without an independently
    justified upper bound this is a witness, not a certificate of maximality.
    Inputs are nonempty tuples of same-shaped integer matrices.
    """
    m = len(matrices)
    if not m or not matrices[0] or not matrices[0][0]:
        raise ValueError("empty pencil")
    h,w=len(matrices[0]),len(matrices[0][0])
    if not all(len(a)==h and all(len(row)==w and all(type(z) is int for z in row)
                                 for row in a) for a in matrices):
        raise ValueError("use same-shaped integer inputs")
    best = (-1,None)
    for x in integer_list(m):
        rows = [[sum(c*a[i][j] for c,a in zip(x,matrices)) for j in range(w)] for i in range(h)]
        r = rank(rows)
        if r > best[0]:
            best=(r,x)
        if r==min(h,w) or (target is not None and r>=target):
            return best
    return best


def verify():
    moments = 0
    for m in range(1,34):
        pts = sidon_points(m)
        pairs = {tuple((a+b)%4 for a,b in zip(u,v)) for u,v in combinations_with_replacement(pts,2)}
        require(len(pairs) == m*(m+1)//2, m)
        grid = slopes(m)
        require(len({Q(b,a) for a,b in grid})==2*(m+1))
        if m > 8:
            continue
        classes = list(character_classes(m))
        chars = [row for group in classes for row in group]
        exps = [tuple(UNITS.index(z) for z in row) for row in chars]
        for group in classes:
            for i,j in product(range(m),repeat=2):
                v=[UNITS[(UNITS.index(row[i])-UNITS.index(row[j]))%4] for row in group]
                require(sum(z[0] for z in v)==len(group)*int(i==j) and sum(z[1] for z in v)==0)
        prob = Q(m,m+1)
        for i,j in product(range(m), repeat=2):
            vals=[UNITS[(row[i]-row[j])%4] for row in exps]
            require(sum(r[1] for r in vals)==0)
            mean = prob*sum(r[0] for r in vals)/len(chars) + (1-prob)*int(i==j)
            require(mean==int(i==j))
        for i,j,k,l in product(range(m),repeat=4):
            vals=[UNITS[(z[i]-z[j]+z[k]-z[l])%4] for z in exps]
            require(sum(r[1] for r in vals)==0)
            mean = prob*sum(r[0] for r in vals)/len(chars) + (1-prob)*m*int(i==j==k==l)
            require(mean==prob*(int(i==j and k==l)+int(i==l and k==j)))
            moments+=1
    for m in range(1,5):
        number = 0
        for z in integer_list(m):
            require(len(z)==m and max(map(abs,z)) <= 4*(isqrt(8*(m+1)-1)+1))
            number += 1
        require(number==count(m),m,number,count(m))
    print("Sidon points and slopes m=1..33. Isotropic classes and fourth moments m=1..8.")
    print("Fourth-order entries:",moments,"Exact integer stream counts m=1..4.")
    skew = [
        [[0,0,0],[0,0,-1],[0,1,0]],
        [[0,0,1],[0,0,0],[-1,0,0]],
        [[0,-1,0],[1,0,0],[0,0,0]],
    ]
    ordinary,point=witness(skew)
    require(ordinary==2)
    sub=[[[1,0],[0,1]],[[0,1],[1,0]],[[1,0],[0,-1]]]
    blown=[[sum(u[i//2][j//2]*z[i%2][j%2] for u,z in zip(skew,sub))
            for j in range(6)] for i in range(6)]
    require(rank(blown)==6)
    require(witness([[[0,1],[0,0]],[[0,0],[1,0]]])[0]==2)
    print("Skew triple. All", count(3), "integer probes give rank at most 2.")
    print("Witness for rank 2:",point,". A 2 by 2 matrix substitution gives rank 6/2 = 3.")


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    opts=p.add_mutually_exclusive_group(required=True)
    opts.add_argument("--check",action="store_true")
    opts.add_argument("--count",type=int,metavar="M")
    opts.add_argument("--emit",type=int,metavar="M")
    args=p.parse_args()
    if args.check:
        verify()
    elif args.count is not None:
        print(count(args.count))
    else:
        for row in integer_list(args.emit):
            print(json.dumps(row,separators=(",",":")))
