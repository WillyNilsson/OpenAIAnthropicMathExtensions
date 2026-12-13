"""Prime-power overhead and exact two-coordinate array tests, using integers only."""
from bisect import bisect_left
from fractions import Fraction
from itertools import combinations
from math import isqrt


def alphabet_window(limit):
    bound = 2*limit
    prime = [True]*(bound+1)
    prime[0] = prime[1] = False
    for p in range(2, isqrt(bound)+1):
        if prime[p]:
            for i in range(p*p,bound+1,p):
                prime[i] = False
    powers = set()
    for p in range(2,bound+1):
        if prime[p]:
            q = p
            while q <= bound:
                powers.add(q)
                q *= p
    values = sorted(powers)
    best = Fraction(0)
    where = []
    for x in range(2,limit+1):
        q = values[bisect_left(values,x)]
        if q < x or 6*q > 7*x:
            raise AssertionError((x,q))
        ratio = Fraction(q,x)
        if ratio > best:
            best,where = ratio,[(x,q)]
        elif ratio == best:
            where.append((x,q))
    return {"through":limit,"largest_factor":str(best),"where":[list(z) for z in where]}


def cover_certificate():
    """Short independent cover up to the start of Dusart's estimate."""
    powers = [2,3,4,5,7,9,11,13,16,19,23,27,32,37,43,49,53,61,71,83,97,113,131,151,173,199,233,271]
    primes = [293,337,389,449,523,607,709,827,953,1109,1291,1499,1747,2039,2377,2767,3229,3767,4391,5119,5953,6917,8069,9413,10979,12809,14939,17419,20323,23689,27631,32237,37607,43867,51169,59693,69623,81223,94747,110533,128951,150439,175499,204749,238859,278651,325093,379273,442469]
    left = 2
    for q in powers + primes:
        if q in primes:
            if any(q % p == 0 for p in range(2,isqrt(q)+1)):
                raise AssertionError(("composite",q))
        else:
            p = next(p for p in range(2,q+1) if q % p == 0)
            rem = q
            while rem % p == 0:
                rem //= p
            if rem != 1:
                raise AssertionError(("not a prime power",q))
        if not (left <= q and 6*q <= 7*left):
            raise AssertionError(("range gap",left,q))
        left = q + 1
    if left <= 396738:
        raise AssertionError("certificate ends too soon")
    return {"cover":powers+primes,"through":left-1}


def field(p, coeff):
    """Polynomial remainder arithmetic, with low-order digits first."""
    r = len(coeff)
    q = p**r
    digits = [[(i//(p**j))%p for j in range(r)] for i in range(q)]
    def code(v):
        return sum((v[i]%p) * p**i for i in range(r))
    def mul(a,b):
        terms = [0]*(2*r-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                terms[i+j] += x*y
        for k in range(2*r-2,r-1,-1):
            for i,t in enumerate(coeff):
                terms[k-r+i] -= terms[k]*t
        return code(terms)
    plus = [[code([x+y for x,y in zip(a,b)]) for a in digits] for b in digits]
    times = [[mul(a,b) for a in digits] for b in digits]
    if any(set(row)!=set(range(q)) for row in times[1:]):
        raise AssertionError(("non-field",p,coeff))
    return q,plus,times


def array(p,coeff):
    q,plus,times = field(p,coeff)
    cols = [[plus[x][times[t][y]] for x in range(q) for y in range(q)] for t in range(q)]
    cols.append([y for _ in range(q) for y in range(q)])
    count = 0
    for i,j in combinations(range(q+1),2):
        pairs = {a*q+b for a,b in zip(cols[i],cols[j])}
        if len(pairs) != q*q:
            raise AssertionError((q,i,j))
        count += 1
    return {"q":q, "rows":q*q, "columns":q+1, "pairs":count}


def run():
    # The monic leading coefficient is implicit. For degree one use x.
    examples = [(2,[0]),(3,[0]),(2,[1,1]),(5,[0]),(7,[0]),(2,[1,1,0]),
                (3,[1,0]),(2,[1,1,0,0]),(5,[2,0]),(3,[1,2,0]),
                (2,[1,0,1,0,0]),(7,[1,0])]
    data = [array(p,c) for p,c in examples]
    return {"window":alphabet_window(400_000), "certificate":cover_certificate(), "arrays":data,
            "coordinate_pairs":sum(z["pairs"] for z in data)}


if __name__ == "__main__":
    print(run())
