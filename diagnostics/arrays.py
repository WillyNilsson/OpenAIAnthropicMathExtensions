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
    second, at = Fraction(0), []
    for x in range(2,limit+1):
        q = values[bisect_left(values,x)]
        if q < x or 6*q > 7*x:
            raise AssertionError((x,q))
        ratio = Fraction(q,x)
        if x != 6:
            if ratio > second:
                second, at = ratio, [[x,q]]
            elif ratio == second:
                at.append([x,q])
        if ratio > best:
            best,where = ratio,[(x,q)]
        elif ratio == best:
            where.append((x,q))
    if limit >= 20 and (second != Fraction(23,20) or at != [[20,23]]):
        raise AssertionError("unexpected second extremum")
    return {"through":limit,"largest_factor":str(best),"where":[list(z) for z in where],
            "excluding_six":str(second),"excluding_six_where":at}


def cover_certificate():
    """Short independent cover up to the start of Dusart's estimate."""
    cover = [
        2, 3, 4, 5, 8, 9, 11, 13, 16, 19, 23,
        27, 32, 37, 43, 49, 53, 61, 71, 81, 89, 103,
        113, 131, 151, 173, 199, 229, 263, 293, 337, 383, 439,
        503, 577, 661, 761, 863, 991, 1129, 1297, 1489, 1709, 1951,
        2243, 2579, 2963, 3407, 3919, 4507, 5179, 5953, 6841, 7867, 9043,
        10399, 11959, 13751, 15809, 18181, 20903, 24029, 27631, 31771, 36529, 41999,
        48299, 55541, 63863, 73441, 84457, 97117, 111667, 128413, 147673, 169823, 195281,
        224569, 258253, 296987, 341521, 392741, 451637]
    left = 2
    for q in cover:
        if left in (6,20):
            left += 1
        p = next((p for p in range(2,isqrt(q)+1) if q % p == 0),q)
        rem = q
        while rem % p == 0:
            rem //= p
        if rem != 1:
            raise AssertionError(("not a prime power",q))
        if not (left <= q and 20*q < 23*left):
            raise AssertionError(("range gap",left,q))
        left = q + 1
    if left <= 396738:
        raise AssertionError("certificate ends too soon")
    return {"cover_excluding_6_and_20":cover,"through":left-1,
            "order_examples":[7**(6*j+1) for j in range(4)]}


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


def completion_checks(cols,q):
    """Hide one or two columns of the field construction. Compute the
    graph of noncoincidence using only the visible columns, then compare
    recovered cliques with the hidden fibers as sets of sets."""
    ix = range(q*q)
    def complement(removed):
        visible = [col for i,col in enumerate(cols) if i not in removed]
        return [{y for y in ix if y!=x and all(c[x]!=c[y] for c in visible)} for x in ix]
    def true_lines(removed):
        return {frozenset(x for x in ix if cols[i][x]==a) for i in removed for a in range(q)}
    counts = [0,0]
    for i in range(q+1):
        nb = complement([i])
        lines = {frozenset(nb[x]|{x}) for x in ix}
        if lines!=true_lines([i]):
            raise AssertionError(("one missing column",q,i))
        counts[0] += 1
    if q>=5:
        for i,j in combinations(range(q+1),2):
            nb = complement([i,j])
            if any(len(nb[x])!=2*(q-1) or
                   any(len(nb[x]&nb[y])!=(q-2 if y in nb[x] else 2) for y in ix if y!=x)
                   for x in ix):
                raise AssertionError("intersection counts")
            cliques = {frozenset({x,y}|(nb[x]&nb[y])) for x in ix for y in nb[x]}
            if cliques!=true_lines([i,j]):
                raise AssertionError(("two missing columns",q,i,j))
            counts[1] += 1
    return counts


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
    return {"q":q, "rows":q*q, "columns":q+1, "pairs":count,
            "hidden_columns":completion_checks(cols,q) if q<=9 else [0,0]}


def run():
    # The monic leading coefficient is implicit. For degree one use x.
    examples = [(2,[0]),(3,[0]),(2,[1,1]),(5,[0]),(7,[0]),(2,[1,1,0]),
                (3,[1,0]),(2,[1,1,0,0]),(5,[2,0]),(3,[1,2,0]),
                (2,[1,0,1,0,0]),(7,[1,0])]
    data = [array(p,c) for p,c in examples]
    if pow(23,330,4*9*121)!=1 or pow(7,6,36)!=1:
        raise AssertionError("prime-power progression")
    return {"window":alphabet_window(400_000),
            "completion_tests":[sum(x["hidden_columns"][j] for x in data) for j in (0,1)], "certificate":cover_certificate(), "arrays":data,
            "coordinate_pairs":sum(z["pairs"] for z in data)}


if __name__ == "__main__":
    print(run())
