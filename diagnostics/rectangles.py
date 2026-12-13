"""Small independent checks on rectangle rigidity and dyadic rank-one escapes."""
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import log, factorial


def mod_rank(rows, p):
    # Gaussian elimination over a prime field. Used only at p = 2 or p = 3.
    a = [list(row) for row in rows]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r,len(a)) if a[i][j] % p),None)
        if pivot is None:
            continue
        a[r],a[pivot] = a[pivot],a[r]
        inv = pow(a[r][j], -1, p)
        for i in range(r+1,len(a)):
            t = a[i][j] * inv % p
            a[i] = [(x - t*y) % p for x,y in zip(a[i],a[r])]
        r += 1
        if r == len(a):
            break
    return r


def compressed(n, p, shapes):
    """All n-by-n residue matrices, with generally unequal rectangle shapes.

    Constant blocks suffice for this Hamming test. Replacing rows in each
    target row class by its least erroneous row cannot increase rank or
    loss. Do the same for columns after replacing rows.
    """
    best = [[None]*(n+1) for _ in shapes]
    for v in product(range(p),repeat=n*n):
        r = mod_rank([v[j:j+n] for j in range(0,n*n,n)], p)
        errors = [(i,j) for i in range(n) for j in range(n) if v[i*n+j] != int(i==j)]
        for idx,(h,w) in enumerate(shapes):
            loss = sum(h[i]*w[j] for i,j in errors)
            if best[idx][r] is None or loss < best[idx][r]:
                best[idx][r] = loss
    for (h,w), actual in zip(shapes,best):
        areas = sorted((a*b for a,b in zip(h,w)), reverse=True)
        if actual != [sum(areas[r:]) for r in range(n+1)]:
            raise AssertionError((p,h,w,actual))
    return {"field_size":p,"order":n,"matrices":p**(n*n),"shapes":len(shapes),
            "minimum_hamming_losses_by_exact_rank":best}


def dyadic_chain(m, q):
    """Construct a rank-one lift with denominator 2**(q*(m-1))."""
    M = 1 << q
    a = M**(m-1)
    z = [[F(M)**(j-i) for j in range(m)] for i in range(m)]
    error = F(0)
    for i, j in product(range(m), repeat=2):
        if z[i][j] != z[i][0]*z[0][j] or (a*z[i][j]).denominator != 1:
            raise AssertionError("rank-one or denominator failure")
        g = -z[i][j] if i < j else F(0)
        if (g/M).denominator != 1:
            raise AssertionError("garbage modulus")
        error += (int(i==j)-z[i][j]-g)**2
    exact = sum((m-d)*F(1,M**(2*d)) for d in range(1,m))
    if error != exact or error >= m-1:
        raise AssertionError("chain loss")
    factor = log(M*a)/(log(M/2)+0.25)
    if m-error > factor:
        raise AssertionError("capacity bound")
    return {"order":m,"q":q,"b":q*(m-1),"squared_error":str(error),
            "integer_optimum_at_rank_one":m-1, "relative_error":round(float(error/m)**0.5,9)}


def subgroup_check():
    """Graph of the sign homomorphism S3 -> C2, with a second branch.

    C = {(s,t,parity(s)+parity(t))}. Nonabelian under coordinate products.
    Test C and a translated coset on all three bipartitions.
    """
    syms = list(permutations(range(3)))
    parity = lambda s: sum(s[i] > s[j] for i,j in combinations(range(3),2)) % 2
    records = []
    for flip in range(2):
        points = [(s,t,(parity(s)+parity(t)+flip)%2) for s,t in product(syms,repeat=2)]
        if len(set(points)) != factorial(3)**2:
            raise AssertionError("size")
        for i in range(3):
            pairs = {(v[i], tuple(a for j,a in enumerate(v) if j!=i)) for v in points}
            u, w = sorted({a for a,_ in pairs}), sorted({b for _,b in pairs})
            matrix = [[int((a,b) in pairs) for b in w] for a in u]
            rows = {tuple(row) for row in matrix}
            if any(not sum(row) for row in rows) or any(sum(x*y for x,y in zip(a,b))
                    for a,b in combinations(rows,2)):
                raise AssertionError("not a disjoint rectangle union")
            r = len(rows)
            if len(u)*len(w) != r*len(points) or mod_rank(matrix,2)!=r:
                raise AssertionError("group flattening")
            records.append([flip,i,len(u),len(w),r])
    return records


def two_by_two():
    """All residue patterns for the proposed half-integral 2-by-2 test.

    Rank <= 1 over the reals implies zero determinant modulo 32 after
    multiplying Z by 2. This necessary condition suffices for a lower
    bound. The upper witness diag(1,0) is an actual integer matrix.
    """
    best = None
    feasible = 0
    square = [min(i,32-i)**2 for i in range(32)]
    for a,b,c,d in product(range(32),repeat=4):
        if (a*d-b*c) % 32:
            continue
        feasible += 1
        total = square[(a-2)%32]+square[b]+square[c]+square[(d-2)%32]
        best = min(best,total) if best is not None else total
    if best != 4:
        raise AssertionError("half-integral test")
    return {"patterns":32**4, "zero_determinant_mod_32":feasible,
            "minimum_squared_loss":str(F(best,4))}


def run():
    rows = [compressed(3,3,[([1,1,1],[1,1,1]),([1,3,7],[9,2,1])]),
            compressed(4,2,[([1,1,1,1],[1,1,1,1]),([1,2,3,8],[20,5,4,1]),
                            ([1,5,25,125],[125,25,5,1])])]
    return {"compressed":rows,"weighted_cases":sum(x["matrices"]*x["shapes"] for x in rows),
            "rank_one_examples":[dyadic_chain(m,q) for m in (2,4,8) for q in (1,3,10)],
            "nonabelian_cosets":subgroup_check(),"half_integral_2_by_2":two_by_two()}


if __name__ == "__main__":
    print(run())
