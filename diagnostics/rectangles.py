"""Small independent checks on rectangle rigidity and dyadic rank-one escapes."""
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import log, factorial, gcd, isqrt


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


def rank_one_grid():
    """Compare the determinant obstruction with actual rank-one lifts.
    An integral matrix of rank one factors as two integral vectors by
    choosing a primitive generator of its column line."""
    data = []
    for a in (2,3):
        for modulus in range(2,10):
            n = a*modulus
            square = [min(i,n-i)**2 for i in range(n)]
            best = a*a
            relaxed = a*a
            witness = [a,0,1,0]
            products = {(x*z%n,x*w%n,y*z%n,y*w%n) for x,y,z,w in product(range(n),repeat=4)}
            for x,y,z,w in product(range(n),repeat=4):
                first = gcd(x,y,z,w)
                second = abs(x*w-y*z)//first if first else 0
                if (second%n == 0) != ((x,y,z,w) in products):
                    raise AssertionError("Smith rank and direct products disagree")
                if (x*w-y*z)%n == 0:
                    relaxed = min(relaxed,square[(x-a)%n]+square[y]+square[z]+square[(w-a)%n])
                value = square[(x*z-a)%n]+square[(x*w)%n]+square[(y*z)%n]+square[(y*w-a)%n]
                if value < best:
                    best,witness = value,[x,y,z,w]
            if relaxed > best or (modulus >= 3*a and best != a*a):
                raise AssertionError("rank-one comparison")
            data.append({"a":a,"M":modulus,"liftable_classes":len(products),
                         "minimum_squared_loss":str(F(best,a*a)),
                         "determinant_relaxation":str(F(relaxed,a*a)), "vectors":witness})
    return data


def determinantal_divisor(B, t):
    """GCD of all minors of order t. Consecutive quotients give the Smith entries."""
    if t == 0:
        return 1
    parts = list(combinations(range(len(B)),t))
    perms = []
    for perm in permutations(range(t)):
        inversions = sum(perm[i]>perm[j] for i,j in combinations(range(t),2))
        perms.append(((-1)**inversions,perm))
    d = 0
    for rows,cols in product(parts,repeat=2):
        det = 0
        for sign,perm in perms:
            term = sign
            for i,j in enumerate(perm):
                term *= B[rows[i]][cols[j]]
            det += term
        d = gcd(d,det)
        if d == 1:
            break
    return d


def first_loss():
    tested, patterns, equalities = 0,0,0
    for m in range(2,5):
        for k in range(1,m+1):
            R = m-k
            for a in range(2,7):
                possible = set()
                for rows in combinations(range(m),k):
                    for cols in permutations(range(m),k):
                        for signs in product((-1,1),repeat=k):
                            B = [[a*(i==j) for j in range(m)] for i in range(m)]
                            for i,j,s in zip(rows,cols,signs):
                                B[i][j] -= s
                            low = determinantal_divisor(B,R)
                            high = determinantal_divisor(B,R+1)
                            if low == 0 or high%low:
                                raise AssertionError("invalid Smith entry")
                            possible.add(high//low)
                            patterns += 1
                for M in range(2,11):
                    found = any(x%(a*M)==0 for x in possible)
                    predicted = k<=R and any((a+j)%M==0 for j in (-1,0,1))
                    if found != predicted:
                        raise AssertionError((m,k,a,M,found))
                    tested += 1
                    equalities += found
    return {"cases":tested,"signed_patterns":patterns,"attaining":equalities}


def cyclic_witnesses():
    records = []
    for m in range(2,8):
        for q in (31,101):
            den = q**(m-1)
            b = den + isqrt(den*den//m) - 1
            if b%q == 0:
                b -= 1
            s = q*b
            a,mod = q**m,b**m
            if gcd(a,mod)!=1:
                raise AssertionError("noncoprime example")
            mat = [[s*(i==j)+(j==i+1) for j in range(m)] for i in range(m)]
            mat[-1][0] = (-1)**m*s**m
            # Verify singularity by an explicit nonzero vector. The
            # leading triangular (m-1)-minor has determinant s^(m-1).
            kernel = [(-s)**j for j in range(m)]
            if any(sum(x*y for x,y in zip(row,kernel)) for row in mat):
                raise AssertionError("cyclic kernel")
            if mat[-1][0]%(a*mod):
                raise AssertionError("corner")
            mat[-1][0] = 0
            loss = F(sum((mat[i][j]-a*(i==j))**2 for i,j in product(range(m),repeat=2)), a*a)
            if loss >= 1 or loss != m*(1-F(b,den))**2 + F(m-1,a*a):
                raise AssertionError("threshold")
            records.append([m,q,b,str(loss)])
    return records


def run():
    rows = [compressed(3,3,[([1,1,1],[1,1,1]),([1,3,7],[9,2,1])]),
            compressed(4,2,[([1,1,1,1],[1,1,1,1]),([1,2,3,8],[20,5,4,1]),
                            ([1,5,25,125],[125,25,5,1])])]
    return {"compressed":rows,"weighted_cases":sum(x["matrices"]*x["shapes"] for x in rows),
            "rank_one_examples":[dyadic_chain(m,q) for m in (2,4,8) for q in (1,3,10)],
            "nonabelian_cosets":subgroup_check(),"half_integral_2_by_2":two_by_two(),
            "rank_one_grid":rank_one_grid(), "cyclic":cyclic_witnesses(), "first_loss":first_loss()}


if __name__ == "__main__":
    print(run())
