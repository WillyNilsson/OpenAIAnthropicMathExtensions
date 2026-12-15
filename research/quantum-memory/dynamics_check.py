"""Independent finite diagnostics for Recurrence zeros and exact quantum memory.

Run with python3 -I -S -B dynamics_check.py. No external dependencies.
The tests do not establish the arithmetic input, general bit complexity,
or asymptotic code parameters.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
from random import Random
from runpy import run_path
from types import SimpleNamespace

rec = SimpleNamespace(**run_path(str(Path(__file__).with_name("recurrence.py"))))


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def direct(lag, initial, n):
    v = list(initial)
    while len(v) < n:
        v.append(sum(a*b for a, b in zip(lag, reversed(v))))
    return v[:n]


def companion(roots):
    c = [1]
    for base, multiplicity in roots:
        for _ in range(multiplicity):
            c = [a-b*base for a, b in zip(c+[0], [0]+c)]
    return [-a for a in c[1:]]


def test_polynomial_exceptions():
    # Compare independently generated polynomials and direct evaluation
    # to the discrete root isolator. Degree and all roots vary.
    rng = Random(17063)
    count = 0
    for i in range(6000):
        p = [rng.randrange(-20, 21) for _ in range(rng.randrange(1, 12))]
        if i % 2 == 0:
            for j in range(3):
                p = rec.multiply(p, [-rng.randrange(31), 1]) or [1]
        if not rec.trimmed(p):
            continue
        def at(x):
            return sum(c*x**a for a, c in enumerate(p))
        expect = [at(x) for x in range(41)]
        runs = rec.sign_runs(p, 40)
        check(all(u[2] != v[2] for u, v in zip(runs, runs[1:])))
        check([(x, s) for a, b, s in runs for x in range(a, b+1)]
              == [(x, int(z > 0)-int(z < 0)) for x, z in enumerate(expect)])
        # Before adding the explicit roots all moduli are at most 21
        # by the Cauchy bound. Added roots have size at most 30.
        check(rec.integer_roots(p) == [x for x, z in enumerate(expect) if z == 0])
        count += 1
    print(f"Integer isolation: {count} nonzero polynomials and complete sign runs on 0 through 40.")

    big = 2**240+37
    cases = [
        ([(1, 2)], lambda n: n-big, [big], []),
        ([(2, 2), (3, 2)], lambda n: (n-big)*(2**n+3**n), [big], []),
        ([(2, 3), (3, 3)], lambda n: (n-big)*(n-big-1)*(2**n-3**n),
         [0, big, big+1], []),
        ([(2, 2), (-2, 2), (3, 2), (-3, 2)],
         lambda n: (n-big-1)*(1+(-1)**n)*(2**n+3**n), [big+1], [(1, 2)]),
        ([(1, 20), (2, 20)],
         lambda n: (n-big)*(n**18+3)*(2**n+3), [big], []),
    ]
    for roots, f, points, progressions in cases:
        lag = companion(roots)
        init = [f(t) for t in range(len(lag))]
        check(direct(lag, init, 100) == [f(t) for t in range(100)])
        ans = rec.zero_set(lag, init, 20)
        check(ans["complete"] and ans["points"] == points
              and ans["progressions"] == progressions and ans["order"] == len(lag), ans)
    print("Late polynomial zeros: five exact sets including order 40, two roots of multiplicity 20 and the isolated index 2^240+37.")


def test_trace_tables():
    # The input stream is reconstructed from independent iterations.
    trials = residues = zeros = 0
    for k in (1, 2, 3):
        for lag in product((-1, 0, 1), repeat=k):
            for init in product((0, 1), repeat=k):
                u = direct(lag, init, 132)
                plan = rec.trace_polys(lag, init)
                P, prefix = plan["step"], plan["offset"]
                if not plan["modes"]:
                    check(not any(u[prefix:]))
                else:
                    # Independent check of traces by explicit companion powers.
                    C = [list(lag)]+[[int(j == i) for j in range(k)]
                                           for i in range(k-1)]
                    power = eye(k)
                    sums = []
                    for j in range(len(u)+P*k):
                        sums.append(sum(power[i][i] for i in range(k))
                                    - (prefix if j == 0 else 0))
                        power = mm(power, C)
                    for a, rows in enumerate(plan["tables"]):
                        residues += 1
                        for t in range((len(u)-1-prefix-a)//P+1):
                            expr = sum(rec.value(row, t)*sums[P*(t+j)]
                                       for j, row in enumerate(rows))
                            check(expr == u[prefix+a+P*t])
                            zeros += int(not expr)
                trials += 1
    print(f"Trace bases: {trials} inputs, {residues} polynomial sections and {zeros} sampled zeros.")

    for low, scale, exp in product(range(5), range(1, 7), range(9)):
        end = low+scale*2**exp
        for m in {0, 1, end-1, end, end+1, 2*end+1}:
            check(rec.in_bound(m, (low, scale, exp)) == (m <= end))
    check(rec.in_bound(10**1000, (1, 3, 10**120)))
    print("Symbolic window: small exact endpoints and one unexpanded power of two.")


def test_shortcuts():
    # Public inputs are the seven specified examples on the MPI Skolem tool.
    # This file never contacts that tool. The last two examples are outside
    # the scope of our general modular shortcut.
    bench = [
        ([2, -4, 4], [0, 0, 1], [0, 1, 4, 6, 13, 52]),
        ([31, -384, 230, -6175, 4225], [-1, 1, 59, 961, 11519], []),
        ([9, -10, 522, -4745, 4225], [-30, -27, 0, 469, 1762], [2]),
        ([6, -26, 66, -130, 150, -125], [0, 3, 11, -12, -125, -177], [0]),
        ([6, -25, 66, -120, 150, -89, 18, -1],
         [0, 0, -48, -120, 0, 520, 624, -2016], [0, 1, 4]),
        ([10, -19, 532, -5267, 8970, -4225],
         [12, 49, 374, 6003, 21520, 150773], None),
        ([10, -19, 532, -5267, 8970, -4225],
         [76, 499, 4134, 37393, 228720, 1799543], None)]
    filters = 0
    sizes = []
    for c, v, expect in bench:
        cover = rec.candidates(c, v, 2**128)
        proof = rec.screen(c, v, cover, [65537, 1000000007, 1000000009])
        check(proof["complete_through_bound"] and not proof["progressions"])
        check(proof["points"] == (expect or []))
        sizes.append(len(cover["candidates"]))
        ans = rec.zero_set(c, v)
        check(ans["complete"] == (expect is not None))
        finite = [j for j, x in enumerate(direct(c, v, 2001)) if x == 0]
        if expect is not None:
            check(ans["points"] == expect == finite and not ans["progressions"])
            for p, L, survivors in ans["sections"][0]["filters"]:
                # Verify the modular matrix period on every unit vector.
                for j in range(len(c)):
                    start = [int(i == j) for i in range(len(c))]
                    x = rec.terms(c, start, L+len(c), p)
                    check(x[L:] == start)
                filters += 1
        else:
            check(not finite and not ans["points"] and not ans["progressions"])
    print(f"Published benchmarks: five complete modular certificates using {filters} filters, two unresolved by the generic shortcut.")

    check(sizes == [6, 0, 1, 1, 3, 1, 5])
    print("Finite lifting through 2^128: all seven examples settled from 17 candidates.")
    # A true late zero survives modular screening beyond the direct prefix.
    late = rec.candidates([2,-1], [-2**120,1-2**120], 2**128)
    check(late["candidates"] == [2**120])
    check(rec.screen([2,-1],[-2**120,1-2**120],late,[31,103])["unresolved"] == [2**120])
    # Small exhaustive comparison, including the zero eigenvalue.
    hits = count = 0
    for k in (1, 2, 3):
        for lag in product((-1, 0, 1), repeat=k):
            for init in product((0, 1), repeat=k):
                rows = rec.candidates(lag, init, 177)
                candidates = set(rows["candidates"])
                progressions = rows["progressions"]
                v = direct(lag, init, 178)
                for i, x in enumerate(v):
                    infinite = any(i >= a and (i-a) % p == 0 for a,p in progressions)
                    check(not infinite or x == 0)
                    check(x != 0 or i in candidates or infinite)
                    if i in candidates:
                        check(x % 971 == rec.evaluate_mod(lag,init,i,971))
                    hits += int(x == 0)
                    count += 1
    print(f"Bounded lifting: {count} direct comparisons including {hits} zero terms, and one 121-bit unresolved true candidate.")

    # Separate reproduction of the known lifting mechanism for the
    # survey example (the penultimate input only).
    a = direct(bench[-2][0], bench[-2][1], 48+6)
    check([x % 48 for x in a[:6]] == [x % 48 for x in a[48:]])
    check([i for i, x in enumerate(a[:48]) if x % 48 == 0] == [36])
    for th in ((8, 1), (-4, 7)):
        w = (1, 0)
        for t in range(1, 25):
            w = ((th[0]*w[0]-th[1]*w[1]) % 23, (th[0]*w[1]+th[1]*w[0]) % 23)
            if t % 12 == 0:
                check(w == ((0, 21) if t == 12 else (19, 0)))
    print("Former order-six example only: residue 36 modulo 48 and both Gaussian orbit returns modulo 23.")

    # Separately verify finite residues of the new input.
    u = direct(bench[-1][0], bench[-1][1], 54)
    check([x % 48 for x in u[:6]] == [x % 48 for x in u[48:]])
    check([i for i, x in enumerate(u[:48]) if x % 48 == 0] == [4])
    print("New order-six example: necessary residue 4 modulo 48, no conclusion about unbounded nonvanishing.")


def order_six_residue(bits):
    # Stay in Z[i]/(2^bits), with A=-4+7i, B=8+i.
    M = 1 << bits
    def mul(z, w):
        a,b = z
        c,d = w
        return (a*c-b*d) % M, (a*d+b*c) % M
    a, b = (-4, 7), (8, 1)
    x = y = (1, 0)
    t = 0
    for j in range(bits):
        z = t+8*x[0]-2*x[1]+68*y[0]
        if (z >> j) & 1:
            t += 1 << j
            x, y = mul(x, a), mul(y, b)
        a, b = mul(a, a), mul(b, b)
    check((t+8*x[0]-2*x[1]+68*y[0]) % M == 0)
    return t


def verify_new_variant():
    # An independent evaluation via x^t modulo the degree-six polynomial.
    from hashlib import sha256
    nbits = 4096
    M = 1 << nbits
    c = [10, -19, 532, -5267, 8970, -4225]
    v = [76, 499, 4134, 37393, 228720, 1799543]

    def mul(a, b):
        p = rec.multiply(a, b)+[0]*11
        for i in range(10, 5, -1):
            t = p[i] % M
            for j, r in enumerate(c):
                p[i-j-1] += r*t
        return [x % M for x in p[:6]]

    t = order_six_residue(nbits)
    r = [1]
    for digit in bin(t)[2:]:
        r = mul(r, r)
        if digit == "1":
            r = mul(r, [0, 1])
    check(sum(x*y for x, y in zip(v, r)) % M == 0)
    digest = sha256(t.to_bytes(nbits//8, "big")).hexdigest()
    check(t.bit_length() == 4093 and digest ==
          "b16c89b03f02870f1ca78288abd2df3cdb6832963e0b9eb3541df2a7547f6312")
    print(f"New variant: the unique possible index mod 2^4096 has 4093 bits, residue SHA256 {digest}.")


def mm(A, B):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*B)] for row in A]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def test_clock():
    count = 0
    for lag in product(range(-1, 2), repeat=3):
        v = (0, 1, -3)
        B = 4
        A = [[0, 1, 0], [0, 0, 1], list(reversed(lag))]
        states = list(product(range(3), (1, -1)))
        P = [[Q(1,6)+Q(s*t*A[i][j],2*B) for j,t in states] for i,s in states]
        check(min(map(min, P)) > 0 and all(sum(row) == 1 for row in P))
        check(all(sum(col) == 1 for col in zip(*P)))
        dist = [eye(6)[0]]
        for j, f in enumerate(direct(lag, v, 14)):
            z = Q(sum(x*s*v[i] for x,(i,s) in zip(dist[0], states)), 3)
            check(z == Q(f,3*B**j))
            rz = Q(1,2)-z/8
            error = 1/(4+1/rz)
            weights = [1-2*error/r for r in (Q(1,2), rz, Q(1,2))]
            check(min(weights) >= 0 and sum(weights) == 1)
            check((error <= Q(1,6)) == (f >= 0))
            dist = mm(dist, P)
            count += 1
    print(f"Markov clocks: {count} direct rational evolutions and classical error comparisons.")


def transpose(A):
    return [list(z) for z in zip(*A)]


def flatten(A):
    return [x for row in A for x in row]


def trace(A):
    return sum(row[i] for i, row in enumerate(A))


def linear_combination(a, matrices):
    return [[sum(c*x for c,x in zip(a, col)) for col in zip(*rows)]
            for rows in zip(*matrices)]


def inverse(A):
    d = len(A)
    v, p = rec.echelon([r+e for r,e in zip(A, eye(d))])
    check(p == list(range(d)))
    return [r[d:] for r in v]


def nullspace(A):
    a, pivots = rec.echelon(A)
    d = len(A[0])
    out = []
    for j in range(d):
        if j in pivots:
            continue
        x = [0]*d
        x[j] = 1
        for row, i in zip(a, pivots):
            x[i] = -row[j]
        out.append(x)
    return out


def rank(rows):
    return len(rec.echelon(rows)[1])


def coords(basis, x):
    B = [flatten(a) for a in basis]
    pivots = rec.echelon(B)[1]
    y = flatten(x)
    a = rec.solve([[row[j] for row in B] for j in pivots], [y[j] for j in pivots])
    check(linear_combination(a, basis) == x)
    return a


def algebra_profile(states):
    # All matrices in these fixtures are rational and symmetric.
    d = len(states[0])
    tau = linear_combination([Q(1,len(states))]*len(states), states)
    k = rec.echelon(tau)[1]
    w = [[row[i] for i in k] for row in tau]
    v = mm(inverse(mm(transpose(w), w)), transpose(w))
    d = len(k)
    mean = mm(mm(v, tau), w)
    inv = inverse(mean)
    signals = [mm(mm(v, x), w) for x in states]
    generators = []
    for x in signals:
        a = mm(x, inv)
        for _ in range(d*d):
            if rank([flatten(u) for u in generators+[a]]) == len(generators):
                break
            generators.append(a)
            a = mm(mm(mean, a), inv)
    # The test below independently closes under the modular map, even
    # when a later label first enters an already generated subspace.
    for y in generators:
        check(rank([flatten(u) for u in generators+[mm(mm(mean, y), inv)]])
              == len(generators))
    basis = [eye(d)]
    for x in basis:
        for a in generators:
            u = mm(x, a)
            if rank([flatten(z) for z in basis+[u]]) > len(basis):
                basis.append(u)
    left = [transpose([coords(basis, mm(x, y)) for y in basis]) for x in basis]
    commutators = []
    for x in basis:
        blocks = [flatten(linear_combination([1,-1], [mm(x,b), mm(b,x)]))
                  for b in basis]
        commutators.extend(transpose(blocks))
    cn = nullspace(commutators)
    Z = [linear_combination(a, basis) for a in cn]
    regular = [linear_combination(a, left) for a in cn]
    zleft = [transpose([coords(Z, mm(x, y)) for y in Z]) for x in Z]
    z = rec.solve([[trace(mm(x,y)) for x in zleft] for y in zleft],
                  [trace(l) for l in regular])
    powers = linear_combination(z, zleft)
    sizes = [r for r in range(1,d+1)
             for _ in nullspace(linear_combination([1,-r*r], [powers, eye(len(Z))]))]
    gram = [[trace(mm(x,y)) for x in left] for y in left]
    tuple_left = [linear_combination(rec.solve(gram,
                   [trace(mm(a,b)) for b in basis]), left) for a in signals]
    return sizes, tuple_left


def intertwiner(A, B):
    a, b = len(A[0]), len(B[0])
    cols = []
    for i, j in product(range(b), range(a)):
        E = [[int((s,t) == (i,j)) for t in range(a)] for s in range(b)]
        row = []
        for x,y in zip(A, B):
            row += flatten(linear_combination([1,-1], [mm(E, x), mm(y, E)]))
        cols.append(row)
    return len(cols)-rank(cols)


def twist(states, w):
    # Rational Householder conjugation.
    a = linear_combination([1, -Q(2,sum(x*x for x in w))],
                           [eye(len(w)), [[x*y for x in w] for y in w]])
    return [mm(mm(a, x), a) for x in states]


def test_profile():
    X = [[0, 1], [1, 0]]
    I = eye(2)
    Z = [[1, 0], [0, -1]]
    base = [linear_combination([Q(1,2), sign*Q(1,5)], [I, x])
            for x in (X, Z) for sign in (-1, 1)]
    redundant = [[[Q((1,2)[i%2], 3)*x[i//2][j//2] if i%2 == j%2 else 0
                   for j in range(4)] for i in range(4)] for x in base]
    nullpad = [[row+[0] for row in x]+[[0]*3] for x in base]
    rare = [[[(2+sign)*Q(1,6), 0], [0, (4-sign)*Q(1,6)]]
            for sign in (0, 1, -1, 0)]
    scaled = [linear_combination([Q(1,2), Q(1,4)], [x,I]) for x in base]
    both = [[[Q(2,3)*x[i][j] if i<2 and j<2
              else Q(int(i == j and i == 2),3) for j in range(3)]
              for i in range(3)] for x in base]
    cases = [(base, [2]), (twist(redundant, [1,3,4,5]), [2]),
             (twist(nullpad, [1,2,4]), [2]), (rare,[1,1]), (scaled,[2]),
             (twist(both,[1,3,2]),[1,2]), ([base[0]]*4,[1])]
    tuples = []
    for states, answer in cases:
        dims, t = algebra_profile(states)
        check(dims == answer, dims)
        tuples.append(t)
    own = [intertwiner(t,t) for t in tuples]
    for i,j in combinations(range(len(tuples)), 2):
        check((own[i]+own[j] == 2*intertwiner(tuples[i], tuples[j]))
              == (i < 3 and j < 3))
    print("Sufficiency: seven rational block lists and 21 pair comparisons, including a rotated redundant state and a singular mean.")


def gf8(x, y):
    # Polynomial basis modulo x^3+x+1.
    z = 0
    for _ in range(3):
        if y & 1:
            z ^= x
        x = (x << 1) ^ (11 if x & 4 else 0)
        y >>= 1
    return z


def binary(rows):
    # The integer for one field vector encodes its binary coordinates.
    return [sum(gf8(e, b) << (3*j) for j,e in enumerate(row))
            for row in rows for b in (1, 2, 4)]


def binary_rank(rows):
    reduced = {}
    for x in rows:
        while x:
            col = x.bit_length()-1
            if col in reduced:
                x ^= reduced[col]
            else:
                reduced[col] = x
                break
    return len(reduced)


def test_code():
    # A finite analogue on the projective line, with length 8 and
    # polynomials of degree at most two. Sum of every power through
    # degree six is zero, so transpose(G) is a check on the square.
    G = [[1, x, gf8(x,x)] for x in range(8)]
    H = transpose(G)
    C = [tuple(a ^ gf8(b,x) ^ gf8(c,gf8(x,x)) for x in range(8))
         for a,b,c in product(range(8),repeat=3)]
    def translate(z):
        return tuple(v ^ int(i < 2) for i,v in enumerate(z))
    T = [translate(z) for z in C]
    check(len(set(C)) == len(set(T)) == 512 and not set(C).intersection(T))
    for J in combinations(range(8),3):
        for law in (C, T):
            check(len({tuple(z[j] for j in J) for z in law}) == 512)

    def form(z):
        M = [[int(i == j) for j in range(8)]+G[i] for i in range(8)]
        M += [[gf8(a, b) for a,b in zip(row,z)]+[0]*3 for row in H]
        return binary(M)

    blank = form(C[0])
    ranks = []
    for law, expected in ((C, 24), (T, 30)):
        for z in law:
            q = form(z)
            check(binary_rank(q) == expected)
            if any(z):
                check(binary_rank([a^b for a,b in zip(q, blank)]) >= 6)
        ranks.append(expected)
    # Differences are linear in the flags. All pairs are accounted
    # for by these 1023 nonzero differences.
    print("Coded Pauli families: 56 three-position marginals in both cosets, 1024 binary ranks and 1023 nonzero difference ranks.")
    check([9+66-r for r in ranks] == [51,45])
    print("Finite reversal on 75 qubits: exact quantum costs 24 and 30, exact total bits 51 and 45.")


def test_syndrome():
    # Enumerate binary commutations, trace independence and the
    # covering argument for every pair of 2 by 2 matrices.
    def markers(M):
        return [(1,0), (2,0), (0,4 | (M & 3)), (0,8 | (M >> 2))]
    def parity(x):
        return x.bit_count() & 1
    def symp(u, v):
        return parity((u[0] & v[1]) ^ (u[1] & v[0]))
    def r(M):
        return binary_rank([M & 3, M >> 2])
    def word(M, x):
        a,b = 0,0
        for i,p in enumerate(markers(M)):
            if (x >> i) & 1:
                a ^= p[0]
                b ^= p[1]
        return a,b

    budgets = 0
    for M in range(16):
        words = [word(M,i) for i in range(16)]
        check(len(set(words)) == 16)
        radical = [x for x in words if not any(symp(x,y) for y in words)]
        check(len(radical) == 1 << (4-2*r(M)))
        # Every syndrome restricts to a definite difference of central
        # characters. The logical entangled projectors have rank one.
        for e in range(16):
            vals = [parity(e & i) for i,w in enumerate(words) if w in radical]
            count = sum([parity(z & i) for i,w in enumerate(words)
                         if w in radical] == vals for z in range(16))
            check(count == 4**r(M))
        for N in range(16):
            for bad in range(16):
                kept = [k for k in range(4) if not ((bad >> k) & 1)]
                if all(symp(markers(M)[i], markers(M)[j]) ==
                       symp(markers(N)[i], markers(N)[j])
                       for i,j in combinations(kept, 2)):
                    check(bad.bit_count() >= r(M^N))
                    budgets += 1
    print(f"Pauli signs: 256 logical syndrome multiplicities and {budgets} commutation covers.")


def test_two_body():
    inc = [sum(1 << i for i in J) for J in combinations(range(5), 3)]
    check(binary_rank(inc) == 5)
    check(all(binary_rank(s) == 3 for s in combinations(inc, 3)))
    check(any(binary_rank(s) < 4 for s in combinations(inc, 4)))
    # Tensor Bell operators at one site have exactly four joint
    # sign strings per parity, and these fill the sixteen oriented cases.
    for s,t in product(range(2), repeat=2):
        words = [(x, s^t^x^z, z) for x,z in product(range(2), repeat=2)]
        check(len(set(words)) == 4 and all(sum(w) % 2 == s^t for w in words))
    eta, p = Q(9,10), Q(1,20)
    def loss(x):
        d = p-x
        a, b = (1-x)/4, 3*x/4
        return (max(abs(d), eta*(2*a/3-d))+max(abs(d),eta*(2*b/3+d)))/2
    # Intersection of every pair of affine functions within each maximum,
    # including endpoints. An optimum of the piecewise linear sum occurs there.
    candidates = {Q(0), Q(1)}
    for flip in [False, True]:
        def lines(x):
            d = (x-p) if flip else (p-x)
            a = 3*x/4 if flip else (1-x)/4
            return [d, -d, eta*(2*a/3-d)]
        z, o = lines(Q(0)), lines(Q(1))
        for i,j in combinations(range(3), 2):
            c = z[j]-z[i]
            b = o[i]-o[j]+c
            if b and 0 <= c/b <= 1:
                candidates.add(c/b)
    check(min((loss(x),x) for x in candidates) == (Q(21,275), Q(1,110)))
    check(eta*(1+2*p)/12 == Q(33,400) > Q(21,275))
    print("Two-body checks: 120 independent triples and directed errors 21/275 and 33/400.")


if __name__ == "__main__":
    test_polynomial_exceptions()
    test_trace_tables()
    test_shortcuts()
    verify_new_variant()
    test_clock()
    test_profile()
    test_code()
    test_syndrome()
    test_two_body()
