"""Exact finite tests for observation.tex. Python 3.11+ standard library.

Run from any directory with python -I -S -B check.py. None of these tests
substitutes for the general proofs. All comparisons use integers/Fractions.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product, combinations
from math import comb, factorial, prod


def check(value, *context):
    if not value:
        raise AssertionError(context)


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def compose(a, b):
    return tuple(a[i] for i in b)


def cycles(p):
    unseen, parts = set(range(len(p))), []
    while unseen:
        u, part = min(unseen), []
        while u in unseen:
            unseen.remove(u)
            part.append(u)
            u = p[u]
        parts.append(tuple(part))
    return tuple(parts)


def connected(s, t):
    reached = {0}
    while True:
        new = reached | {s[i] for i in reached} | {t[i] for i in reached}
        if new == reached:
            return len(new) == len(s)
        reached = new


def partitions(j):
    """Restricted growth strings, one for each equality pattern of labels."""
    if j == 1:
        yield (0,)
        return
    for v in partitions(j - 1):
        for i in range(max(v) + 2):
            yield v + (i,)


def falling(n, a):
    return prod(range(n - a + 1, n + 1))


def interp(nodes, x):
    nodes = tuple(nodes)
    return tuple(prod(Q(x - y, t - y) for y in nodes if y != t) for t in nodes)


def frame(m, wedge):
    """The actual signed matrices as tuples of sparse column maps."""
    levels = ((m - 1) // 2, (m + 1) // 2)
    cols, rows = (tuple(x for x in range(1 << m)
                        if not wedge or x.bit_count() == lv) for lv in levels)
    rid = {x: j for j, x in enumerate(rows)}
    mats = []
    for i in range(m):
        bit = 1 << i
        entries = {}
        for a, v in enumerate(cols):
            if wedge and v & bit:
                continue
            entries[a] = (rid[v ^ bit], (-1) ** (v & (bit - 1)).bit_count())
        mats.append(entries)
    check(len(cols) == len(rows))
    return len(cols), mats


def adjoint(a):
    return {i: (j, t) for j, (i, t) in a.items()}


def multiply(a, b):
    return {j: (a[i][0], t * a[i][1]) for j, (i, t) in b.items() if i in a}


def flatten(a):
    return Counter({(i, j): t for j, (i, t) in a.items()})


def verify_matrices(m):
    for wedge in (False, True):
        d, mats = frame(m, wedge)
        rank = comb(m - 1, (m - 1) // 2) if wedge else d
        count = (m + 1) // 2 if wedge else m
        check(all(len(x) == rank == len(adjoint(x)) for x in mats))
        for left in (mats, list(map(adjoint, mats))):
            degree = Counter(j for x in left for j in x)
            check(degree == {j: count for j in range(d)}, m, wedge)
        for a, b in combinations(mats, 2):
            check(not set(flatten(a)).intersection(flatten(b)))
        if not wedge:
            for a, b in combinations(mats, 2):
                check(flatten(multiply(a, b)) ==
                      Counter({k: -v for k, v in flatten(multiply(b, a)).items()}))
            continue
        # The complete coefficient equations for V(z)V(z)*V(z) = ||z||^2 V(z).
        for i, j, l in product(range(m), repeat=3):
            a, b, c = mats[i], adjoint(mats[j]), mats[l]
            pt = flatten(multiply(multiply(a, b), c))
            pt.update(flatten(multiply(multiply(c, b), a)))
            expected = Counter()
            if i == j:
                expected.update(flatten(c))
            if l == j:
                expected.update(flatten(a))
            check(pt == expected, m, i, j, l)


@cache
def word_data(s, t):
    """Group each equality partition by its cycle traces.

    For a trace starting on the output space, a creation followed by
    annihilation tests that mode for occupation. A nonzero Clifford trace
    requires even multiplicity of each index. A nonzero wedge trace
    additionally requires strict alternation after grouping equal labels.
    """
    rings = cycles(compose(inverse(s), t))
    rows = Counter()
    for assignment in partitions(len(s)):
        sign = 1
        conditions = []
        wedge_ok = True
        cliff_ok = True
        for ring in rings:
            labels = tuple(b for a in ring
                           for b in (assignment[a], assignment[t[a]]))
            sign *= (-1) ** sum(a > b for j, a in enumerate(labels)
                                for b in labels[j + 1:])
            occupied = vacant = 0
            for b in set(labels):
                sides = [i % 2 for i, z in enumerate(labels) if z == b]
                if len(sides) % 2:
                    cliff_ok = False
                if any(a == b1 for a, b1 in zip(sides, sides[1:])):
                    wedge_ok = False
                if sides[0] == 0:
                    occupied += 1
                else:
                    vacant += 1
            conditions.append((occupied, vacant))
        if cliff_ok:
            rows[(max(assignment) + 1, tuple(sorted(conditions)) if wedge_ok else None)] += sign
    return tuple((q, c, n) for (q, c), n in rows.items() if n)


@cache
def scaled_traces(data, j, m):
    """I divided by d^(c-j). Independent of Bell padding."""
    x = y = Q(0)
    for q, conditions, n in data:
        if q > m:
            continue
        w = n * falling(m, q)
        x += w
        if conditions is not None:
            y += w * prod(Q(falling((m + 1) // 2, r) * falling((m - 1) // 2, s),
                            falling(m, r + s)) for r, s in conditions)
    return x / m**j, y * Q(2, m + 1)**j


def moment(s, t, m):
    c = len(cycles(compose(inverse(s), t)))
    x, y = scaled_traces(word_data(s, t), len(s), m)
    return c, x, y


def direct_moments(m, j, wedge):
    """Independent expansion directly in the entries of the density matrix."""
    d, mats = frame(m, wedge)
    entries = Counter()
    for a in mats:
        pairs = tuple(flatten(a).items())
        for ((i, b), u), ((l, f), v) in product(pairs, repeat=2):
            entries[i, b, l, f] += u * v
    norm = sum(w for (i, b, l, f), w in entries.items() if i == l and b == f)
    ps = tuple(permutations(range(j)))
    pm = {p: inverse(p) for p in ps}
    states = tuple(product(range(d), repeat=j))
    reindexed = {p: tuple(tuple(a[h] for h in pm[p]) for a in states) for p in ps}
    count = 0
    for s, t in product(ps, repeat=2):
        c, x, y = moment(s, t, m)
        expected = (y if wedge else x) * Q(d)**(c - j)
        total = 0
        for a, e in zip(states, reindexed[s]):
            for b, f in zip(states, reindexed[t]):
                z = 1
                for ind in zip(a, b, e, f):
                    z *= entries.get(ind, 0)
                    if z == 0:
                        break
                total += z
        check(Q(total, norm**j) == expected, s, t, wedge, expected, total, norm)
        count += 1
    return count


def shared_helper_moment(s, t, m):
    """I*d^(j-c) for a shared helper. Clifford vs wedge plus clock blocks."""
    d, w = frame(m, True)
    e, x = frame(m, False)
    weight = Q(m+2, m*m)
    check(0 < weight < 1)
    rings = cycles(compose(inverse(s), t))
    qx = qy = 0
    @cache
    def traces(word):
        result = []
        for mats, dim, a in [(x, e, Q(1, m)), (w, d, Q(2, m+1))]:
            acc = {i: (i, 1) for i in range(dim)}
            for i, z in enumerate(word):
                acc = multiply(acc, adjoint(mats[z]) if i % 2 else mats[z])
            result.append(Q(sum(v for i, (j, v) in acc.items() if i == j), dim)
                          * a**(len(word)//2))
        clock = int((sum(word[::2])-sum(word[1::2])) % m == 0) * Q(1, m)**(len(word)//2)
        return result[0], (1-weight)*result[1]+weight*clock
    for assignment in product(range(m), repeat=len(s)):
        px = py = 1
        for ring in rings:
            word = tuple(b for a in ring for b in (assignment[a], assignment[t[a]]))
            ax, ay = traces(word)
            px *= ax
            py *= ay
        qx += px
        qy += py
    return qx, qy


def verify_small():
    for m in (3, 5):
        cases = 0
        for j in (1, 2, 3):
            for s, t in product(permutations(range(j)), repeat=2):
                x, y = shared_helper_moment(s, t, m)
                check(x == y, m, s, t, x, y)
                cases += 1
        s = (1, 2, 3, 0)
        x, y = shared_helper_moment(s, inverse(s), m)
        print(f"Shared helper m={m}, {cases} equalities. Fourth test: {x} vs {y}.")
        check(x != y, m)


def small_terminal_pair():
    """Unital 8 x 8 x 3 example, only rational normalized word traces."""
    _, ext = frame(3, True)

    @cache
    def trace(word):
        reduced = []
        for i in word:
            if i == 0:
                continue
            if reduced and i == reduced[-1]:
                reduced.pop()
            else:
                reduced.append(i)
        if len(reduced) % 4:
            g = Q(0)
        else:
            c = Q(-11, 16)
            g, b = Q(1), c
            for _ in range(len(reduced)//4):
                g, b = b, 2*c*b-g
        acc = {i: (i, 1) for i in range(3)}
        for i, z in enumerate(word):
            acc = multiply(acc, adjoint(ext[z]) if i % 2 else ext[z])
        w = sum(v for i, (j, v) in acc.items() if i == j)
        clock = int((sum(word[::2])-sum(word[1::2])) % 5 == 0)
        r = len(word)//2
        return g / 3**r, Q(w, 8*2**r)+Q(5*clock, 8*3**r)

    def test(s, t):
        rings = cycles(compose(inverse(s), t))
        x = y = Q(0)
        for indices in product(range(3), repeat=len(s)):
            a = b = Q(1)
            for ring in rings:
                px, py = trace(tuple(z for i in ring for z in (indices[i], indices[t[i]])))
                a *= px
                b *= py
            x += a
            y += b
        return x, y

    for j in (1, 2, 3):
        for s, t in product(permutations(range(j)), repeat=2):
            x, y = test(s, t)
            check(x == y, s, t, x, y)
    check(test((1, 2, 0), (2, 0, 1)) == (Q(5, 8), Q(5, 8)))
    x, y = test((1, 2, 3, 0), (3, 0, 1, 2))
    print(f"D=8, m=3. 41 equalities. Scaled fourth test: {x} vs {y}, raw {x/64} vs {y/64}.")
    check(x != y, x, y)


def direct_eight():
    """Build the two real 64 x 64 densities and trace partial-transpose powers.

    Each coefficient of a slice has the form s*sqrt(a/r). Use a common
    denominator for the density and exact quadratic integers for its entries.
    This computation never constructs permutation cycles or reduces words.
    """
    from math import isqrt
    _, ext = frame(3, True)
    good = [{(a, a): (1, 32) for a in range(8)},
            {(a, a): ((-1)**(a//4), 32) for a in range(8)},
            {(a ^ 4, a): (1, 27) for a in range(8)}]
    good[2].update({(a, a): ((-1)**(a//4 + a % 2), 5) for a in range(8)})
    bad = []
    for z, mapping in enumerate(ext):
        block = {(i, j): (s, 3) for j, (i, s) in mapping.items()}
        block.update({(3+(a+z) % 5, 3+a): (1, 2) for a in range(5)})
        bad.append(block)
    for slices, denom, rad, fourth in [(good, 96, 15, Q(851, 221184)),
                                       (bad, 6, 6, Q(2003, 663552))]:
        rho = {}
        h = {}

        def add(key, pair, matrix):
            a, b = matrix.get(key, (0, 0))
            matrix[key] = (pair[0]+a, pair[1]+b)

        def mul(x, y):
            return (x[0]*y[0]+rad*x[1]*y[1], x[0]*y[1]+x[1]*y[0])

        for z, w in enumerate(slices):
            for (i, j), (a, u) in w.items():
                for (p, q), (b, v) in w.items():
                    r = isqrt(u*v)
                    if r*r == u*v:
                        val = (a*b*r, 0)
                    else:
                        r = isqrt(u*v//rad)
                        check(rad*r*r == u*v)
                        val = (0, a*b*r)
                    add((i, j, p, q), val, rho)
                for t, w2 in enumerate(slices):
                    b, v = w2.get((i, j), (0, u))
                    r = isqrt(u*v)
                    if r*r == u*v:
                        add((z, t), (a*b*r, 0), h)
                    else:
                        check(u*v == 160)
                        add((z, t), (0, 4*a*b), h)  # helper Gram uses sqrt(10)
        for i, j in product(range(3), repeat=2):
            check(h[i, j] == (int(i == j)*8*denom//3, 0))
        left, right, pt = {}, {}, {}
        scale = 8*denom
        for (i, j, p, q), v in rho.items():
            if j == q:
                add((i, p), v, left)
            if i == p:
                add((j, q), v, right)
            add((8*i+q, 8*p+j), v, pt)
        for mat in (left, right):
            for i, j in product(range(8), repeat=2):
                check(mat.get((i, j), (0, 0)) == (int(i == j)*denom, 0))
        byrow = [[] for _ in range(64)]
        for (a, b), z in pt.items():
            byrow[a].append((b, z))
        square = {}
        for (a, c), z in pt.items():
            for b, v in byrow[c]:
                add((a, b), mul(z, v), square)
        for w, order, expected in [(pt, 3, Q(5, 512)), (square, 4, fourth)]:
            result = {}
            for (i, j), z in square.items():
                add(0, mul(z, w.get((j, i), (0, 0))), result)
            r, t = result[0]
            check(t == 0 and Q(r, scale**order) == expected, order, t, Q(r, scale**order))
    print("Both explicit 64 x 64 matrices passed exact marginal and partial transpose tests.")

def graph_types(j):
    """Connected, no parallel edges, modulo simultaneous relabeling and reversal."""
    ps = list(permutations(range(j)))
    pinv = {p:inverse(p) for p in ps}
    collect = {}
    seen = set()
    for s,t in product(ps,repeat=2):
        if (s,t) in seen or any(i==s[i] or i==t[i] or s[i]==t[i] for i in range(j)):
            continue
        if not connected(s,t):
            continue
        def conj(p,a):
            return compose(compose(p,a),pinv[p])
        orbit=set()
        aut=0
        for p in ps:
            u,v=conj(p,s),conj(p,t)
            aut+=int((u,v)==(s,t))
            orbit.add((u,v))
            orbit.add((pinv[u],pinv[v]))
        seen.update(orbit)
        collect[s,t]=(aut,(pinv[s],pinv[t]) in {(conj(p,s),conj(p,t)) for p in ps})
    return collect


def marked_matchings(q, target):
    """Complete the 2j marked entries of a reduced colored graph.

    A row lists (column, marker). Zero denotes an unvaried entry and
    markers +1,...,+j and -1,...,-j identify the individual tensor phases.
    """
    s, t = target
    j, d = len(s), 4*q
    si, ti = inverse(s), inverse(t)
    tiles = [{} for _ in range(q)]
    reserved = set()
    for i in range(j):
        for a,b,w in [(i,i,i+1),(si[i],ti[i],-i-1)]:
            check(a not in tiles[i] and (a,b) not in reserved)
            tiles[i][a] = (b, w)
            reserved.add((a,b))
    for tile in tiles:
        fixed = {b for b,_ in tile.values()}
        owner = {}

        def augment(a, tried):
            for b in range(d):
                if b in fixed or b in tried or (a,b) in reserved:
                    continue
                tried.add(b)
                if b not in owner or augment(owner[b],tried):
                    owner[b] = a
                    return True
            return False

        for a in range(d):
            if a not in tile:
                check(augment(a,set()),q,j,a)
        for b,a in owner.items():
            tile[a] = (b,0)
            reserved.add((a,b))
        check(len(tile)==d and {b for b,_ in tile.values()} == set(range(d)))
    check(len(reserved)==d*q)
    return tuple(tuple(tile[i] for i in range(d)) for tile in tiles)


def dual_coefficient(q, target, test):
    """Take a finite Fourier coefficient without forming all 4^(2j) states.

    Sum over helper labels and trace cycles. Marker exponents are added
    modulo 4. Every occupied matrix entry has the same absolute value.
    """
    rows = marked_matchings(q,target)
    d, j = 4*q, len(target[0])
    cols = tuple({b:(a,w) for a,(b,w) in enumerate(tile)} for tile in rows)
    s,t=test
    k=len(s)
    rings=cycles(compose(inverse(s),t))

    @cache
    def trace(word):
        counts=Counter()
        for start in range(d):
            acc = [0]*(2*j)
            u = start
            for z,name in enumerate(word):
                u, mark = (cols if z%2 else rows)[name][u]
                if mark:
                    idx = mark-1 if mark>0 else j-mark-1
                    acc[idx] = (acc[idx]+(-1)**z) % 4
            if u==start:
                counts[tuple(acc)]+=1
        return counts

    # Signed average, weight 2 Re chi. Covers both orientations.
    desired=(1,)*j+(3,)*j
    def match(indices):
        components=[]
        for r in rings:
            cf=trace(tuple(b for i in r for b in (indices[i],indices[t[i]])))
            if not cf:
                return 0
            components.append(cf)
        def pairs(needs, stop):
            if stop==0:
                return components[0][needs]
            return sum(a*pairs(tuple((y-z)%4 for y,z in zip(needs,key)),stop-1)
                       for key,a in components[stop].items())
        return (pairs(desired,len(rings)-1)+pairs(desired[::-1],len(rings)-1))
    total=0
    for indices in product(range(q),repeat=k):
        if all(i in indices for i in range(j)):
            total+=match(indices)
    return Q(total, d**len(rings)*q**(k+1-len(rings)))


def normalized_difference(h,m):
    c,x,y=moment(*h,m)
    return m**(c-1)*(x-y)


def verify_correction(k,m,packet=None):
    q=k
    types={}
    for j in range(3,k+1):
        types.update(graph_types(j))
    scale={i:normalized_difference(i,m) for i in types}
    goal = {i: Q(0) for i in types}
    if packet is not None:
        goal[next(i for i in types if len(i[0]) == k)] = Q(1, m)
    cost=Q(0)
    for i,(aut,symmetric) in types.items():
        degree=len(i[0])
        c=len(cycles(compose(inverse(i[0]),i[1])))
        diag=Q((1+int(symmetric))*aut, (4*q)**c*q**(degree+1-c))
        vals={f:dual_coefficient(q,i,f) for f in types}
        check(vals[i]==diag,i,vals[i],diag)
        check(all(val==0 for h,val in vals.items() if h!=i and len(h[0])<=degree))
        r=(scale[i]-goal[i])/diag
        cost+=abs(r)/2
        scale={f:scale[f]-r*vals[f] for f in types}
    check(scale == goal)
    return len(types),cost


def flat_corrections(k):
    m = 10**9 + 1
    n, cost = verify_correction(k, m, True)
    check(0 < cost < 1)
    ceiling = (Q(m+1, 2*m) + cost)/(1+cost)
    print(f"Flat helper, first signal at {k} copies. {n} coordinates, "
          f"helper seed m={m}, cost {cost}, ceiling {ceiling}.")
    # Only for displaying a rigorous upper bound with six decimal places.
    bound = -((-ceiling.numerator*10**6)//ceiling.denominator)
    print(f"Ceiling at most {bound}/1000000 before adding an optional sign-fixing block.")

def time_chain(d, num, den):
    """Integer transition weights, with each row sum 2*den.

    Each entry records its charged column. Holds at the two outside
    vertices are uncharged. Colors are determined by layer parity.
    """
    return layered_chain(d, {d//2:num}, {d//2}, den)


def layered_chain(d,straight,biased,den):
    check(d>=3 and d%2==1 and den>0 and biased <= set(straight))
    check(all(1<=i<=d-2 and 0<=num<=den for i,num in straight.items()))
    vertices=[(i,u) for i in range(d+1) for u in range(1 if i in (0,d) else 2)]
    out={}
    for x in vertices:
        i,u=x
        for sign in (-1,1):
            j=i+sign
            col=min(i,j)
            if col in straight:
                stay = den-straight[col] if (i%2 and col in biased) else straight[col]
                for v in (0,1):
                    out[x,(j,v)]=(stay if v==u else den-stay,col)
            elif (j,u) in vertices:
                out[x,(j,u)]=(den,col)
            else:
                out[x,x]=(den,col if 0<=col<d else None)
    return vertices,out


def rectangle_capacity(vertices,table,den):
    """Dual min over all overloaded rectangles, minimizing columns by sorting."""
    A=[x for x in vertices if x[0]%2==0]
    B=[x for x in vertices if x[0]%2]
    d=len(A)
    costs=[]
    for mask in range(1,1<<d):
        j=mask.bit_count()
        sums=sorted(sum(table.get((a,b),(0,None))[0] for i,a in enumerate(A)
                        if (mask>>i)&1) for b in B)
        total=sum(sums[:d-j])
        for z,add in enumerate(sums[d-j:],1):
            total+=add
            costs.append(Q(total,den*z))
    return min(costs)


def time_law(d,u,limit,n):
    """Complete anonymous law on independent short records for p=u/4."""
    vs,edges=time_chain(d,u,4)
    partial=[((x,),1) for x in vs]
    for _ in range(limit):
        partial=[(p+(y,),w*t) for p,w in partial
                 for (x,y),(t,_) in edges.items() if p[-1]==x and t]
    out=Counter()
    for trial in product(partial,repeat=n):
        paths=[row[0] for row in trial]
        colors=tuple(tuple(v[0]%2 for v in path) for path in paths)
        out[colors,pattern(paths)]+=prod(x[1] for x in trial)
    check(sum(out.values())==(2*d*8**limit)**n)
    return out


def verify_time():
    seams=potential=0
    curves=0
    for d in range(3,36,2):
        r=d//2
        for num,den in ((1,2),(4,7),(3,4),(1,1)):
            vs,k=time_chain(d,num,den)
            _,rev=time_chain(d,den-num,den)
            check(k=={(y,x): v for (x,y),v in rev.items()})
            check(all(sum(z for (x,y),(z,_) in k.items() if x==v)==2*den for v in vs))
            # Symbolic entropy: sum the coefficients of log(p/q).
            if 2*num>den and num<den:
                coeff=sum(z if z==num else -z for (x,y),(z,c) in k.items() if c==r)
                check(Q(coeff,4*d*den)==Q(2*num-den,d*den))
            if d<=11:
                for ker,expect in ((k,num),(rev,den-num)):
                    check(rectangle_capacity(vs,ker,den)==Q(expect,den))
                    curves+=1
            for cut in range(d):
                def reflect(x):
                    i,a=x
                    return i,a^int(min(r,cut)<i<=max(r,cut))
                mapped={(reflect(x),reflect(y)):(z,c) for (x,y),(z,c) in k.items() if c!=cut}
                check(mapped=={(x,y):(z,c) for (x,y),(z,c) in rev.items() if c!=cut})
                seams+=1
            def joined(kernel):
                mass={x:int(x[0]%2==0) for x in vs}
                for _ in range(d):
                    after=Counter()
                    for (x,y),(z,c) in kernel.items():
                        if x!=y:
                            after[y]+=z*mass[x]
                    mass=after
                return sum(mass.values())
            check(joined(k)-joined(rev)==(-1)**r*(2*num-den)*den**(d-1))
            for b in range(1,r):
                # 2b times the potential in the note, before dividing rows.
                def f(v):
                    x=min(b,max(r-v[0],v[0]-r-1,0))
                    return 2*b*x-x*x
                for v in vs:
                    drift=sum(w*(f(y)-f(x)) for (x,y),(w,c) in k.items() if x==v)
                    check(drift>=(b*den if v[0] in (r,r+1) else -2*den))
                    potential+=1
    laws=0
    for d,L,n in [(3,1,2),(3,1,3),(3,2,1),(3,2,2),(3,3,1),
                  (5,1,3),(5,2,2),(5,3,2),(5,4,1),(5,5,1),(7,6,1),(7,7,1)]:
        check((time_law(d,3,L,n)==time_law(d,1,L,n))==(n*L<d),d,L,n)
        laws+=1
    print(f"Arrow: {seams} weighted switches, {curves} rectangle tests,",
          f"{potential} drift tests and {laws} exact anonymous laws.")


def multi_verify():
    """Compare every claimed formula to direct matrix or matching calculations."""
    from itertools import combinations as choose
    cases=0
    switches=0

    def permanent(vertices,edges,den):
        rows=[x for x in vertices if x[0]%2==0]
        cols=[y for y in vertices if y[0]%2]
        dp={0:1}
        for v in rows:
            nxt=Counter()
            for mask,total in dp.items():
                for j,u in enumerate(cols):
                    cost=edges.get((v,u),(0,None))[0]
                    if cost and not (mask>>j)&1:
                        nxt[mask | (1<<j)]+=cost*total
            dp=nxt
        return Q(sum(dp.values()),den**len(rows))

    def power(vertices,edges,den,d):
        mass={x:int(not x[0]%2) for x in vertices}
        for _ in range(d):
            nxt=Counter()
            for (x,y),(w,c) in edges.items():
                if x!=y:
                    nxt[y]+=w*mass[x]
            mass=nxt
        return Q(sum(mass.values()),den**d)

    def verify_case(d,vals,active):
        nonlocal cases,switches
        den=8
        vs,f=layered_chain(d,dict(enumerate(vals,1)),active,den)
        rev={(y,x):v for (x,y),v in f.items()}
        for z in (f,rev):
            check(all(sum(w for (x,y),(w,c) in z.items() if x==v)==2*den for v in vs))
        u=[Q(2*x-den,den) for x in vals]
        odd=len(active)%2
        C=sum((1-t)/2 for t in u)
        T=prod(u)
        check(rectangle_capacity(vs,f,den)==min(1,C+min(u)))
        check(rectangle_capacity(vs,rev,den)==min(1,C+(0 if odd else min(u))))
        check(permanent(vs,f,den)==(1+T)/2)
        check(permanent(vs,rev,den)==(1+(-1)**odd*T)/2)
        check(abs(power(vs,f,den,d)-power(vs,rev,den,d))==odd*T)
        for omit in (range(d) if odd else [None]):
            toggle=active ^ ({omit} if odd else set())
            def reflect(v):
                layer,track=v
                return layer,track^(sum(col<layer for col in toggle)%2)
            transformed={(reflect(x),reflect(y)):(w,c) for (x,y),(w,c) in f.items() if c!=omit}
            other={e:v for e,v in rev.items() if v[1]!=omit}
            check(transformed==other,d,active,omit)
            switches+=1
        cases+=1

    for d in (3,5,7):
        family=list(product((5,7),repeat=d-2)) if d<7 else [(5,6,7,5,7),(8,)*5,(6,)*5]
        for vals in family:
            for n in range(d-1):
                for cols in choose(range(1,d-1),n):
                    verify_case(d,vals,set(cols))
        for v in (4,5,6,7,8):
            verify_case(d,(v,)*(d-2),set(range(1,d-1)))
    print("Multiple crossings:",cases,"weighted models and",switches,"parity switches.")

    # Explicit Bayesian parity posterior, evaluated by enumerating the
    # entire direction/track prior as well as by local likelihood factors.
    # A layer-known reader observes a start followed by two transitions.
    d=5
    inner=range(1,d-1)
    paths={}
    for signs in product((-1,1),repeat=d-2):
        vs,t=layered_chain(d,{j:4+2*signs[j-1] for j in inner},set(inner),8)
        for (x,y),(u,i) in t.items():
            for (z,w),(v,j) in t.items():
                if y==z:
                    paths.setdefault((x,y,w),{})[signs]=u*v
    probes=0
    for p,r in product(paths,repeat=2):
        weights=[(prod(key),val*paths[r][key]) for key,val in paths[p].items()]
        est=Q(sum(sign*val for sign,val in weights), sum(val for sign,val in weights))
        hits=Counter()
        for word in (p,r):
            for x,y in zip(word,word[1:]):
                j=min(x[0],y[0])
                if x[0]!=y[0] and j in inner:
                    hits[j]+=1 if (x[1]==y[1])==(x[0]%2==0) else -1
        separate=prod((Q(3)**hits[j]-1)/(Q(3)**hits[j]+1) for j in inner)
        check(est==separate,p,r)
        probes+=1
    print("Paired anonymous-sign posteriors:",probes)

def records(d,side,limit):
    """Vertices are (layer, track). Both outer layers use the dummy track 0."""
    edges = [((0,0),(1,0)), ((d-1,side),(d,0))]
    edges.extend(((i,a),(i+1,a)) for i in range(1,d-1) for a in range(2))
    nbr={}
    vs=set()
    for x,y in edges:
        vs.update([x,y])
        nbr[x,1]=y
        nbr[y,-1]=x
    check(len(vs)==2*d and sum(x[0]%2 for x in vs)==d)
    degree=Counter(x for edge in edges for x in edge)
    check(all(sum(1 for v in vs if degree[v]==1 and v[0]%2==i)==2 for i in range(2)))
    out=[]
    for v,z in nbr:
        path=[v]
        slots=[]
        for _ in range(limit):
            col=v[0] if z==1 else v[0]-1
            if 0<=col<d:
                slots.append(col)
            if (v,z) not in nbr:
                break
            v=nbr[v,z]
            path.append(v)
        out.append((tuple(path),tuple(slots)))
    check(len(out)==4*(d-1))
    return out


def pattern(paths):
    names={}
    return tuple((p[0][0]%2,tuple(names.setdefault(v,len(names)) for v in p)) for p in paths)


def count_histories(d,u,limit,n):
    trials=[p for p,slots in records(d,u,limit)]
    if limit==1:
        # The independent fair direction bit is restored from the starting side.
        trials=[p for p in trials if p[0][0]%2==0]
    return Counter(pattern(v) for v in product(trials,repeat=n))


def concatenate(d,u,lengths):
    count=None
    for length in lengths:
        updated=Counter()
        for p,_ in records(d,u,length):
            if len(p)==length+1:
                updated[p[-1]] += (int(p[0][0]%2==0) if count is None else count[p[0]])
        count=updated
    return sum(count.values())


def verify_paths():
    enumerated = switches = joins = 0
    for d in range(3,25):
        for limit in range(1,d+1):
            left=records(d,0,limit)
            right=records(d,1,limit)
            # Check every possible switch on every record on which it is legal.
            for col in range(d):
                def mapped(p):
                    return tuple((i,a^int(col<i<d)) for i,a in p)
                check(Counter((mapped(p),s) for p,s in left if col not in s)==
                      Counter((p,s) for p,s in right if col not in s))
                switches+=1
            n=(d+limit-1)//limit
            lengths=[limit]*(n-1)+[d-(n-1)*limit]
            for seq in set([tuple(lengths),tuple(reversed(lengths))]):
                check(concatenate(d,0,seq)-concatenate(d,1,seq)==1+int(d%2==0))
                joins+=1
            size=len(left)//(2 if limit==1 else 1)
            if d<=8 and n>=2 and size**(n-1)<=200000:
                check(count_histories(d,0,limit,n-1)==count_histories(d,1,limit,n-1))
                enumerated+=1
    print(f"Paths d=3..24, {switches} switch tests, {joins} joins, {enumerated} blind laws.")


def regular_matrix_three():
    """Trace norm of the exact relative convolution at the first difference."""
    ps=tuple(permutations(range(3)))
    group=tuple(product(ps,repeat=2))
    values=[]
    for side in (0,1):
        ed=[p for p,_ in records(3,side,1) if p[0][0]%2==0]
        def hits(s,t):
            return sum(all(row[i][0]==row[s[i]][0] and row[i][1]==row[t[i]][1]
                           for i in range(3)) for row in product(ed,repeat=3))
        values.append([hits(s,t) for s,t in group])
    a,b=count_histories(3,0,1,3),count_histories(3,1,1,3)
    tv=Q(sum(abs(a[k]-b[k]) for k in a.keys()|b.keys()),2*4**3)
    check(tv==Q(3,16))
    weights={p:r-s for p,r,s in zip(group,*values)}
    check(Counter(weights.values())=={0:30,1:6})
    mat=[[weights[compose(u,inverse(x)),compose(v,inverse(y))] for x,y in group]
         for u,v in group]
    check(mat==list(map(list,zip(*mat))))
    def mm(a,b):
        bt=list(zip(*b))
        return [[sum(x*y for x,y in zip(row,col)) for col in bt] for row in a]
    a2=mm(mat,mat)
    a3=mm(mat,a2)
    a4=mm(mat,a3)
    a5=mm(mat,a4)
    check(all(a5[i][j]-45*a3[i][j]+324*mat[i][j]==0
              for i,j in product(range(36),repeat=2)))
    # On {0,+/-3,+/-6}, |z|=(63*z^2-z^4)/162.
    absolute_trace=Q(sum(63*a2[i][i]-a4[i][i] for i in range(36)),162)
    distance=absolute_trace/(2*36*4**3)
    check(absolute_trace==48 and distance==Q(1,96))
    print("Three edges sampled: relabelled TV", tv, "and Haar trace distance", distance)


def spectral_checks():
    def rising(n,j):
        return prod(n+i for i in range(j))
    def solve_at_zero(mom,n):
        # Solve the Hankel system for the minimizing polynomial.
        mat=[[mom[i+j] for j in range(n+1)]+[Q(int(i==0))] for i in range(n+1)]
        for i in range(n+1):
            v=mat[i][i]
            check(v!=0)
            mat[i]=[x/v for x in mat[i]]
            for j in range(n+1):
                if i!=j:
                    mat[j]=[x-mat[j][i]*y for x,y in zip(mat[j],mat[i])]
        return 1/mat[0][-1]
    cases=0
    for m in (2,3,4,5,11,101,1001):
        g=[sum(Q(comb(i,j)*(m-1),m-1+j) for j in range(0,i+1,2)) for i in range(19)]
        for n in range(10):
            check(solve_at_zero(g,n)==Q(m-1,(n+1)*(n+m-1)))
            cases+=1
        z=[Q(m**j*factorial(j),rising(m,j)) for j in range(5)]
        for t in (Q(0), Q(1,1000),Q(1,3),Q(1)):
            mix=[(1-t)*x+t*y for x,y in zip(g,z)]
            a,b,c=mix[2:]
            ratio=((a-1)*c-b*b+2*a*b-a**3)/(a*c-b*b)
            check(solve_at_zero(mix,2)==ratio)
    for n in (2,4,8,16,32,64):
        # m=3, Haar direction proportional to (5,4,3).
        v=[Q(0)]*(2*n)
        v[n]=Q(1)
        for i in reversed(range(n)):
            v[i]=-v[i+1]/3
        for i in range(n,2*n-1):
            v[i+1]=-v[i]/3
        residual=[(9 if i<n else 1)*x+3*v[(i+1)%(2*n)] for i,x in enumerate(v)]
        check(all(x==0 for x in residual[:-1]))
        check(sum(x*x for x in residual) <= 50*sum(x*x for x in v)*Q(4,4**n))
    print(f"Christoffel formula: {cases} systems, 28 clock mixtures, 6 small-value witnesses.")

def capped_checks():
    """Contractions by endpoint patterns, then independently by paired occupancies."""
    @cache
    def allowed(p):
        return tuple(s for s in permutations(range(len(p)))
                     if all(p[s[i]]==p[i] for i in range(len(p))))

    @cache
    def pair_count(p,q):
        return prod(factorial(r) for r in Counter(zip(p,q)).values())

    def labels(p):
        seen={}
        return tuple(seen.setdefault(x,len(seen)) for x in p)

    @cache
    def largest(s,t):
        todo=set(range(len(s)))
        n=0
        while todo:
            c={min(todo)}
            while True:
                z=c|{s[i] for i in c}|{t[i] for i in c}
                if z==c:
                    break
                c=z
            n=max(n,len(c))
            todo-=c
        return n

    def mixture(d,nums,n,cap):
        # Weights with unit 1/8 before dividing by 2d-2.
        edges=[((0,0),(1,0),0,8),((d-1,0),(d,0),d-1,8)]
        for i,num in enumerate(nums,1):
            for a,b in product(range(2),repeat=2):
                v=num if a==b else 8-num
                if v:
                    edges.append(((i,a),(i+1,b),i,v))
        entries=[(y,x,i,v) if i%2 else (x,y,i,v) for x,y,i,v in edges]
        H=Counter()
        for row in product(entries,repeat=n):
            if max(Counter(e[2] for e in row).values())>cap:
                continue
            p,q=(labels(e[j] for e in row) for j in (0,1))
            H[p,q]+=prod(e[3] for e in row)
        F=Counter()
        for (p,q),w in H.items():
            for s,t in product(allowed(p),allowed(q)):
                F[s,t]+=w
        lhs=sum(v*v for v in F.values())
        rhs=sum(x*y*pair_count(p,q)*pair_count(r,s)
                for (p,r),x in H.items() for (q,s),y in H.items())
        check(lhs==rhs,d,nums,n,cap)
        return F

    count=matrices=0
    for d in (3,4,5):
        for n in range(2,min(4,d+1)+1):
            for cap in range(1,n):
                if n>cap*d:
                    continue
                nums=[5+i%3 for i in range(d-2)]
                a=mixture(d,nums,n,cap)
                b=mixture(d,[8-nums[0]]+nums[1:],n,cap)
                matrices+=2
                for s,t in product(permutations(range(n)),repeat=2):
                    if largest(s,t)<d:
                        check(a[s,t]==b[s,t],d,n,cap,s,t)
                        count+=1
                if n>=d:
                    check(a!=b)
        # At exactly d copies only cap-one histories can matter.
        z=[8]*(d-2)
        top=mixture(d,z,d,1)
        low=mixture(d,[0]+z[1:],d,1)
        p=[5+i%3 for i in range(d-2)]
        a=mixture(d,p,d,1)
        b=mixture(d,[8-p[0]]+p[1:],d,1)
        sgn=prod(2*x-8 for x in p)
        check(a!=b)
        for k in a.keys()|b.keys()|top.keys()|low.keys():
            check((a[k]-b[k])*8**(d-2)==sgn*(top[k]-low[k]),d,k)
        matrices+=4
    print(f"Capped contractions: {matrices} squared arrays, {count} small-block equalities.")


def bridge_chain(m,active):
    """Return exact capacities 2*K of a connected 4d-state chain."""
    d=3*m
    q=2*m-2
    eps=Q(1,2)*Q(2,3)**q
    den=12*3**q
    out={}
    vs=[]
    for side in range(2):
        u=[Q(1,2)]*m+([Q(1,3)]*q if side==0 else [Q(1,2)]*(q-1)+[eps])
        p={i:den*(1+t)/2 for i,t in enumerate(u,1)}
        check(all(x.denominator==1 for x in p.values()))
        v,t=layered_chain(d,p,set(range(1,m+1)) if side==active else set(),den)
        vs.extend((side,)+x for x in v)
        for (x,y),(a,_) in t.items():
            if a:
                out[(side,)+x,(side,)+y]=Q(a,den)
    a,b=(0,0,0),(1,d,0)
    check(out.pop((a,a))==out.pop((b,b))==1)
    out[a,b]=out[b,a]=Q(1)
    return vs,out,eps


def fractional_match(table):
    """Unit row and column demands. Direct residual network, no layered reduction."""
    source,sink='source','sink'
    r=Counter()
    left={x for x,y in table}
    right={y for x,y in table}
    for x in left:
        r[source,x]=Q(1)
    for y in right:
        r[y,sink]=Q(1)
    r.update(table)
    adj={}
    for x,y in r:
        adj.setdefault(x,set()).add(y)
        adj.setdefault(y,set()).add(x)
    f=Q(0)
    while True:
        prev={source:None}
        todo=[source]
        for x in todo:
            for y in sorted(adj.get(x,()),key=str):
                if y not in prev and r[x,y]>0:
                    prev[y]=x
                    todo.append(y)
            if sink in prev:
                break
        if sink not in prev:
            return f
        path=[]
        cur=sink
        while cur!=source:
            path.append((prev[cur],cur))
            cur=prev[cur]
        delta=min(r[x,y] for x,y in path)
        for x,y in path:
            r[x,y]-=delta
            r[y,x]+=delta
        f+=delta


def bridge_checks():
    # Retain exact binomial weights. All counts >160 are charged as failures.
    @cache
    def majority(count,a,b):
        # A favorable sign has probability a/b. Half credit on ties.
        num=sum(comb(count,t)*a**t*(b-a)**(count-t)*(1 if 2*t==count else 2)
                for t in range((count+1)//2,count+1))
        return Q(num,2*b**count)
    def error(d,a,b):
        D=2*d
        N=100*d
        good=0
        for j in range(161):
            w=majority(j,a,b)*2*b**160
            check(w.denominator==1)
            good+=comb(N,j)*(D-1)**(N-j)*w.numerator
        return 1-Q(good,D**N*2*b**160)
    def full_error(d,a,b):
        # Independent check from the exact generating function of the signed sum:
        # (A+B*z+C*z^2)^N. Differentiate and compare coefficients.
        N=100*d
        A,B,C=b-a,(2*d-1)*b,a
        prev,coef=0,A**N
        neg=0
        for k in range(N):
            neg+=coef
            nxt,rem=divmod(B*(N-k)*coef+C*(2*N-k+1)*prev,A*(k+1))
            check(rem==0)
            prev,coef=coef,nxt
        return Q(2*neg+coef,2*(2*d*b)**N)
    z0=Q(4307,10000)
    check(2*(z0-z0**3/6+z0**5/40)**2/Q(6283,2000)/(1-Q(1,250)**2)**2 < Q(1,9))
    # Machin's identity and alternating series bounds for pi.
    check(16*sum((-1)**i*Q(1,(2*i+1)*5**(2*i+1)) for i in range(6))
          -4*Q(1,239)>Q(6283,2000))
    for d,lower in zip(range(21,58,6),(524584,17287112,541506882,16401545390,
                                      485023466611,14088037084636,403538744243065),
                       strict=True):
        m=d//3
        q=2*m-2
        N=100*d
        eps=Q(1,2)*Q(2,3)**q
        bound=2*d*((z0/eps)**2-1)
        check(lower-1<bound<=lower and eps<=Q(1,250))
        miss=2*q*(1-Q(1,12*d))**N+(8*d-11)*(1-Q(1,8*d))**N+(1-Q(1,9*d))**N
        risk=miss+m*error(d,3,4)+q*error(d,2,3)
        check(0<risk<Q(329,1000),d)
        for a,b in ((3,4),(2,3)):
            check(0<=error(d,a,b)-full_error(d,a,b)<Q(1,10**28))
        if d==45:
            check(N==4500 and lower//N==107782992)
            check(Q(2*d,4*d-3)==Q(30,59))
            print("180 states, X <=",N,"Y >=",lower,"ratio >=",lower//N,
                  "X error in millionths <",1+(risk*10**6)//1)
    for a,b in ((3,4),(2,3)):
        for l in range(80):
            check(majority(2*l+1,a,b)==majority(2*l+2,a,b))
    joins=flows=switches=0
    for m in (3,5,7,9):
        d=3*m
        product0=Q(1,2)**m*Q(1,3)**(2*m-2)
        forward=[]
        spectra=[]
        for active in (0,1):
            vs,K,eps=bridge_chain(m,active)
            rev={(y,x):t for (x,y),t in K.items()}
            for M in (K,rev):
                check(all(sum(t for (v,w),t in M.items() if v==x)==2 for x in vs))
                reach={vs[0]}
                for _ in vs:
                    reach |= {y for x,y in M if x in reach}
                check(reach==set(vs) and min(M.values())>=Q(1,4))
                # Test the full discrete step log-likelihood law including null increments.
                ratios=Counter()
                for (x,y),t in M.items():
                    ratios[t/M[y,x]]+=t/(8*d)
                check(ratios=={Q(1):Q(5,6),Q(3):Q(1,8),Q(1,3):Q(1,24)})
                p={(x,y):t for (x,y),t in M.items() if x[1]%2==0 and y[1]%2}
                check(sum(p.values())==4*d-3)
                if M is K:
                    forward.append(p)
                spectra.append((sorted(p.values()),
                      sorted(sum(t for (x,y),t in p.items() if x==v) for v in vs if not v[1]%2),
                      sorted(sum(t for (x,y),t in p.items() if y==v) for v in vs if v[1]%2)))
                check(fractional_match(p)==2*d)
                hot={(x,y):Q(1) for (x,y),t in p.items()
                     if x[0]==y[0]==active and t>Q(1,2)}
                check((fractional_match(hot)==d)==(M is K))
                flows+=2
            # Verify the exact switch at each missed active column including holds and bridge.
            for miss in range(d):
                ch=set(range(1,m+1))^{miss}
                def flip(x):
                    j,i,u=x
                    return (j,i,u^sum(v<i for v in ch)%2) if j==active and i not in (0,d) else x
                def col(x,y):
                    if x[0]!=active or y[0]!=active:
                        return None
                    if x!=y:
                        return min(x[1],y[1])
                    if x[1]==1:
                        return 0
                    if x[1]==d-1:
                        return d-1
                    return None
                mapped={(flip(x),flip(y)):t for (x,y),t in K.items() if col(x,y)!=miss}
                check(mapped=={(x,y):t for (x,y),t in rev.items() if col(x,y)!=miss})
                switches+=1
            for conditional in (True,False):
                def join(M):
                    t={(x,y):z for (x,y),z in M.items() if x!=y}
                    if conditional:
                        t={(x,y):z if x[1]%2==0 else M[y,x] for (x,y),z in t.items()}
                    a={v:int(v[1]%2==0) for v in vs}
                    for _ in range(d):
                        f=Counter()
                        for (x,y),z in t.items():
                            f[y]+=z*a.get(x,0)
                        a=f
                        yield sum(f.values())
                diff=[x-y for x,y in zip(join(K),join(rev))]
                check(diff[:-1]==[0]*(d-1))
                check(diff[-1]==product0*(1 if conditional else (-1)**((m+1)//2)),m,diff[-1])
                joins+=d
        check(forward[0]==forward[1] and spectra.count(spectra[0])==4)
    print(f"Connected examples: {flows} flow tests, {switches} switches, {joins} joined orders.")

def fixed_alphabet(lengths, m, active):
    """Integer stationary kernel (units of 1/8), with a common marked end."""
    ops = [(3, (1,))]
    variables = set()
    check(set(active) <= set(lengths) and len(lengths) == len(set(lengths)))
    for b in lengths:
        slots = range(1, b-1, 2)
        h = len(slots)
        check(b >= 5 and b % 2 == 1 and m % (2**(h-1)) == 0)
        choices = [c for i in range(h+1) if i % 2 == (b in active)
                   for c in combinations(slots, i)]
        check(len(choices) * 2 == 2**h)
        ops.append((b, ()))
        for j in range(m):
            variables.add(len(ops))
            ops.extend(((b, choices[j % len(choices)]), (b, ())))
        s = (b-5)*(2*m+1)//2
        q = s+2*m+1-m*h//2
        check(q >= 0)
        ops.extend([(3, ())]*s + [(5, (1, 3))]*q)
    ops.extend([(5, (1, 3))]*4 + [(1, ())]*18)
    k = {}
    def both(x, y, w):
        check((x,y) not in k and (y,x) not in k)
        k[x,y] = k[y,x] = w
    for j, (d, marks) in enumerate(ops):
        if d == 1:
            both((j,0,0), (j,1,0), 4)
            for x in ((j,0,0), (j,1,0)):
                both(x, x, 4)
        elif d == 3 and not marks:
            left = [(j,0,0), (j,2,0), (j,2,1)]
            right = [(j,3,0), (j,1,0), (j,1,1)]
            for x,row in zip(left, ((0,1,3), (4,3,1), (0,4,0))):
                for y,w in zip(right,row):
                    if w:
                        both(x,y,w)
            for x in (left[0],right[0],left[2],right[2]):
                both(x,x,4)
        else:
            _, tbl = layered_chain(d, {i:3 for i in range(1,d-1)}, set(marks), 4)
            k.update({((j,)+x, (j,)+y): w for (x,y),(w,_) in tbl.items()})
        if j:
            x, y = (j-1,ops[j-1][0],0), (j,0,0)
            check(k.pop((x,x)) == k.pop((y,y)) == 4)
            both(x, y, 4)
    root = (0,0,0)
    check(k.pop((root,root)) == 4)
    for i in range(-4, 0):
        x, y = (i,0,0), (i,1,0)
        both(root,y,1)
        both(x,y,4)
        both(x,x,4)
        both(y,y,3)
    return k, ops, variables


def aligned_exterior(k, ops, variables):
    """Keep the initial piece forward. Apply one fixed relabeling before disclosure."""
    def fixed_coordinate(x):
        j,i,t = x
        if j <= 0 or j in variables:
            return x
        length, marks = ops[j]
        check(len(marks) % 2 == 0)
        flip = sum(v < i for v in marks) % 2
        check(not flip or i not in (0,length))
        return (j,i,t ^ flip)
    def exterior(edge):
        x,y = edge
        return x[0] != y[0] or x[0] not in variables
    physical = {(x,y): w if x[0] == y[0] == 0 else k[y,x]
                for (x,y),w in k.items()}
    # Negative control. Forgetting the alignment must change the disclosed law.
    changed = sum(1 for e in k if exterior(e) and physical[e] != k[e])
    check(changed > 0)
    mapping = {x:fixed_coordinate(x) for x,y in k}
    check(all(mapping[mapping[x]] == x for x in mapping))
    aligned = {(mapping[x],mapping[y]):w for (x,y),w in physical.items()}
    check(set(aligned) == set(k))
    check(all(aligned[e] == (k[e] if exterior(e) else physical[e]) for e in k))
    return changed, sum(exterior(e) for e in k)


def simple_weight(k, n, conditional):
    """Weighted simple paths beginning at A. All vertex labels are summed."""
    adj = {}
    for (x,y), w in k.items():
        if x != y:
            adj.setdefault(x, []).append((y, k[y,x] if conditional and x[1]%2 else w))
    def follow(x, rest, seen):
        if not rest:
            return 1
        return sum(w*follow(y,rest-1,seen | {y}) for y,w in adj[x] if y not in seen)
    return sum(follow(x,n,{x}) for x in adj if x[1]%2 == 0)


def connected_patterns(k, n):
    """Exact colored equality patterns, with connected prefixes in occurrence order.

    Every connected pattern has such an edge ordering. Disconnected
    homomorphism sums factor. Keep loops, repeated edges and both directions.
    """
    adj = {}
    for x,y in k:
        for v in {x,y}:
            adj.setdefault(v, set()).add((x,y))
    hist = Counter()
    def visit(positions, key, w, border):
        hist[key] += w
        if len(key) == n:
            return
        for x,y in border:
            labels = positions
            more = border
            for z in (x,y):
                if z not in labels:
                    labels = labels | {z:len(labels)}
                    more = more | adj[z]
            visit(labels, key+((x[1]%2,labels[x],y[1]%2,labels[y]),), w*k[x,y], more)
    for (x,y), w in k.items():
        labels = {x:0}
        labels.setdefault(y,1)
        visit(labels, ((x[1]%2,0,y[1]%2,labels[y]),), w, adj[x] | adj[y])
    return hist


def overlap_shapes(b, length):
    """Enumerate layer walks, ignoring track names. Clamp exterior trips to an end."""
    def walk(w, visited):
        if len(w) == length+1:
            if visited & 1:
                yield visited, tuple(w.count(j) for j in range(b+1))
            return
        i = w[-1]
        for j in range(max(0,i-1),min(b,i+1)+1):
            if i == j and i not in (0,1,b-1,b):
                continue
            if i == j:
                add = 1 if i == 1 else 1 << (b-1) if i == b-1 else 0
            else:
                add = 1 << min(i,j)
            yield from walk(w+(j,),visited | add)
    left = {v for i in range(b+1) for v in walk((i,),0)}
    right = [(int(format(cols, '0'+str(b)+'b')[::-1],2), a[::-1]) for cols,a in left]
    for c,a in left:
        for d,e in right:
            if (c | d) == (1 << b)-1:
                yield tuple(sorted((u,v) for u,v in zip(a,e) if u*v))


def overlap_checks():
    count = tests = 0
    for b in (5,7,9):
        for length in range((b+1)//2,b):
            g = 2*length-b+1
            cases = list(overlap_shapes(b,length))
            count += len(cases)
            for r in (1,2,3,7,16,50):
                B,T = comb(2*r,r), comb(3*r,r)
                R = B**g if length < b-1 else B**(g-2)*T*T
                best = max(prod(comb(r*(u+v), r*u) for u,v in pairs) for pairs in set(cases))
                check(best == R, b,length,r,best,R)
                tests += 1
    return count, tests


def gated_mass(t, b, length):
    """Sum over two overlapping words directly. Do not prescribe any physical diagram."""
    end = length == b-1
    powers = ([2]*(b-2) if end else
              [1]*(b-length)+[2]*(2*length-b)+[1]*(b-length))
    h = lambda x: t.get((x,x),0) if end else 1
    a = {x:h(x) for x,y in t if x[1]%2 == int(end)}
    for power in powers:
        z = Counter()
        for (x,y),w in t.items():
            if x != y and x in a:
                z[y] += a[x]*(w**power)
        a = z
    return sum(h(x)*w for x,w in a.items())


def several_covers(b, length):
    """Layer profiles of all minimal covers. Exterior visits are clamped to the ends."""
    q = (b+length-1)//length
    check(q >= 3)
    profiles = set()
    def step(w, charged):
        if len(w) == length+1:
            if charged:
                x,y = min(charged), max(charged)+1
                check(set(range(x,y)) == charged)
                profiles.add((x,y,tuple(w.count(i) for i in range(b+1))))
            return
        i = w[-1]
        for j in range(max(0,i-1), min(b,i+1)+1):
            if i != j:
                step(w+(j,), charged | {min(i,j)})
            elif i in (0,b):
                step(w+(j,), charged)
            elif i in (1,b-1):
                step(w+(j,), charged | {0 if i == 1 else b-1})
    for i in range(b+1):
        step((i,), set())
    def search(parts):
        if len(parts) == q:
            check(parts[-1][1] == b)
            sums = tuple(sum(w[j] for _,_,w in parts) for j in range(b+1))
            interfaces = []
            for split in range(1,q):
                shared = []
                for j,total in enumerate(sums):
                    count = sum(w[j] for _,_,w in parts[:split])
                    if 0 < count < total:
                        check(parts[split-1][2][j] == count and parts[split][2][j] == total-count)
                        shared.append((count,total-count))
                interfaces.append(tuple(sorted(shared)))
            yield tuple(interfaces)
            return
        start,stop = (parts[-1][0]+1,parts[-1][1]) if parts else (0,0)
        for x,y,w in profiles:
            if start <= x <= stop < y and b-y <= (q-1-len(parts))*length:
                yield from search(parts+[(x,y,w)])
    yield from search([])


def several_checks():
    covers = levels = matches = 0
    for b in range(5,16,2):
        for length in range(1,b//2+1):
            q = (b+length-1)//length
            a = 1+(q*length-b)//(q-1)
            hist = Counter(several_covers(b,length))
            covers += sum(hist.values())
            for r in (1,2,4,11):
                best = max(min(prod(comb((x+y)*r, x*r) for x,y in cut)
                               for cut in shape) for shape in hist)
                check(best == comb(2*r,r)**a,b,length,r,best)
                levels += 1
    # Compare an actual uniform hidden matching to the probability and
    # second-moment formulas for every specified set of its links.
    for l,h in product(range(1,6),repeat=2):
        for m in range(1,min(l,h)+1):
            counts = Counter()
            for left in combinations(range(l),m):
                for right in permutations(range(h),m):
                    links = tuple(zip(left,right))
                    for s in range(m+1):
                        counts.update(combinations(links,s))
            total = counts[()]
            for sub,n in counts.items():
                s = len(sub)
                check(n*falling(l,s)*falling(h,s) == total*falling(m,s))
            for R in (2,6,36):
                sq = sum(R**len(sub)*n**2 for sub,n in counts.items())
                calc = sum(Q(R**s*falling(m,s)**2,factorial(s)*falling(l,s)*falling(h,s))
                           for s in range(m+1))
                check(sq == calc*total**2)
            matches += len(counts)
    return covers,levels,matches


def multi_word(t, b, length):
    q = (b+length-1)//length
    lo,extra = divmod(q*length-b,q-1)
    start = 0
    powers = [0]*b
    for i in range(q):
        for j in range(start,start+length):
            powers[j] += 1
        start += length-lo-int(i < extra)
    check(min(powers) == 1 and max(powers) <= 2 and sum(powers) == q*length)
    a = {x:1 for x,y in t if x[1]%2 == 0}
    for power in powers:
        z = Counter()
        for (x,y),w in t.items():
            if x != y and x in a:
                z[y] += a[x]*w**power
        a = z
    return sum(a.values())


def rotated_inputs():
    """Evaluate the example by projection on actual rotated qubit amplitudes."""
    from collections import defaultdict
    from math import lcm
    # Physical two-dimensional real inputs. No orbit probability formula is used
    # in the averaging or in contractions of products of two projections.
    def tensor(inp):
        out=[1]
        for v in inp:
            out=[x*y for y in v for x in out]
        return out

    def apply(v, mask):
        sums=defaultdict(int)
        counts=defaultdict(int)
        ids=[(u&~mask,(u&mask).bit_count()) for u in range(len(v))]
        for key,value in zip(ids,v):
            sums[key]+=value
            counts[key]+=1
        common=1
        for n in set(counts.values()):
            common=lcm(common,n)
        scale={key:value*(common//counts[key]) for key,value in sums.items()}
        return [scale[key] for key in ids],common

    def dot(a,b):
        return sum(x*y for x,y in zip(a,b))

    probes=pair_count=0
    raw={}
    for A,B in [((3,4),(-4,3)),((5,-12),(12,5)),((8,15),(15,-8))]:
        check(dot(A,B)==0 and dot(A,A)==dot(B,B))
        for x,y in [(2,2),(5,5),(2,4),(1,1),(3,3),(4,4),(4,8),(2,1)]:
            for i,j in product((0,1),repeat=2):
                z=tensor([(A,B)[i]]*x+[(A,B)[j]]*y)
                n=dot(z,z)
                h,scale=apply(z,(1<<(x+y))-1)
                check(dot(z,h)*scale==dot(h,h))
                mass=Q(dot(h,h),n*scale**2)
                check(mass==(Q(1) if i==j else Q(1,comb(x+y,x))))
                if i!=j:
                    raw[x,y]=mass
                probes+=1
        for x,y,z in [(1,1,1),(2,1,3),(2,2,2),(2,4,3),(3,1,4),(5,5,5)]:
            for i,j,k in product((0,1),repeat=3):
                word=tensor([(A,B)[i]]*x+[(A,B)[j]]*y+[(A,B)[k]]*z)
                n=dot(word,word)
                mask1=(1<<(x+y))-1
                mask2=(1<<x)-1|(((1<<z)-1)<<(x+y))
                proj1,d1=apply(word,mask1)
                proj2,d2=apply(word,mask2)
                # Directly apply the noncommuting projectors to the same register.
                both,ds=apply(proj1,mask2)
                check(dot(proj1,proj2)*ds==dot(word,both)*d2)
                check(dot(word,both)*n*d2==dot(word,proj1)*dot(word,proj2)*ds)
                pair_count+=1
    check(raw[2,2]**2==Q(1,36) and raw[5,5]==Q(1,252))
    print(f"Rotated copies: {probes} projections, {pair_count} shared-register products, 1/36 and 1/252.")


def column_partitions(n, at_most=None):
    if n == 0:
        yield ()
        return
    for j in range(min(n,at_most or n),0,-1):
        for rest in column_partitions(n-j,j):
            yield (j,)+rest


@cache
def strips(shape, m):
    """Add m boxes with at most one addition per column."""
    out = []
    def place(i,left,new):
        if i > len(shape):
            if not left:
                out.append(new)
            return
        old = shape[i] if i < len(shape) else 0
        ceiling = shape[i-1]-old if i else left
        for a in range(min(left,ceiling)+1):
            place(i+1,left-a,new+((old+a,) if old+a else ()))
    place(0,m,())
    return tuple(out)


@cache
def shapes_for_columns(sizes):
    if not sizes:
        return {():1}
    out = Counter()
    for shape,mult in shapes_for_columns(sizes[:-1]).items():
        for target in strips(shape,sizes[-1]):
            out[target] += mult
    return out


@cache
def contents_and_hooks(shape):
    hooks,contents = [],[]
    for i,w in enumerate(shape):
        for j in range(w):
            contents.append(j-i)
            hooks.append(w-j+sum(v > j for v in shape[i+1:]))
    f,rem = divmod(factorial(sum(shape)),prod(hooks))
    check(not rem)
    return contents, f


def spectrum_columns(sizes,d):
    """Compute the spectral law via horizontal strips and hook lengths."""
    n = sum(sizes)
    den = prod(d+j for m in sizes for j in range(m))
    base = sum(m*(m-1)//2 for m in sizes)
    base2 = sum(j*j for m in sizes for j in range(m))
    cross = n*(n-1)//2-base
    normal = factorial(n)//prod(map(factorial,sizes))
    mass = mean = quad = dist = ev = sq = second = 0
    for shape,mult in shapes_for_columns(tuple(sizes)).items():
        vals,f = contents_and_hooks(shape)
        check(len(vals)==n and len(shape) <= d)
        mass += mult*f
        likelihood = prod(d+j for j in vals)
        mean += mult*f*likelihood
        dist += mult*f*max(0,den-likelihood)
        quad += mult*f*(den-likelihood)**2
        ev += mult*f*(sum(vals)-base)
        sq += mult*f*(sum(vals)-base)**2
        second += mult*f*(sum(v*v for v in vals)-base2)
    check(mass == normal and mean == mass*den)
    check(ev == 0 and sq == second == mass*cross)
    return Q(dist,mass*den), Q(quad,mass*den**2)


def column_cosets(sizes,d):
    """Independent enumeration by permutation, without a shape calculation."""
    n = sum(sizes)
    groups = tuple(g for g,m in enumerate(sizes) for _ in range(m))
    sums = Counter()
    for perm in permutations(range(n)):
        assignment = tuple(groups[i] for i in perm)
        sums[assignment] += d**len(cycles(perm))
    z = sums.pop(groups)
    check(z == prod(d+j for m in sizes for j in range(m)))
    total = 0
    for a,v in sums.items():
        movers = Counter(x for x,y in zip(groups,a) if x != y)
        k = sum(movers.values())
        check(k >= 2 and (k != 2 or v*d == z))
        check(v*v*d**k <= z*z*2**k*prod(map(factorial,movers.values())))
        total += v*v
    return Q(total,z*z),len(sums)


def two_column_law(u,v,d):
    """Two rows by a telescoping tail and successive likelihood ratios."""
    check(u >= v >= 1 and d >= 2)
    tail = Q(1)
    likelihood = Q(d-1,d+v-1)
    normalization = comb(u+v,v)
    den = prod(d+j for m in (u,v) for j in range(m))
    mean = overlap = 0
    for j in range(v+1):
        next_tail = tail*Q(v-j,u+j+1)
        w = tail-next_tail
        shape = (u+j,v-j) if j<v else (u+j,)
        contents,f = contents_and_hooks(shape)
        check(w == Q(f,normalization))
        check(likelihood == Q(prod(d+x for x in contents),den))
        mean += w*likelihood
        overlap += w*min(1,likelihood)
        tail = next_tail
        if j<v:
            likelihood *= Q(d+u+j,d+v-j-2)
    check(not tail and mean==1)
    return overlap


def content_cumulants(sizes,power,r):
    """Cumulants of the unscaled content power, centered at the row baselines."""
    norm = factorial(sum(sizes))//prod(map(factorial,sizes))
    shift = sum(j**power for s in sizes for j in range(s))
    sums = [0]*(r+1)
    for shape,mult in shapes_for_columns(tuple(sizes)).items():
        contents,f = contents_and_hooks(shape)
        s = sum(x**power for x in contents)-shift
        for k in range(r+1):
            sums[k] += f*mult*s**k
    check(sums[0]==norm)
    moments = [Q(t,norm) for t in sums]
    cumulants = [Q(0)]
    for k in range(1,r+1):
        cumulants.append(moments[k]-sum(comb(k-1,j-1)*cumulants[j]*moments[k-j]
                                        for j in range(1,k)))
    return cumulants


def leading_pair(u,v,p,r):
    """Cumulants predicted by the geometric and exponential laws, r <= 4."""
    check(u >= v > 0 and 1 <= r <= 4)
    if u==v:
        k = factorial(r-1)*(p*v**p)**r
    else:
        z = Q(v,u)
        geom = (z/(1-z),z/(1-z)**2,z*(1+z)/(1-z)**3,z*(1+4*z+z*z)/(1-z)**4)
        k = (u**p-v**p)**r*geom[r-1]
    return k-(v**p if r==1 else 0)


def anchor_displacements(tail,M,d):
    """Split all first-row displacements by the extra letters sent upstairs."""
    total = sum(tail)
    check(M>=total and d>len(tail))
    den = prod(d+j for m in (M,)+tail for j in range(m))
    base = prod(Q(d-1,d-1+x) for x in tail)
    recovered = Counter()
    checks = jumped = 0
    for extra in product(*(range(v+1) for v in tail)):
        h = sum(extra)
        sizes = tuple(v-t for v,t in zip(tail,extra))
        den0 = prod(d-1+j for m in sizes for j in range(m))
        mult = prod(Q(d-1,d-1+x) for x in sizes)
        mult *= Q(prod(d+M+j for j in range(h)),
                  prod(d+x+j for x,t in zip(sizes,extra) for j in range(t)))
        if h:
            check(mult>=base*Q(d+M,d+total))
        for mu,v in shapes_for_columns(tuple(x for x in sizes if x)).items():
            shape = (M+h,)+mu
            recovered[shape] += v
            vals,f = contents_and_hooks(shape)
            vals0,f0 = contents_and_hooks(mu)
            ratio = prod(Q(M+h-j,M+h-j+sum(x>j for x in mu))
                         for j in range(mu[0] if mu else 0))
            check(f == ratio*comb(M+total,M+h)*f0)
            check(Q(prod(d+x for x in vals),den) == mult*Q(prod(d-1+x for x in vals0),den0))
            checks += 1
            jumped += h>0
    check(recovered==shapes_for_columns((M,)+tail))
    return checks,jumped


def column_limit_checks():
    laws = positions = 0
    for d in (2,3,7,31):
        for v in range(1,41):
            for u in (v,v+1,2*v+3):
                overlap = two_column_law(u,v,d)
                dist,_ = spectrum_columns((u,v),d)
                check(overlap == 1-dist)
                laws += 1
                positions += v+1
    print(f"Two columns: {laws} exact laws and {positions} individual shape weights and likelihoods.")
    leads = residuals = 0
    for sizes in ((1,1,1),(2,1,1),(3,2,1),(1,1,1,1),(2,1,1,1)):
        for p in (1,2,3,4):
            high = min(4,9//p)
            rows = [[0]*(high+1)]
            for t in range(1,p*high+2):
                rows.append(content_cumulants(tuple(t*x for x in sizes),p,high))
            for r in range(1,high+1):
                order = p*r
                lead = sum(leading_pair(u,v,p,r) for u,v in combinations(sizes,2))
                diffs = [row[r] for row in rows]
                if diffs[1] != lead:
                    residuals += 1
                for _ in range(order):
                    diffs = [b-a for a,b in zip(diffs,diffs[1:])]
                check(len(diffs)>=2 and all(x==factorial(order)*lead for x in diffs),
                      sizes,p,r,diffs,lead)
                leads += 1
    check(residuals>0)
    print(f"Content powers: {leads} leading cumulants by finite differences, {residuals} finite values unequal to the leading term.")
    anchors = displacements = jumps = 0
    for tail in ((1,1),(3,2),(4,2,1),(3,3,2,1),(1,)*7):
        total = sum(tail)
        for M in (total,total+1,3*total+2):
            for d in (len(tail)+1,17):
                entries = shapes_for_columns((M,)+tail)
                block = {a[1:]:v for a,v in entries.items() if a[0]==M}
                check(block == shapes_for_columns(tail))
                norm = factorial(total)//prod(map(factorial,tail))
                p0 = prod(Q(d-1,d-1+x) for x in tail)
                den = prod(d+j for m in (M,)+tail for j in range(m))
                den_rest = prod(d-1+j for m in tail for j in range(m))
                known = 0
                for mu,v in block.items():
                    vals,f = contents_and_hooks((M,)+mu)
                    vals0,f0 = contents_and_hooks(mu)
                    ratio = prod(Q(M-j,M-j+sum(x>j for x in mu)) for j in range(mu[0]))
                    check(f == ratio*comb(M+total,M)*f0)
                    t = Q(prod(d+x for x in vals),den)
                    check(t == p0*Q(prod(d-1+x for x in vals0),den_rest))
                    known += Q(v*f0,norm)*min(1,t)
                actual = 1-spectrum_columns((M,)+tail,d)[0]
                check(known <= actual <= known+Q(total,M+1-total))
                anchors += 1
                count,positive = anchor_displacements(tail,M,d)
                displacements += count
                jumps += positive
    print(f"Dominant group: {anchors} exact comparisons with revealing its vector.")
    print(f"First row: {displacements} tilted shape terms, {jumps} with positive displacement.")


def experiment_law(sizes,d):
    """Likelihood weights under the orthogonal hypothesis."""
    weights = Counter()
    norm = factorial(sum(sizes))//prod(map(factorial,sizes))
    den = prod(d+j for m in sizes for j in range(m))
    for shape,mult in shapes_for_columns(tuple(sizes)).items():
        contents,f = contents_and_hooks(shape)
        weights[Q(prod(d+c for c in contents),den)] += Q(mult*f,norm)
    check(sum(weights.values())==sum(t*p for t,p in weights.items())==1)
    return weights


def fresh_law(sizes,d):
    weights = Counter({Q(1):Q(1)})
    for pair in combinations(sizes,2):
        law = experiment_law(pair,d)
        updated = Counter()
        for x,w in weights.items():
            for y,v in law.items():
                updated[x*y] += w*v
        weights = updated
    return weights


def posterior_coupling(joint,fresh):
    """Both stochastic maps, including stochastic splitting of posterior atoms."""
    def posterior(law):
        return {1/(1+x):w*(1+x)/2 for x,w in law.items()}
    a,b = posterior(joint),posterior(fresh)
    check(sum(a.values())==sum(b.values())==1)
    edges = Counter()
    l,r = dict(a),dict(b)
    while l and r:
        u,v = min(l),min(r)
        weight = min(l[u],r[v])
        edges[u,v] += weight
        l[u] -= weight
        r[v] -= weight
        if not l[u]:
            del l[u]
        if not r[v]:
            del r[v]
    check(not l and not r)
    cost = sum(w*abs(u-v) for (u,v),w in edges.items())
    endpoints = sorted(a.keys() | b.keys())
    gap = area = 0
    for i,x in enumerate(endpoints[:-1]):
        gap += a.get(x,0)-b.get(x,0)
        area += abs(gap)*(endpoints[i+1]-x)
    check(cost==area)
    # The absolute risk gaps at the complementary posterior grid points
    # bound the square of this coupling cost, including support mismatches.
    gapmax = max(abs(sum(w*abs(t-u) for u,w in a.items())-
                     sum(w*abs(t-v) for v,w in b.items())) for t in endpoints)
    check(cost*cost<=gapmax<=cost)
    for reflected,source,target in ((False,a,b),(True,b,a)):
        for f in (lambda u:2*u,lambda u:2*(1-u)):
            out = Counter()
            marginal = Counter()
            for (u,v),w in edges.items():
                if reflected:
                    u,v = v,u
                marginal[u] += w
                channel = w/source[u]
                out[v] += source[u]*f(u)*channel
            check(marginal==source and sum(out.values())==1)
            check(sum(abs(out[v]-f(v)*w) for v,w in target.items())/2<=cost)
    return cost


def fresh_pair_checks():
    def risk(law,p):
        return sum(w*min(p,(1-p)*t) for t,w in law.items())
    m = (1,1,1)
    joint,fresh = experiment_law(m,3),fresh_law(m,3)
    check(joint=={Q(2,9):Q(1,6),Q(8,9):Q(2,3),Q(20,9):Q(1,6)})
    check(fresh=={Q(8*2**j,27):Q(comb(3,j),8) for j in range(4)})
    check([1-2*risk(w,Q(1,2)) for w in (joint,fresh)]==[Q(11,54),Q(13,54)])
    check([risk(w,Q(1,5)) for w in (joint,fresh)]==[Q(53,270),Q(1,5)])
    total = priors = 0
    for n in range(2,11):
        for sizes in column_partitions(n):
            if not 2<=len(sizes)<=5:
                continue
            for d in (len(sizes),n+3,4*n):
                a,b = experiment_law(sizes,d),fresh_law(sizes,d)
                cost = posterior_coupling(a,b)
                if len(sizes)==2:
                    check(a==b and cost==0)
                for j in (1,2,4,5,8,9):
                    p = Q(j,10)
                    check(abs(risk(a,p)-risk(b,p))<=cost)
                    priors += 1
                total += 1
    print(f"Fresh pairs: {total} posterior couplings in both directions, {priors} prior comparisons and the decision reversal at D=3.")


def column_checks():
    spectra = comparisons = cosets = 0
    for n in range(1,15):
        for m in column_partitions(n):
            for d in (max(2,len(m)), n+2, 5*n):
                dist,chi = spectrum_columns(m,d)
                check((dist == 0) == (len(m)==1) and 4*dist**2 <= chi)
                if len(m)==2 and m[1]==1:
                    check(dist == Q(m[0],(m[0]+1)*d))
                if n<=7:
                    moment,count = column_cosets(m,d)
                    check(moment == chi, n,d,m,moment,chi)
                    comparisons += 1
                    cosets += count
                spectra += 1
    print(f"Distinct columns: {spectra} shape laws, {comparisons} permutation comparisons, {cosets} nonidentity cosets.")
    for m in ((2,)*8,(2,)*12,(2,)*16,(4,)*8,(31,1)):
        d = sum(m)
        delta,_ = spectrum_columns(m,d)
        print(f"Orthogonal test: D={d}, groups={len(m)}, largest={max(m)}, floor of distance times a million = {delta*10**6//1}.")
    column_limit_checks()
    fresh_pair_checks()
    strips.cache_clear()
    shapes_for_columns.cache_clear()
    contents_and_hooks.cache_clear()


def loop_edges(n, mask, phases):
    """Integer phases in quarter turns. Missing edges have entry None."""
    z = [[None]*n for _ in range(n)]
    for i in range(n):
        z[i][i] = 0
    for bit,(i,j) in enumerate(combinations(range(n),2)):
        if mask>>bit&1:
            z[i][j] = phases[bit]%4
            z[j][i] = -phases[bit]%4
    return z


def cycle_terms(z,sizes):
    """Coefficients of I by length, ignoring all words and permutations of copies."""
    terms = Counter()
    for length in range(3,len(z)+1):
        for c in permutations(range(len(z)),length):
            if c[0]!=min(c) or c[1]>c[-1]:
                continue
            entries = [z[i][j] for i,j in zip(c,c[1:]+c[:1])]
            if None not in entries and sum(entries)%2:
                terms[length] += 2*prod(sizes[i] for i in c)
    return terms


def word_entry(z,x,y):
    degree = phase = 0
    for i,j in zip(x,y):
        if i!=j:
            if z[i][j] is None:
                return None,0
            degree += 1
            phase -= z[i][j]  # conjugate Gram matrix
    return degree,phase%4


def simple_move(x,y):
    changed = [(a,b) for a,b in zip(x,y) if a!=b]
    successor = dict(changed)
    if not changed or len(successor)!=len(changed):
        return False
    start = v = changed[0][0]
    k = 0
    while k<len(changed):
        k += 1
        v = successor[v]
        if v==start:
            return k==len(changed)
    return False


def rational_inverse(a):
    n = len(a)
    out = [list(row)+[Q(i==j) for j in range(n)] for i,row in enumerate(a)]
    for j in range(n):
        den = out[j][j]
        check(den>0)
        out[j] = [x/den for x in out[j]]
        for k,r in enumerate(out):
            if k!=j and r[j]:
                c = r[j]
                out[k] = [x-c*y for x,y in zip(r,out[j])]
    check(all(out[i][j]==(i==j) for i in range(n) for j in range(n)))
    return [r[n:] for r in out]


def cycle_moments(z,words,q,terms):
    """A is real symmetric and E is i times a real skew matrix."""
    n = len(words)
    vals = [[word_entry(z,x,y) for y in words] for x in words]
    a = [[Q((1,0,-1,0)[p],q**k) if k is not None else Q(0)
          for k,p in row] for row in vals]
    b = [[Q((0,1,0,-1)[p],q**k) if k is not None else Q(0)
          for k,p in row] for row in vals]
    check(all(a[i][j]==a[j][i] and b[i][j]==-b[j][i] for i in range(n) for j in range(n)))
    def mm(x,y):
        cols = list(zip(*y))
        return [[sum(u*v for u,v in zip(row,col) if u and v) for col in cols] for row in x]
    def trace(x):
        return sum(row[i] for i,row in enumerate(x))/n
    def inner(x,y):
        return sum(u*v for r,s in zip(x,y) for u,v in zip(r,s) if u and v)/n
    e2 = mm(b,list(zip(*b)))
    j = sum(Q(x,q**(2*k)) for k,x in terms.items())
    t = trace(e2)
    ae2 = inner(a,e2)
    ae4 = inner(a,mm(e2,e2))
    rev = inner(rational_inverse(a),e2)
    check(j>0 and t>=j and ae2>0 and rev*ae2>=t*t)
    check(rev-2*t+ae2>=0 and ae4>=ae2**2)
    check(max(abs(t-j),abs(ae2-j),abs(rev-j))<=100*j/q**2)
    return mm(a,b)!=mm(b,a),tuple(map(tuple,a+b))


def cycle_checks():
    distinct = set()
    cases = transitions = blind = higher = matrices = noncommute = 0
    for n in (3,4,5):
        edge_count = n*(n-1)//2
        for mask in range(1<<edge_count):
            for option in (0,1):
                phases = [(j*j+option*j+1+mask//(j+1))%4 for j in range(edge_count)]
                z = loop_edges(n,mask,phases)
                sizes = (1,)*n if not option else (2,)+(1,)*(n-1)
                x = tuple(i for i,t in enumerate(sizes) for _ in range(t))
                got = Counter()
                extra = Counter()
                for y in sorted_words(sizes):
                    k,p = word_entry(z,x,y)
                    if p%2:
                        (got if simple_move(x,y) else extra)[k] += 1
                    transitions += 1
                want = cycle_terms(z,sizes)
                check(got==want and (not extra or (want and min(extra)>=min(want)+2)))
                cases += 1
                blind += not want
                higher += bool(extra)
    for n in (3,4):
        k = n*(n-1)//2
        for sizes in (((1,1,1),(2,1,1),(2,2,1)) if n==3 else ((1,1,1,1),)):
            for mask,phases in [((1<<k)-1,[1]*k),((1<<k)-1,[1]+[0]*(k-1)),
                                (sum(1<<i for i,(l,r) in enumerate(combinations(range(n),2))
                                     if r==l+1 or (l,r)==(0,n-1)),[1]+[0]*(k-1))]:
                z = loop_edges(n,mask,phases)
                terms = cycle_terms(z,sizes)
                for q in (10,31):
                    different,pair = cycle_moments(z,sorted_words(sizes),q,terms)
                    distinct.add(pair)
                    noncommute += different
                    matrices += 1
    check(noncommute and blind and higher)
    print(f"Cycle weights: {cases} graphs and phases, {transitions} word transitions, {blind} blind, {higher} with higher terms.")
    print(f"Cycle matrices: {matrices} calls, {len(distinct)} distinct pairs, {noncommute} noncommuting calls.")


@cache
def sorted_words(sizes):
    counts = tuple(i for i,m in enumerate(sizes) for _ in range(m))
    return sorted(set(permutations(counts)))


def swap_graph_checks():
    tested = outcomes = 0
    for g in range(3,8):
        total = count = 0
        for xs in product((0,1),repeat=g):
            # Real Pauli matrices have entries W[a,b]=(-1)^(z*a) if b=a XOR x.
            rows = []
            for a in product((0,1),repeat=g):
                b = tuple(i^x for i,x in zip(a,xs))
                if all(b[i-1]^xs[i]==a[(i+1)%g] for i in range(g)):
                    rows.append(tuple(a[i]^b[i-1] for i in range(g)))
            for zs in product((0,1),repeat=g):
                value = sum((-1)**sum(x*z for x,z in zip(row,zs)) for row in rows)
                if g%2:
                    check(abs(value)==2)
                total += abs(value)
                count += 1
        check(Q(total,count*2**g)==Q(1,2**(g-g%2)))
        outcomes += count
        tested += 1
    subspaces = 0
    for d in range(2,12):
        for r in range(1,d+1):
            weights = Counter()
            value = 0
            for sub in combinations(range(d),r):
                weights.update(sub)
                value += len(sub)**2
                subspaces += 1
            normal = comb(d-1,r-1)
            check(all(weights[i]==normal for i in range(d)))
            check(Q(value,normal*d*d)==Q(r,d))
    print(f"Swap networks: {tested} rings, {outcomes} Pauli outcomes and {subspaces} subspace choices.")


def combined_checks():
    """AB, record holder, and two helpers. Keep both terminals as separate indices."""
    count = marginals = 0
    for r in (2,3,4):
        L = 4*r*r
        def entry(flags,a,b):
            return flags[0]*r+a,flags[1]*r+b

        def state(swapped,delta):
            z = Counter()
            for flags in product((0,1), repeat=2):
                for i,j in product(range(r),repeat=2):
                    for k,u in product((0,1),repeat=2):
                        v = (u,u,k)+entry(flags,i,j)
                        w = (1-u,1-u,k)+entry(flags,j,i) if swapped else (1-u,1-u,k)+entry(flags,i,j)
                        z[v,v] += 1
                        z[v,w] += (-1)**(sum(flags)+k)*delta
            return z

        def reduced(z,j):
            out = Counter()
            for (v,w),x in z.items():
                if v[j]==w[j]:
                    out[v[:j]+v[j+1:],w[:j]+w[j+1:]] += x
            return out

        for delta in (Q(0),Q(1,4),Q(1,2),Q(1)):
            a,b = state(False,delta),state(True,delta)
            check((a==b)==(not delta))
            for z in (a,b):
                # Before division by 4L, every active row lies in a disjoint
                # 2-by-2 block with diagonal 1 and off-diagonal +/- delta.
                check(sum(x for (v,w),x in z.items() if v==w)==4*L)
                check(len(z)==8*L)
                for (v,w),x in z.items():
                    check(z[w,v]==x and z[v,v]==1 and (v==w or abs(x)==delta))
                check(Counter(v for v,w in z)==Counter({v:2 for v,w in z if v==w}))
            for j in range(5):
                check(reduced(a,j)==reduced(b,j))
                marginals += 1
            count += 1
    print(f"Phase records: {count} matched block spectra and {marginals} exact four-laboratory reductions.")


def heap_series(vertices,edges,depth):
    """Enumerate the lexicographically least word in each commutation class."""
    count = [Counter() for _ in range(depth+1)]
    full = [0]*(depth+1)
    idx = tuple(range(vertices))
    n = len(edges)
    all_edges = (1<<n)-1
    disjoint = [sum(1<<j for j,f in enumerate(edges) if set(t).isdisjoint(f)) for t in edges]
    def visit(perm,forbidden,support,k):
        count[k][perm] += 1
        if perm==idx and support==all_edges:
            full[k] += 1
        if k==depth:
            return
        for l,(i,j) in enumerate(edges):
            if (forbidden>>l)&1:
                continue
            p = list(perm)
            p[i],p[j] = p[j],p[i]
            bad = disjoint[l] & (forbidden | ((1<<l)-1))
            visit(tuple(p),bad,support|(1<<l),k+1)
    visit(idx,0,0,0)
    return count,full


def square_readout(a,words,q):
    """Check all four shifts and all M-letter maps from the five distinct scores."""
    n = len(words)
    pos = {w:i for i,w in enumerate(words)}
    rot = [pos[tuple((x+2)%4 for x in w)] for w in words]
    h = [[a[i][j]-(i==j) for j in range(n)] for i in range(n)]
    # On c^2 = -1 the common eigenvalues of A are 1+2q,1-2q.
    # Rotation conjugation pairs each with both signs of the imaginary signal.
    check(sum(h[i][i]-h[i][rot[i]] for i in range(n))==0)
    for i,j in product(range(n),repeat=2):
        check(sum(h[i][k]*(h[k][j]-h[k][rot[j]]) for k in range(n))==
              4*q*q*((i==j)-(i==rot[j])))
    t = 2*q*q
    scores = {Q(0):Q(1,2)}
    for b in (1-2*q,1+2*q):
        for sign in (-1,1):
            scores[sign*t/b] = b/8
    simple = {Q(0):Q(1,2),t:Q(1,4),-t:Q(1,4)}
    def distance(dist,k):
        return sum(prod(dist[v] for v in obs)*
                   abs(prod(1+v for v in obs)-prod(1-v for v in obs))/2
                   for obs in product(dist,repeat=k))
    check(distance(simple,1)==distance(scores,1)==t/2)
    check(distance(simple,2)==3*t/4 and distance(scores,2)==(3+q)*t/4)
    check(distance(simple,3)<distance(scores,3))
    v = sum(p*x*x for x,p in scores.items())
    check(v==t**2/(2*(1-4*q*q)))
    observed = 0
    for m in range(2,6):
        best = Q(0)
        for mapping in product(range(m),repeat=5):
            probability,numerator = [0]*m,[0]*m
            for y,(x,p) in zip(mapping,scores.items()):
                probability[y] += p
                numerator[y] += x*p
            info = sum(b*b/a for a,b in zip(probability,numerator) if a)
            best = max(best,info)
            observed += 1
        check(best/v=={2:2*(1-4*q*q)/3,3:1-4*q*q,4:1-2*q*q,5:1}[m],q,m,best/v)
    return observed


def formal_proxy(depth=8):
    """Finite group algebra, with formal coefficients in the overlap squared."""
    rows = nonzero = 0
    for g in (3,4,5):
        e = tuple(range(g))
        def blank():
            return [Counter() for _ in range(depth+1)]
        def initial():
            a = blank()
            a[0][e] = 1
            return a
        def add(a,b,z):
            c = blank()
            for k in range(depth+1):
                c[k] = Counter(a[k])
                for i,x in b[k].items():
                    c[k][i] += z*x
                c[k] = Counter({p:v for p,v in c[k].items() if v})
            return c
        def mult(a,b):
            c = blank()
            for i,left in enumerate(a):
                for j,right in enumerate(b[:depth+1-i]):
                    for p,x in left.items():
                        for t,y in right.items():
                            c[i+j][tuple(p[l] for l in t)] += x*y
            return [Counter({p:v for p,v in terms.items() if v}) for terms in c]
        def exponential(a,t):
            z,term = initial(),initial()
            for k in range(1,depth+1):
                term = mult(term,a)
                z = add(z,term,Q(t**k,factorial(k)))
            return z
        def convolution(a,b,k):
            return sum(a[i][e]*b[k-i][e] for i in range(k+1))
        ring = [(i,(i+1)%g) for i in e]
        a = initial()
        for mask in range(1,1<<g):
            if any((mask>>i)&(mask>>j)&1 for i,j in ring):
                continue
            p = list(e)
            for i,j in ring:
                if mask>>i&1:
                    p[i],p[j] = p[j],p[i]
            a[mask.bit_count()][tuple(p)] += 1
        u = add(a,initial(),-1)
        logarithm,term,inv = blank(),initial(),initial()
        for k in range(1,depth+1):
            term = mult(term,u)
            inv = add(inv,term,(-1)**k)
            logarithm = add(logarithm,term,Q((-1)**(k+1),k))
        check(mult(a,inv)==initial())
        for h in (1,2,3):
            b = logarithm[:h+1]+blank()[h+1:]
            r = exponential(b,-1)
            t = mult(a,exponential(b,-2))
            if h>=2:
                check(r[2][e]==inv[2][e]==g)
            vals = [convolution(inv,t,j)-convolution(r,r,j) for j in range(depth+1)]
            check(not any(vals[:2*h+2]) and vals[2*h+2]>=0)
            rows += 1
            nonzero += vals[2*h+2]>0
    check(nonzero)
    print(f"Score approximation: {rows} exact determinant cancellations, {nonzero} nonzero next coefficients.")


def ring_checks():
    depth = 8
    unit = [1]+[0]*depth
    zero = [0]*(depth+1)
    b = [unit]
    for k in range(1,8):
        if 2*k>depth:
            b.append(zero)
            continue
        _,full = heap_series(k+1,[(i,i+1) for i in range(k)],depth)
        check(not any(full[:2*k]))
        b.append(full)
    check(b[1]==[0,0,1,0,1,0,1,0,1] and b[2][4]==4)
    gamma = [zero]
    for g in range(1,8):
        values = [g*t for t in b[g-1]]
        for k in range(1,g):
            for i,x in enumerate(b[k-1]):
                for j,y in enumerate(gamma[g-k][:depth+1-i]):
                    values[i+j] += x*y
        gamma.append(values)
    classes = tests = exact = encoders = 0
    for g in range(3,8):
        edges = [(i,(i+1)%g) for i in range(g)]
        count,full = heap_series(g,edges,depth)
        identity = tuple(range(g))
        shift2 = tuple((i+2)%g for i in identity)
        matchings = []
        for mask in range(1<<g):
            if any((mask>>i)&(mask>>j)&1 for i,j in edges):
                continue
            p = list(identity)
            for i,j in edges:
                if mask>>i&1:
                    p[i],p[j] = p[j],p[i]
            matchings.append((mask.bit_count(),tuple(p)))
        for k,row in enumerate(count):
            classes += sum(row.values())
            # Full group-algebra product, with the sign factored by degree.
            terms = Counter(row)
            for length,t in matchings:
                if 0<length<=k:
                    sign = (-1)**length
                    for p,v in count[k-length].items():
                        terms[tuple(p[j] for j in t)] += sign*v
            check(terms==(Counter() if k else Counter({identity:1})))
            check(row[identity]-full[k]==gamma[g][k])
            if g==3:
                check(row[identity]-row[shift2]==(k==0))
            if g>=4 and k==4:
                check(row[identity]==g*(g+7)//2)
            tests += 1
        if g in (3,4):
            words = sorted_words((1,)*g)
            pos = {w:i for i,w in enumerate(words)}
            for q in (Q(1,16),Q(1,100)):
                a = [[Q(0)]*len(words) for _ in words]
                for i,w in enumerate(words):
                    for length,t in matchings:
                        a[i][pos[tuple(t[x] for x in w)]] += q**length
                inv = rational_inverse(a)
                if g==4:
                    encoders += square_readout(a,words,q)
                gain = inv[0][0]-inv[0][pos[shift2]]
                check((gain==1 if g==3 else gain>1))
                for i,w in enumerate(words):
                    rot = pos[tuple((x+1)%g for x in w)]
                    check(all(a[i][j]==a[rot][pos[tuple((x+1)%g for x in v)]] for j,v in enumerate(words)))
                    check(inv[i][i]-inv[i][pos[tuple((x+2)%g for x in w)]]==gain)
                exact += 1
    print(f"Long circles: {classes} commutation classes, {tests} group-algebra and renewal identities, {exact} rational inversions.")
    print(f"Square readout: {encoders} deterministic maps, both priors equal, strict loss from two circles.")


def odd_cycle_adaptation():
    """Contract two steps on Weyl outcomes. Phases are integers modulo r."""
    total = entries = 0
    for r in range(2,7):
        for x,z,y,w in product(range(r),repeat=4):
            # W[a,b] has phase z*a for b=a+x, V[b,c] phase w*b for c=b+y.
            # Directly apply the two swaps to a ket and project the middle.
            f2 = {}
            for i,j,b in product(range(r),repeat=3):
                if j==(i+x)%r:
                    f2[b,(b+x)%r,i,j] = z*(b-i)%r
            check(f2=={(a,(a+x)%r,i,(i+x)%r):z*(a-i)%r
                       for a,i in product(range(r),repeat=2)})
            # Apply P_W and the last swap, then project using V.
            nxt = {}
            for (a,b,i,h),p in f2.items():
                j = (b+y)%r
                l = (h+y)%r
                nxt[a,l,i,j] = (p+w*(h-b))%r
            # The conjugated swap has entries U[a,j] conjugate(U[i,l]).
            u = {a:((a+x+y)%r,(z*a-w*((a+x)%r))%r) for a in range(r)}
            want = {(a,u[i][0],i,u[a][0]):(u[a][1]-u[i][1])%r
                    for a,i in product(range(r),repeat=2)}
            check(want==nxt)
            total += 1
            entries += len(nxt)
    print(f"Odd cycles: {total} pairs of Weyl outcomes in dimensions 2 through 6, {entries} nonzero entries.")


def mixed_moments():
    """Graph contraction with two flag qubits and one swap edge, for every slot subset."""
    lower = fourth = 0
    for k in range(1,5):
        for p,q in product(permutations(range(k)),repeat=2):
            for mask in range(1<<k):
                flags = 1
                for c in cycles(p)+cycles(q):
                    if sum((mask>>i)&1 for i in c)%2:
                        flags = 0
                    flags *= 2
                edge = list(range(2*k))
                for i in range(k):
                    if mask>>i&1:
                        edge[i],edge[k+i] = edge[k+i],edge[i]
                perm = tuple(p)+tuple(k+j for j in q)
                a = len(cycles(perm))
                b = len(cycles(compose(perm,edge)))
                if k<4 or mask!=15:
                    check(not flags or a==b)
                    lower += 1
                elif p==(1,0,3,2) and q==(3,2,1,0):
                    check((flags,a,b)==(16,4,2))
                    fourth += 1
    check(fourth==1)
    print(f"Mixed observations: {lower} lower-order slot contractions and the fourth-copy cut coefficient.")


def tag_groups(k,r):
    """Integer label multiplicities and unnormalized probabilities by type."""
    coeffs = [1]
    for j in range(2,k+1):
        coeffs = [a*r**j+b for a,b in zip(coeffs+[0],[0]+coeffs)]
    return [(i%2,c,r**i) for i,c in enumerate(coeffs)]


def tag_masses(groups,j):
    return [sum(c*x**j for t,c,x in groups if t==b) for b in (0,1)]


def check_tag_ode():
    """Exact interpolation at starting and displaced nodes, without integrating the ODE."""
    total = checks = 0
    for m in range(2,26):
        for shift in (-1,0,1):
            t = Q(1,256)
            nodes = [(Q(2*j-1,2))**2+Q(shift*(-1)**j,128) for j in range(1,m+1)]
            values = [prod((t-y)/(x-y) for y in nodes if y!=x) for x in nodes]
            check(all(abs(w)<=Q(8,j) for j,w in enumerate(values,1)))
            for degree in range(m+1):
                remainder = t**degree-sum(w*x**degree for x,w in zip(nodes,values))
                check(remainder==(prod(t-y for y in nodes) if degree==m else 0))
                checks += 1
            total += 1
    print(f"Label displacement: {total} rational node configurations and {checks} interpolation identities.")


def hadamard_word(u,columns):
    return sum(((x&u).bit_count()%2)<<j for j,x in enumerate(columns))


def edim(columns):
    pivots = {}
    for y in columns:
        while y:
            i = y.bit_length()-1
            if i not in pivots:
                pivots[i] = y
                break
            y ^= pivots[i]
    return len(pivots)


def code_test(bits,columns):
    l = len(columns)
    wt = sum(1<<(l-hadamard_word(u,columns).bit_count()) for u in range(1<<bits))
    # Independent parity recovery by enumeration of all sets of erased columns.
    ranks = sum(1<<(bits-edim(x for j,x in enumerate(columns) if mask>>j&1))
                for mask in range(1<<l))
    check(wt==ranks)
    return Q(wt,1<<(bits+l))


def greedy_phase(bits,all_ones=False,detail=False):
    # The unchosen columns have a common conditional expected factor.
    d = 1<<bits
    weights = [1]*(d-1)
    columns = []
    for _ in range(4*bits):
        c = min(range(1,d,2) if all_ones else range(d),key=lambda col:sum(w for u,w in enumerate(weights,1)
                                           if (col&u).bit_count()%2==0))
        weights = [w if (c&u).bit_count()%2 else 2*w for u,w in enumerate(weights,1)]
        columns.append(c)
    check(edim(columns)==bits)
    score = 1+Q(sum(weights),1<<len(columns))
    check(score==sum(Q(1,1<<hadamard_word(u,columns).bit_count()) for u in range(d)))
    check(score<=1+(d-1)*Q(3,4)**(4*bits))
    return (score/d,columns) if detail else score/d


def tag_graph_value(p,q,active,swapped):
    """Trace flags and the actual permutation on the two data ends."""
    k = len(p)
    flags = 1
    for c in cycles(p)+cycles(q):
        if sum((active>>i)&1 for i in c)%2:
            return 0
        flags *= 2
    exchange = list(range(2*k))
    for j in range(k):
        if (active&swapped)>>j&1:
            exchange[j],exchange[k+j] = exchange[k+j],exchange[j]
    pi = tuple(p)+tuple(k+j for j in q)
    return flags*(1<<len(cycles(compose(pi,exchange))))


def type_contraction(groups,p,q,columns):
    """Terminal permutations (12)(34). Average over the two free binary vectors."""
    bits = edim(columns)
    cs = cycles(p)
    sums = [tag_masses(groups,len(c)) for c in cs]
    totals = [0,0]
    for types in product((0,1),repeat=len(cs)):
        swap = sum(t<<j for t,c in zip(types,cs) for j in c)
        coeff = 0
        for u,v in product(range(1<<bits),repeat=2):
            a,b = hadamard_word(u,columns),hadamard_word(v,columns)
            coeff += prod(tag_graph_value(p,q,3*((a>>j)&1)+12*((b>>j)&1),swap)
                          for j in range(len(columns)))
        for reverse in range(2):
            totals[reverse] += coeff*prod(z[t^reverse] for z,t in zip(sums,types))
    return totals[0]-totals[1]


def partial_tag_contractions(k,r):
    """Leave the second helper's data operators as formal permutations."""
    rows = 0
    groups = tag_groups(k,r)
    for m in range(1,k+1):
        for p in permutations(range(m)):
            for bits in range(1<<m):
                # The two choices of tag can couple all active positions in a cycle.
                # A nonzero word must have even flag parity in each cycle at C.
                out = [Counter({tuple(range(m)):1}) for _ in range(2)]
                for c in cycles(p):
                    used = [i for i in c if bits>>i&1]
                    if len(used)%2:
                        out = [Counter(),Counter()]
                        break
                    masses = tag_masses(groups,len(c))
                    for rev in range(2):
                        tmp = Counter()
                        for perm,w in out[rev].items():
                            for t in (0,1):
                                target = list(perm)
                                if used and t:
                                    for a,b in zip(used,used[1:]+used[:1]):
                                        target[a] = b
                                # Trace flag (two), and a free data loop iff no active swap.
                                tmp[tuple(target)] += w*masses[t^rev]*(2 if used and t else 4)
                        out[rev] = tmp
                check(out[0]==out[1])
                rows += 1
    return rows


def power_checks():
    formulas = codes = witness = lower = 0
    for k in range(3,25):
        for r in (2,3,7,17,257):
            groups = tag_groups(k,r)
            first,other = tag_masses(groups,1)
            check(first+other==prod(r**j+r for j in range(2,k+1)))
            check(other*(r-1)<=first+other)
            for m in range(1,k+3):
                x,y = tag_masses(groups,m)
                check(x-y==prod(r**j-r**m for j in range(2,k+1)))
                check((x==y)==(2<=m<=k))
                formulas += 1
    for bits in (1,2,3):
        for l in range(bits,5):
            for columns in product(range(1<<bits),repeat=l):
                if edim(columns)<bits:
                    continue
                f = code_test(bits,columns)
                check(0<f<1)
                codes += 1
    print(f"Hidden labels: {formulas} signed power sums and {codes} code identities by erasure enumeration.")
    for k in range(3,8):
        groups = tag_groups(k,3)
        for cols in ((1,),(1,1),(1,2,3),(3,5,6,7)):
            b = edim(cols)
            for m in range(4,k+2):
                p = tuple(range(1,m))+(0,)
                q = inverse(p)
                actual = type_contraction(groups,p,q,cols)
                x,y = tag_masses(groups,m)
                expected = sum(1-4**((hadamard_word(u,cols)&hadamard_word(v,cols)).bit_count())
                               for u,v in product(range(1<<b),repeat=2))
                check(actual==(x-y)*16**len(cols)*expected)
                check((actual==0)==(m<=k))
                witness += 1
    for j in (2,3):
        p = (1,0,3,2) if j==2 else (1,4,3,2,0)
        q = (3,2,1,0) if j==2 else (3,2,1,0,4)
        for groups in (tag_groups(3,2),tag_groups(5,2),[(0,1,2),(1,1,1)],
                       [(0,1,2),(1,4,1)],[(0,1,2),(1,8,1)]):
            a,b = tag_masses(groups,j)
            c,d = tag_masses(groups,2)
            for cols in ((1,),(1,2,3),(3,5,6,7)):
                val = type_contraction(groups,p,q,cols)
                check((val==0)==(a*c==b*d))
                check(val*(a*c-b*d)>=0)
                lower += 1
    cases = partial_tag_contractions(5,2)
    print(f"One unknown helper: {cases} formal partial contractions, {witness} full-cycle tests and {lower} lower-moment tests.")
    for n in range(1,9):
        f = greedy_phase(n)
    d = 256
    check(f<Q(401,100000) and f+Q(1,d*d)<Q(41,10000))
    print(f"Greedy phase code: d={d}, 32 raw bits, swap fidelity {f}, other choices n=1 through 7 checked.")
    check_tag_ode()


def fingerprint_series(groups,m):
    """Integer exponential generating functions. Slots of size one share a symbol."""
    def mult(a,b):
        s = Counter()
        for (i,u),x in a.items():
            for (j,v),y in b.items():
                if i+j<=m:
                    s[i+j,tuple(sorted(u+v))] += comb(i+j,i)*x*y
        return s
    out = Counter({(0,()):1})
    for sign,c,x in groups:
        a = Counter({(0,()):1})
        for i in range(1,m+1):
            a[i,(i if i==1 or not sign else -i,)] = x**i
        while c:
            if c&1:
                out = mult(out,a)
            c //= 2
            if c:
                a = mult(a,a)
    return out


def fingerprint_tests():
    laws = compared = after = 0
    for k,r in ((3,2),(4,2),(5,2),(6,3),(7,5),(8,2)):
        groups = tag_groups(k,r)
        normal = sum(tag_masses(groups,1))
        largest = Q(max(x for _,_,x in groups),normal)
        p2 = Q(sum(tag_masses(groups,2)),normal**2)
        top = k+3
        table = fingerprint_series(groups,top)
        for j in range(1,top+1):
            mass = sum(x for (m,f),x in table.items() if m==j)
            check(mass==normal**j)
            gap = 0
            for (m,f),x in table.items():
                if m==j:
                    dual = tuple(sorted(1 if i==1 else -i for i in f))
                    gap += abs(x-table[m,dual])
            tv = Q(gap,2*mass)
            check((tv==0)==(j<=k))
            check(tv<=comb(j,2)*p2)
            if 2*j*largest<=1:
                bound = 4*Q(21,20)*j*j*p2*(2*j*largest)**(k-1)
                if bound<1:
                    check(tv<=bound/(2*(1-bound)))
                    compared += 1
                    after += j>k
            laws += 1
    # Certify -log(2-sqrt(e))<1.05 by a rational tail bound on exp(1/2).
    partial = sum(Q(1,2**i*factorial(i)) for i in range(9))
    upper = partial+Q(1,2**9*factorial(9))*Q(20,19)
    lower = sum(Q(21,20)**i/factorial(i) for i in range(10))
    check((2-upper)*lower>1)
    x = Q(21,20)*32/2**32
    check(x/(2*(1-x))<Q(4,10**9))
    check(after>0)
    print(f"Repeated labels: {laws} exact count laws, {compared} bounds including {after} after the matched orders.")
    print("Rational tail certificate: distance below 4/10^9 through 2097152 copies at k=32 and delta=1/65536.")


def extra_record_checks():
    bits = 0
    for k in range(4,10):
        for r in range(4,k+1):
            for m in range(2,k+1):
                for a in range(m+1):
                    # a positions of a fixed report string contain a one.
                    # Conditional probabilities of a one are 1/3 and 2/3.
                    diff = 0
                    for mask in range(1<<(k-1)):
                        mult = mass = 1
                        for j in range(2,k+1):
                            if mask>>(j-2)&1:
                                mass *= 2
                            else:
                                mult *= 2**j
                        reported = 2 if mask>>(r-2)&1 else 1
                        diff += (-1)**mask.bit_count()*mult*mass**m*reported**a*(3-reported)**(m-a)
                    expected = ((2**r)*2**(m-a)-(2**m)*2**a)*prod(
                        2**j-2**m for j in range(2,k+1) if j!=r)
                    check(diff==expected)
                    if m<r:
                        check(not diff)
                    if m==r and not a:
                        check(diff)
                    bits += 1
    trials = 0
    for k in range(1,4):
        for p,q in product(permutations(range(k)),repeat=2):
            for active,swaps in product(range(1<<k),repeat=2):
                check(tag_graph_value(p,q,active,swaps)==
                      tag_graph_value(p,q,active,((1<<k)-1)^swaps))
                trials += 1
    p,q = (1,2,3,0),(3,0,1,2)
    framed = 0
    for cols in ((1,),(1,1),(1,2,3),(3,5,6,7)):
        b = edim(cols)
        values = []
        for mask in range(16):
            val = 0
            for u,v in product(range(1<<b),repeat=2):
                a,w = hadamard_word(u,cols),hadamard_word(v,cols)
                val += prod(tag_graph_value(p,q,3*((a>>j)&1)+12*((w>>j)&1),mask)
                            for j in range(len(cols)))
            values.append(val)
        for mask,v in enumerate(values):
            if mask.bit_count()>2:
                check(v>values[15^mask])
            elif mask.bit_count()==2:
                check(v==values[15^mask])
        for den in range(3,10):
            # Two complementary type probabilities t=1/den and 1-t.
            check(sum(x*((den-1)**i.bit_count()-(den-1)**(4-i.bit_count()))
                      for i,x in enumerate(values))>0)
            framed += 1
    print(f"Calibration: {bits} binary report coefficients, {trials} registerwise tests below four and {framed} strict fourth-order differences.")


def label_certificate():
    """Regenerate and check an exact existence certificate for 31 displaced weights.

    The unknowns are roots specified by an integer polynomial system and one
    isolating box. Rounding only finds a candidate center. The integer checks
    of derivative, residual and sign are independent of Newton convergence.
    """
    from math import isqrt, lcm
    k,n,precision = 32,8,320
    d,scale = 1<<n,1<<precision
    delta = Q(1,d*d)
    h = delta/(4*k**3)
    N = 2**16*k**3*d**4
    added = Q(scale,N)/h
    check(added.denominator==1)
    t = int(added)
    base = [(2*i-1)**2*(scale//4) for i in range(1,k)]
    mult = [isqrt((k**6-1)//i**7)+1 for i in range(1,k)]
    check(all((r-1)**2*i**7 < k**6 <= r*r*i**7 for i,r in enumerate(mult,1)))
    radius = 1<<96
    common = lcm(*range(2,k+1))

    def residuals(c):
        return [N*t**j+sum(m*(v**j-u**j) for v,u,m in zip(c,base,mult))
                for j in range(2,k+2)]

    def inverse(c):
        # Row i, column j-2 of the inverse Jacobian at c, up to a row denominator.
        out = []
        for i,z in enumerate(c):
            poly,den = [1],z*mult[i]*common
            for j,u in enumerate(c):
                if i==j:
                    continue
                den *= z-u
                poly = [a-u*b for a,b in zip([0]+poly,poly+[0])]
            check(den)
            row = [a*(common//j) for j,a in enumerate(poly,2)]
            out.append((row,den))
        return out

    c = list(base)
    for _ in range(9):
        err = residuals(c)
        matrix = inverse(c)
        c = [u-round(Q(sum(a*x for a,x in zip(row,err)),den))
             for u,(row,den) in zip(c,matrix)]
    check(t>0 and t<c[0]-radius and all(x+2*radius<y for x,y in zip(c,c[1:])))
    matrix,err = inverse(c),residuals(c)
    weighted = [sum(m*((x+radius)**(j-1)-x**(j-1)) for m,x in zip(mult,c))*j
                for j in range(2,k+1)]
    for i,(row,den) in enumerate(matrix):
        # Independent check of all (31 by 31) entries of B times the Jacobian.
        for j,(m,v) in enumerate(zip(mult,c)):
            check(sum(a*l*m*v**(l-1) for l,a in enumerate(row,2))==den*(i==j))
        check(4*abs(sum(a*x for a,x in zip(row,err))) <= abs(den)*radius)
        check(4*sum(abs(a)*x for a,x in zip(row,weighted)) <= abs(den))
    tailerr = sum(m*((x+radius)**(k+1)-x**(k+1)) for m,x in zip(mult,c))
    check(abs(err[-1])>tailerr)
    minority = sum(m*v for m,v in zip(mult,base))
    mass = N*t+minority+sum(m*v for m,v in zip(mult,c))
    low,high = mass-sum(mult)*radius,mass+sum(mult)*radius
    b_lo,b_hi = Q(minority,high),Q(minority,low)
    check(b_hi<=delta)
    pmax = Q(max(base+[x+radius for x in c]+[t]),low)
    p2 = Q(2*sum(m*x*x for m,x in zip(mult,base)),low**2)
    samples = k*d*d
    check(2*samples*pmax<=1)
    majorant = 4*Q(21,20)*samples**2*p2*(2*samples*pmax)**(k-1)
    bound = majorant/(2*(1-majorant))
    check(0<majorant<1 and bound<Q(4,10**9))
    f,columns = greedy_phase(n,detail=True)
    check(f==Q(16961553,4294967296))
    highF,lowF = 1-b_hi*(1-f),f+b_hi*(1-f)
    check(highF>Q(999984,10**6) and lowF<Q(3965,10**6))
    alt,other_columns = greedy_phase(n,all_ones=True,detail=True)
    check(all(x&1 for x in other_columns) and alt<=(1+Q(81,128)**n)/d)
    def ceiling(x):
        return -((-x.numerator)//x.denominator)
    # Machine-friendly short bounds. All arithmetic above is exact.
    return dict(order=k,terminal_dimension=d,label_count=N+2*sum(mult),
                majority_extra_count=N,majority_extra_weight=t,
                multiplicities=mult,minority_weights=base,
                majority_centers=c,radius=radius,scale=scale,
                code_columns=columns,assisted_columns=other_columns,
                assisted_code_fidelity=str(alt),matched_code_fidelity=str(f),
                minority_trillionths=[int(10**12*b_lo),ceiling(10**12*b_hi)],
                first_unmatched_sign=1 if err[-1]>0 else -1,
                high_fidelity_lower_trillionths=int(10**12*highF),
                low_fidelity_upper_trillionths=ceiling(10**12*lowF),
                sample_count=samples,distance_upper_quadrillionths=ceiling(10**15*bound))


def check_certificate_faces(certificate):
    """A second exact test, using only signs of integrated cardinal polynomials."""
    from math import lcm
    centers = certificate['majority_centers']
    base,mult = certificate['minority_weights'],certificate['multiplicities']
    radius = certificate['radius']
    t,N = certificate['majority_extra_weight'],certificate['majority_extra_count']
    k = certificate['order']
    check(k==len(centers)+1==len(base)+1==len(mult)+1)
    check(centers[0]-radius>t>0 and all(x+2*radius<y for x,y in zip(centers,centers[1:])))
    den = lcm(*range(1,k+1))
    faces = 0
    for i,c in enumerate(centers):
        # Build the polynomial in descending degree by a different recurrence.
        a = [1]
        for j,r in enumerate(centers):
            if j!=i:
                a = [a[0]]+[a[z]-r*a[z-1] for z in range(1,len(a))]+[-r*a[-1]]
        coeffs = [((-1)**(k-2-i))*x*(den//(k-j)) for j,x in enumerate(a)]
        def integral(z):
            v = 0
            for b in coeffs:
                v = v*z+b
            return v*z*z
        const = N*integral(t)-sum(r*integral(x) for r,x in zip(mult,base))
        upper = lower = const
        for j,v in enumerate(centers):
            if j==i:
                upper += mult[j]*integral(v-radius)
                lower += mult[j]*integral(v+radius)
            else:
                # The only stationary point inside this box is its own center.
                candidates = [mult[j]*integral(v+s*radius) for s in (-1,0,1)]
                upper += max(candidates)
                lower += min(candidates)
        check(upper<0<lower)
        faces += 2
    return faces


def certificate_test():
    import json
    from pathlib import Path
    c = label_certificate()
    supplied = json.loads(Path(__file__).with_name('label-certificate.json').read_text(encoding='utf-8'))
    check(supplied==c)
    faces = check_certificate_faces(supplied)
    b = Q(c["minority_trillionths"][1],10**12)
    check(8*(1-b)>Q(799995,100000) and 32*b<Q(17,100000))
    check(Q(256*c["low_fidelity_upper_trillionths"],10**12)**500 < 2**9)
    print(f"Label box: {faces} opposed faces certified by exact polynomial ranges.")
    print(f"Label certificate: {c['label_count']} weights in groups, {len(c['majority_centers'])} roots, {c['sample_count']} copies, distance at most {c['distance_upper_quadrillionths']}/10^15.")
    print(f"Fidelity: high at least {c['high_fidelity_lower_trillionths']}/10^12, low at most {c['low_fidelity_upper_trillionths']}/10^12. All-ones code {c['assisted_code_fidelity']}.")


def normalizer_test():
    """Large example without Newton centers, then link the two root boxes."""
    import json
    from pathlib import Path
    c = json.loads(Path(__file__).with_name('label-certificate.json').read_text(encoding='utf-8'))
    nodes = [(2*i-1)**2 for i in range(1,32)]
    weights = c['multiplicities']
    check(len(weights) == len(nodes))
    for i,w in enumerate(weights,1):
        check((w-1)**2*i**7 < 32**6 <= w*w*i**7)
    check(sum(Q(1,a) for a in nodes)*Q(16,15) < Q(4,3))
    total, squares = (sum(w*a**j for a,w in zip(nodes,weights)) for j in (1,2))
    check((total,squares) == (180830,111942326))
    nominal = 2**35 + 2*total
    check(nominal == 34360100028 and nominal-Q(256,3) > 34360099942)
    scale = 34360099942
    m = 2**21
    x = Q(21,5)*m*m*Q(2*squares,scale**2)*Q(2*m*nodes[-1],scale)**31
    check(2*m*nodes[-1] < scale and x < Q(83109,10**15))
    check(x/(2*(1-x)) < Q(41555,10**15))
    f = Q(16961553,4294967296)
    b = Q(total,scale)
    check(1-b*(1-f) >= Q(999994757993,10**12))
    check(f+b*(1-f) <= Q(3954411309,10**12))
    check(len(c['majority_centers']) == 31)
    for i,(a,z) in enumerate(zip(nodes,c['majority_centers']),1):
        check((16*(abs(z-a*2**318)+c['radius']))**2 <= i*2**636)
    print("Normalizer: 31 intervals linked, distance and both fidelities also bounded without centers.")


def regular_specialization(powers, maximum):
    """Schur values by Newton recurrences and a rational Jacobi-Trudi determinant."""
    h = [Q(1)]
    for i in range(1,maximum+1):
        h.append(sum(h[i-j]*powers[j] for j in range(1,i+1))/i)
    out = {():Q(1)}
    for m in range(1,maximum+1):
        for shape in column_partitions(m):
            d = len(shape)
            rows = [[h[l-i+j] if l-i+j >= 0 else Q(0)
                     for j in range(d)] for i,l in enumerate(shape)]
            det = Q(1)
            for i in range(d):
                k = next((k for k in range(i,d) if rows[k][i]),None)
                if k is None:
                    det = Q(0)
                    break
                if k != i:
                    rows[k],rows[i] = rows[i],rows[k]
                    det = -det
                pivot = rows[i][i]
                det *= pivot
                for k in range(i+1,d):
                    factor = rows[k][i]/pivot
                    if factor:
                        for j in range(i+1,d):
                            rows[k][j] -= factor*rows[i][j]
            out[shape] = det
    return out


def central_power_checks():
    """Keep terms with more than L rows in the signed comparison."""
    maximum = 10
    matched = missing = signed = comparisons = 0
    for L in range(2,7):
        u = [Q(L,L**j) for j in range(maximum+1)]
        uniform = regular_specialization(u,maximum)
        for r in range(2,L+1):
            # Real power sums specify the complex roots without solving for them.
            q = [x if j < r else Q(0) for j,x in enumerate(u)]
            e = [Q(1)]
            for j in range(1,L+1):
                e.append(sum((-1)**(h-1)*q[h]*e[j-h] for h in range(1,j+1))/j)
            p = q[:L+1]
            for j in range(L+1,maximum+1):
                p.append(sum((-1)**(h-1)*p[j-h]*e[h] for h in range(1,L+1)))
            x = [sum(comb(j,h)*p[h]*Q(-1,L)**(j-h) for h in range(j+1))
                 for j in range(maximum+1)]
            check(all(x[j] == 0 for j in range(1,r)) and x[r] == -u[r])
            actual, formal, shifted = [regular_specialization(pw,maximum) for pw in (p,q,x)]
            norm = [Q(1)]
            costs = [Q(0)]
            for m in range(1,maximum+1):
                total = tail = signed_mass = actual_mass = distance = chi = shifted_norm = Q(0)
                cauchy = Q(0)
                for shape in column_partitions(m):
                    contents,f = contents_and_hooks(shape)
                    reference = Q(f*prod(L+k for k in contents),factorial(m)*L**m)
                    check(uniform[shape] == reference)
                    total += f*abs(actual[shape])
                    actual_mass += f*actual[shape]
                    signed_mass += f*formal[shape]
                    tail += f*abs(formal[shape]-actual[shape])
                    signed += int(formal[shape] < 0)
                    distance += f*abs(reference-actual[shape])
                    multiplicities = Counter(shape)
                    centralizer = prod(k**z*factorial(z) for k,z in multiplicities.items())
                    cauchy += prod(x[h]**2 for h in shape)/centralizer
                    if len(shape) > L:
                        check(reference == actual[shape] == shifted[shape] == 0)
                        missing += int(formal[shape] != 0)
                    else:
                        chi += f*(actual[shape]-reference)**2/reference
                        shifted_norm += f*shifted[shape]**2/reference
                        matched += 1
                check(actual_mass == signed_mass == 1)
                check(distance**2 <= chi)
                check(cauchy == sum(shifted[t]**2 for t in column_partitions(m)))
                norm.append(total)
                costs.append(shifted_norm)
                check(chi == sum(comb(m,j)*costs[j] for j in range(1,m+1)))
                # Tilted alphabets agree through L, but a signed formal law can
                # put mass on physically absent blocks. Check the exact tail cost.
                correction = Q(0)
                for j in range(L+1,m+1):
                    for parts in column_partitions(j):
                        mult = Counter(parts)
                        z = prod(h**v*factorial(v) for h,v in mult.items())
                        correction += Q(factorial(m),factorial(m-j)*z)*prod(
                            abs(q[h]-p[h])*Q(2**(h-1),factorial(h)) for h in parts)
                check(tail <= max(norm)*correction)
                comparisons += 1
    check(signed > 0 and missing > 0)
    print(f"Complex alphabet: {comparisons} exact laws, {matched} occupied blocks, {missing} signed nonzero blocks beyond dimension, {signed} negative coefficients.")


def open_cycle_checks():
    """Contract the one-bit matrices through transfer matrices on two helper slots."""
    def entries(swapped):
        # Unnormalized W. Equal strings at the two terminals use a logical bit.
        blocks = {}
        for a,b,f,g,x,y in product(range(2),repeat=6):
            active = a^b
            v,w = (y,x) if active and swapped else (x,y)
            pair = ((a,g,y),(b,g,w))
            blocks.setdefault(pair,[]).append((2*f+x,2*f+v,(-1)**((f+g)*active)))
        return blocks
    blocks = [entries(t) for t in (0,1)]
    def transfer(s,t):
        out = [[0]*16 for _ in range(16)]
        for label in blocks[s].keys() & blocks[t].keys():
            for a,b,x in blocks[s][label]:
                for c,d,y in blocks[t][label]:
                    out[4*a+c][4*b+d] += x*y
        return out
    def multiply(left,right):
        return [[sum(x*y for x,y in zip(row,col)) for col in zip(*right)] for row in left]
    def norm_series(mat):
        out = {}
        power = mat
        for j in range(1,13):
            out[j] = Q(8**j*sum(power[k][k] for k in range(16)),32**(2*j))
            power = multiply(power,mat)
        return out
    grams = {(s,t):norm_series(transfer(s,t)) for s,t in product(range(2),repeat=2)}
    check(grams[0,1] == grams[1,0])
    def distance(j):
        return grams[0,0][j]+grams[1,1][j]-2*grams[0,1][j]
    for j in range(1,13):
        check(distance(j) == Q(4,16**j)*sum(
            comb(j,w)*(5-Q(8,2**w)) for w in range(2,j+1,2)))
    check((distance(2),distance(4)) == (Q(3,64),Q(45,32768)))
    # A separate computation of the second moment after dropping the label.
    for j in range(10):
        bias = Q(j,20)
        options = []
        for t in (bias,1-bias):
            mixtures = [Q(1)-t,t]
            matrix = [[0]*16 for _ in range(16)]
            for a,b in product(range(2),repeat=2):
                block = transfer(a,b)
                for k,l in product(range(16),repeat=2):
                    matrix[k][l] += mixtures[a]*mixtures[b]*block[k][l]
            options.append(sum(matrix[k][l]*matrix[l][k]
                               for k,l in product(range(16),repeat=2)))
        check(options[0] > options[1])
    check(grams[0,0][2] > grams[1,1][2])
    labels = [(Q(1,60),1)]*32 + [(Q(4,60),1)] + [(Q(2,60),-1)]*12
    moment = lambda n:sum(sign*p**n for p,sign in labels)
    check([moment(h) for h in range(1,5)] == [Q(1,5),0,0,Q(1,135000)])
    mean = moment(1)
    # Differentiate both copies of the report law by direct summation.
    factors = []
    for a,b in product((-1,1),repeat=2):
        factors.append(sum(p**2*sign*(sign-mean)*(a+b) for p,sign in labels))
    d2 = sum(v*v for v in factors)*distance(2)/4
    d4 = moment(4)**2*distance(4)
    check(d2 == Q(1,15000))
    check(200**2*d2/2 == Q(4,3) and 3000**4*d4/4 == Q(3125,2048))
    # Rational enclosure for Phi(sqrt(x)/2). Use the integrated exp(-s^2/2)
    # series and square to remove the square root. 333/106 < pi < 355/113.
    for x,lower in [(Q(3125,2048),73155),(Q(4,3)+Q(3125,2048),80105)]:
        integral = lambda n:sum((-x/8)**k / (factorial(k)*(2*k+1)) for k in range(n))
        check((Q(lower,10**5)-Q(1,2))**2 < x*integral(12)**2/(8*Q(355,113)))
        check(x*integral(13)**2/(8*Q(333,106)) < (Q(lower+10,10**5)-Q(1,2))**2)
    print("Bell crossover: 48 matrix powers, 10 mixed-label order tests, 45 labels, Gaussian limits 0.7316 and 0.8011.")


def insertion_moment_tests():
    """Exact overlap patterns, with no asymptotic pruning in the recurrence.

    With m ~ L^(2-2/r), sum over ordered letters and normalize by m^(r/2).
    Test the limits of Tr(score^p times the h-fold insertion) on the scalar
    reference directly, without using the Jucys-Murphy inverse expansion.
    """
    def representative(parts):
        total = 0
        out = []
        for j in parts:
            out.extend(range(total+1,total+j))
            out.append(total)
            total += j
        return tuple(out)
    def fall(x,k):
        return comb(x,k)*factorial(k)
    cases = patterns = finite = 0
    for r,maximum in [(2,8),(3,6),(4,4),(5,3)]:
        normal = [1,1]
        for j in range(2,maximum+1):
            normal.append(normal[-1]+(j-1)*r*normal[-2])
        counts = Counter({():1})
        for p in range(1,maximum+1):
            future = Counter()
            for parts,count in counts.items():
                tau = representative(parts)
                v = len(tau)
                for k in range(min(r,v)+1):
                    extended = tau+tuple(range(v,v+r-k))
                    for pos in combinations(range(r),k):
                        fresh = iter(range(v,v+r-k))
                        base = [None if j in pos else next(fresh) for j in range(r)]
                        for old in permutations(range(v),k):
                            labels = base.copy()
                            for j,x in zip(pos,old):
                                labels[j] = x
                            # Compose with this cycle. Previously unseen letters
                            # are numbered in order of first appearance.
                            result = list(extended)
                            for a,b in zip(labels,labels[1:]+labels[:1]):
                                result[a] = extended[b]
                            name = tuple(sorted(map(len,cycles(result)),reverse=True))
                            future[name] += count
            counts = future
            patterns += sum(counts.values())
            for m in (r*p,r*p+7):
                check(sum(cnt*fall(m,sum(parts)) for parts,cnt in counts.items())
                      == fall(m,r)**p)
                finite += 1
            for h in range(p+1):
                leading = 0
                for parts,cnt in counts.items():
                    v = sum(parts)
                    length = v-len(parts)
                    # In the regular trace each inserted cycle must be the
                    # inverse of a full r-cycle already in the product.
                    mult = fall(parts.count(r),h)*r**h
                    exponent = 2*(r-1)*v-r*(r-1)*p-r*length
                    check(exponent <= 0)
                    if exponent == 0:
                        leading += cnt*mult
                check(leading == r**h*fall(p,h)*normal[p-h],r,p,h,leading)
                cases += 1
    print(f"Gaussian insertion: {cases} exact leading moments on {patterns} patterns, {finite} finite checks.")


def budget_checks():
    """Compare every split with dynamic programming for Theorem 46."""
    plans = totals = 0
    for q in range(2,7):
        for k in range(2,10):
            choices = [[k]]+[list(range(1,k)) for _ in range(q-2)]+[[0]]
            gain = lambda x,y: comb(x+k-y,x)
            all_gains = [tuple(gain(x,y) for x,y in zip(xs,xs[1:]))
                         for xs in product(*choices)]
            plans += len(all_gains)
            strongest = max(map(min,all_gains))
            for d in (5,19,997,10**5):
                penalty = lambda x: max(Q(1),Q(d,x))
                best = min(prod(map(penalty,w)) for w in all_gains)
                prev = {k:(Q(1),4**k)}
                for allowed in choices[1:]:
                    nxt = {}
                    for y in allowed:
                        cost = min(c*penalty(gain(x,y)) for x,(c,_) in prev.items())
                        low = max(min(b,gain(x,y)) for x,(_,b) in prev.items())
                        nxt[y] = cost,low
                    prev = nxt
                check(prev[0] == (best,strongest),q,k,d)
                totals += 1
            if q == 2:
                check(strongest == comb(2*k,k))
            if q == 3:
                check(strongest == comb(k+k//2,k))
    return plans,totals


def packet_checks():
    """Explicit signed matching contractions with two candidates per part.

    Use a length-five diagram marked at the first inner column. Condition
    on a specified layer walk in each record. A spare step enters a guard.
    """
    pairs = trials = 0
    for length in (1,2):
        q = (5+length-1)//length
        full = (1 << (q-1))-1
        def weights(reverse):
            # For each inner crossing keep its actual departure and arrival tracks.
            counter = Counter()
            for word in product((0,1), repeat=q+2):
                tracks = iter(word)
                previous_end = None
                mask = 0
                w = 1
                for j in range(q):
                    start = j*length
                    v = 0 if not j else next(tracks)
                    if j and v == previous_end:
                        mask |= 1 << (j-1)
                    for i in range(start,min(5,start+length)):
                        if i == 0:
                            v = 0
                        elif i == 4:
                            if v != 0:
                                w = 0
                            v = 0
                        else:
                            previous,v = v,next(tracks)
                            w *= 3 if (previous != v) == (i == 1 and not reverse) else 1
                    previous_end = v
                counter[mask] += w
            # Normalize the signed law after gating on the specified layer walks.
            return {i:Q(counter[i],sum(counter.values())) for i in range(full+1)}
        pos,neg = weights(False),weights(True)
        delta = [pos[i]-neg[i] for i in range(full+1)]
        check(delta[full] and all(sum(delta[j] for j in range(full+1) if j&i == i) == 0
                                  for i in range(full)))
        for residue in range(3):
            # Keep only assignments satisfying an index-dependent indicator.
            jobs = [x for x in product((0,1),repeat=q) if sum(x)%3 == residue]
            def size(x,i):
                l,h = 1+x[i],2+x[i+1]
                return comb(l+h,l)
            # Directly enumerate pairs of histories. A common match
            # contributes its full permutation count, including no links.
            direct = Q(0)
            for x,y in product(jobs,repeat=2):
                counts = [size(x,i) if x[i:i+2] == y[i:i+2] else 1 for i in range(q-1)]
                for u,v in product(range(full+1),repeat=2):
                    mult = prod(c for i,c in enumerate(counts) if (u&v) & (1<<i))
                    direct += delta[u]*delta[v]*mult
                    pairs += 1
            surviving = sum(prod(size(x,i)-1 for i in range(q-1)) for x in jobs)*delta[full]**2
            check(direct == surviving)
            trials += 1
    return pairs,trials


def persistent_checks():
    """Check normalized permutation sums for bounded words with a rare flag."""
    # One color. A squared contraction asks for both histories to be
    # constant on every cycle.
    laws = [{(x,):1 for x in range(3)},
            {(0,0):3,(1,1):1,(1,0):2,(2,1):1,(1,2):2},
            {(0,0):1,(0,1):4,(1,0):3,(1,1):2,(1,2):4,(2,0):1,(2,2):1}]
    checks = 0
    for law in laws:
        groups = {}
        for w,z in law.items():
            f = tuple(w.index(i) for i in w)
            groups.setdefault(f,{})[w] = z
        p = len(next(iter(law)))
        for k in (1,2,3):
            n = p*k
            perms = [(s,cycles(s)) for s in permutations(range(n))]
            for flags in product(groups,repeat=k):
                pieces = [groups[f] for f in flags]
                hist = [(sum(ws,()),prod(law[w] for w in ws)) for ws in product(*pieces)]
                total = sum(v for _,v in hist)
                zz = sum(wt*zt*prod(factorial(i) for i in Counter(zip(w,z)).values())
                         for w,wt in hist for z,zt in hist)
                direct = sum(sum(wt for w,wt in hist if all(w[i] == w[j] for i,j in enumerate(s)))**2
                             for s,_ in perms)
                check(zz == direct)
                keys = tuple((j,x) for j,f in enumerate(flags) for x in f)
                sub = [v for v,_ in perms if all(keys[i] == keys[j] for i,j in enumerate(v))]
                check(direct >= total**2*len(sub))
                den = sum(3**len(cycles(v)) for v in sub)
                values = {}
                for s,_ in perms:
                    moved = sum(keys[i] != keys[j] for i,j in enumerate(s))
                    num = sum(3**len(cycles(compose(s,v))) for v in sub)
                    check(num**2 * 3**moved <= den**2 * factorial(p)**(2*moved))
                    if moved == 0:
                        check(num == den)
                    values[moved] = values.get(moved,0)+1
                check(all(z <= len(sub)*n**r for r,z in values.items()))
                checks += len(perms)
    return checks


def fixed_checks():
    changed = tested = 0
    cases = flows = joined = patterns = gates = longer = 0
    for lengths,m in (((5,),2), ((5,),4), ((7,),4), ((5,7),4), ((9,),8)):
        common = spectra = reference = None
        for bits in product(range(2),repeat=len(lengths)):
            active = [b for b,i in zip(lengths,bits) if i]
            k, ops, variables = fixed_alphabet(lengths,m,active)
            diff, amount = aligned_exterior(k,ops,variables)
            changed += diff
            tested += amount
            rev = {(y,x):w for (x,y),w in k.items()}
            vs = {x for x,y in k}
            d = len(vs)//2
            check(2*d == len(vs) and d%5 == 0 and set(k.values()) == {1,3,4})
            check(set(rev) == set(k))
            e = 9*d//5
            out = []
            for t, mult in ((k,3),(rev,1)):
                rows = Counter()
                adj = {}
                ratios = Counter()
                for (x,y),w in t.items():
                    rows[x] += w
                    adj.setdefault(x,set()).add(y)
                    ratios[Q(w,t[y,x])] += w
                check(set(rows.values()) == {8} and set(rows) == vs)
                reached = {(0,0,0)}
                todo = list(reached)
                for x in todo:
                    new = adj[x]-reached
                    reached.update(new)
                    todo.extend(new)
                check(reached == vs)
                check(ratios == {Q(1):64*d//5,Q(3):12*d//5,Q(1,3):4*d//5})
                p = {(x,y):w for (x,y),w in t.items() if not x[1]%2 and y[1]%2}
                check(sum(p.values()) == 4*e)
                a, z = Counter(), Counter()
                for (x,y),w in p.items():
                    a[x] += w
                    z[y] += w
                sig = (sorted(p.values()),sorted(a.values()),sorted(z.values()))
                if spectra is None:
                    spectra = sig
                check(sig == spectra)
                if mult == 3:
                    if common is None:
                        common = p
                    check(p == common)
                # Reconstruct the end from the positive support only.
                u, = [x for x in a if len(adj[x]-{x}) == 5]
                y, = [v for v in adj[u] if t[u,v] == 4]
                x, = [v for v in adj[y]-{u} if len(adj[v]-{v}) == 3]
                check(t[x,y] == mult)
                # Find the maximum common capacity without using the block decomposition.
                for demand in (mult, mult+1):
                    f = fractional_match({key:Q(w,demand) for key,w in p.items()})
                    check((f == d) == (demand == mult))
                    flows += 1
                # Holds at both ends of a move, with a sign for its orientation.
                score = sum((-1)**(x[1]%2)*w*t.get((x,x),0)*t.get((y,y),0)
                            for (x,y),w in t.items() if x != y)
                check(score == (mult-2)*32)
                out.append([[simple_weight(t,i,c) for i in (3,*lengths)] for c in (0,1)])
            if reference is None:
                reference = out
            for c in (0,1):
                sign = 2*c-1
                check(out[0][c][0]-out[1][c][0] == sign*4**3//2)
                for j,b in enumerate(lengths,1):
                    if any(i < b for i in active):
                        continue
                    delta = out[0][c][j]-out[1][c][j]
                    base = reference[0][c][j]-reference[1][c][j]
                    check(delta-base == sign*(b in active)*m*4**b//2**(b-2))
                    joined += 1
            if active:
                b = min(active)
                # Compare to reversal with the common marked end held forward.
                fake = {e:(k[e] if e[0][0] == e[1][0] == 0 else rev[e]) for e in k}
                for length in range((b+1)//2,b):
                    check(gated_mass(fake,b,length)-gated_mass(k,b,length)
                          == m*4**(2*length)//2**(b-2),b,length)
                    gates += 1
                for length in range(1,b//2+1):
                    q = (b+length-1)//length
                    check(multi_word(fake,b,length)-multi_word(k,b,length)
                          == m*4**(q*length)//2**(b-2),b,length)
                    longer += 1
            cases += 1
            if lengths == (5,) and m == 2:
                pat = connected_patterns(k,4)
                if not bits[0]:
                    original = pat
                else:
                    check(pat == original)
                    patterns = len(pat)
    pairs, levels = overlap_checks()
    plans,totals = budget_checks()
    comparisons,groups = packet_checks()
    print(f"Allocation: {plans} placements, {totals} optima, {comparisons} history pairs, {groups} masked tests.")
    reg = persistent_checks()
    covers, scores, matchings = several_checks()
    print(f"Several records: {covers} covers, {scores} weakest joins, {matchings} partial matchings, {longer} gates.")
    print(f"Persistent bases: {reg} permutation tests, {pairs} layer pairs, {levels} maxima, {gates} gates.")
    print(f"Fixed transitions: {cases} chains, {flows} flow bounds, {joined} path gaps, {patterns} colored patterns.")
    print(f"Exterior coordinates: {changed} differences before alignment, zero after on {tested} entries.")


def resistance_checks():
    """Solve the grounded energy equations and check the increment identity pointwise."""
    points=graphs=0
    for d in (3,5,7,9):
        inner=set(range(1,d-1))
        for biased in ({1},inner,{d-2},{d//2}):
            for mode in (0,1,2):
                nums={i:(8 if mode==0 else (4+i%4 if mode==1 else 7))
                      for i in inner if i in biased or mode==1}
                vs,t=layered_chain(d,nums,biased,8)
                K={(v,w):Q(a,16) for (v,w),(a,i) in t.items() if a}
                n=len(vs)
                L=[[int(v==w)-(K.get((v,w),Q(0))+K.get((w,v),Q(0)))/2
                    for w in vs] for v in vs]
                rows=[r[:-1]+[Q(i==j) for j in range(n-1)] for i,r in enumerate(L[:-1])]
                for i in range(n-1):
                    a=rows[i][i]
                    check(a>0)
                    rows[i]=[x/a for x in rows[i]]
                    for j in range(n-1):
                        if j!=i and rows[j][i]:
                            rows[j]=[x-rows[j][i]*y for x,y in zip(rows[j],rows[i])]
                inv={v:r[n-1:]+[Q(0)] for v,r in zip(vs,rows)}
                inv[vs[-1]]=[Q(0)]*n
                for x,y in combinations(vs,2):
                    if x[1]!=y[1]:
                        continue
                    g={v:a-b for v,a,b in zip(vs,inv[x],inv[y])}
                    R=g[x]-g[y]
                    check(0<R<=4*(y[0]-x[0]) and R==max(g.values())-min(g.values()))
                    check(sum(z*(g[v]-g[w])**2 for (v,w),z in K.items())==2*R)
                    P=Counter()
                    rev=Counter()
                    for (v,w),z in K.items():
                        P[v]+=z*g[w]
                        rev[w]+=z*g[v]
                    for v,w in K:
                        step=g[w]-P[v]+g[v]-rev[w]
                        boundary=g[v]-rev[v]-g[w]+rev[w]
                        check(step+boundary==2*((v==x)-(v==y)))
                        points+=1
                graphs+=1
    print(f"Resistance checks: {graphs} networks, {points} oriented step identities.")


def skeleton_checks():
    """Recover the end pairs on pruned support, including adjacent and separated marks."""
    total=0
    for d in range(5,14,2):
        for b in range(3,d-1,2):
            for marked in combinations(range(1,d-1),b):
                vs,t=layered_chain(d,{i:3 for i in marked},set(marked),4)
                g={v:{y for (x,y),(a,i) in t.items() if x==v and y!=x and a} for v in vs}
                core=set(vs)
                while True:
                    remain={v for v in core if len(g[v]&core)>=2}
                    if remain==core:
                        break
                    core=remain
                a,z=marked[0],marked[-1]
                check(core=={v for v in vs if a<=v[0]<=z+1})
                endpoints=set()
                for v in core:
                    if g[v]-core:
                        twins={w for w in core if (g[w]&core)==(g[v]&core)}
                        check(twins=={(v[0],0),(v[0],1)})
                        endpoints |= twins
                check(endpoints=={(j,i) for j in (a,z+1) for i in range(2)})
                check((a%2,a,a-1)!=((z+1)%2,d-1-z,d-2-z))
                total+=1
    print("Skeleton recovery on odd marked sets with at least three marks:",total)

def window_checks():
    """Group comparisons on windows, with early terminations and reversed traversal."""
    tested=windows=ports=0
    for d in range(3,18):
        for side in range(2):
            for limit in range(1,d+1):
                a=limit//2
                tests=records(d,side,limit)
                cnt=Counter()
                pairs=Counter()
                incidence=Counter()
                for path,charges in tests:
                    incidence.update(path)
                    words=[path[i:i+1+a] for i in range(len(path)-a)]
                    if a:
                        words += [w[::-1] for w in words]
                    check(len(set(words))==len(words),d,limit,path)
                    cnt.update(words)
                    pairs.update(min(path[i:i+2+a],path[i:i+2+a][::-1])
                                 for i in range(len(path)-a-1))
                    check(1<=len(charges)<=limit and len(set(charges))==len(charges))
                    ports+=1
                check(max(incidence.values())<=2*(limit+1))
                if d>=limit+3:
                    expected=(2 if a else 1)*sum(p-a+1 for p in (d,d-2))
                    check(len(cnt)==expected and len(pairs)==sum(p-a for p in (d,d-2)))
                    check(2*min(cnt.values())>=limit and 2*min(pairs.values())>=limit)
                for u,v in combinations(cnt,2):
                    check(sum(x==y for x,y in zip(u,v))<=1)
                    windows+=1
                for pos in range(a+1):
                    check(max(Counter(w[pos] for w in cnt).values())<=2)
    for s in range(2,10):
        for pattern0 in partitions(s):
            freqs=tuple(sorted(Counter(pattern0).values()))
            h=len(freqs)
            multi=factorial(s)//prod(factorial(k) for k in freqs)
            check(multi>=falling(s,h-1))
            for r in range(1,5):
                x=factorial(r*s)//prod(factorial(r*k) for k in freqs)
                check(x>=multi**r)
                tested+=1
    print(f"Window comparisons: {ports} records, {windows} pairs, {tested} multinomial tests.")


def conditional_layers():
    """Check all nominal spectral gaps used by the layer measurement on both terminals."""
    cases=0
    for d in range(7,22,2):
        vs,t=layered_chain(d,{j:5+j%2 for j in range(1,d-1)},
                           set(range(1,d-1)),8)
        for flipped in (False,True):
            K={(y,x) if flipped else (x,y):Q(v,8) for (x,y),(v,_) in t.items()}
            for i in range(1,d):
                same=[x for x in vs if x[0]%2==i%2]
                def rho(layers):
                    near=[w for w in vs if w[0] in layers]
                    mat={x:sum((K.get((x,w) if i%2==0 else (w,x),Q(0))
                                for w in near),Q(0)) for x in same}
                    total=sum(mat.values())
                    check(1<=total<=8)
                    return {x:v/total for x,v in mat.items()}
                if i in (1,d-1):
                    outer=0 if i==1 else d
                    step=1 if i==1 else -1
                    A,B,C=(rho({outer+j*step}) for j in (0,2,4))
                    check(A[i,0]==1)
                    D={x:B[x]-A[x]-C[x] for x in same}
                    check(D[i,1]==Q(1,4) and max(v for x,v in D.items() if x!=(i,1))<=0)
                    cases+=2
                else:
                    D=rho({i-1,i+1})
                    lo=min(D[i,0],D[i,1])
                    hi=max(v for x,v in D.items() if x[0]!=i)
                    check(lo-hi>=Q(1,8))
                    cases+=1
    print("Conditional spectra with both end tracks and directions:",cases)


def block_observations():
    """Exact Pauli signs and a finite version of the short-interval stability induction."""
    # Operators are signed permutations with phases in Z/4.
    def multiply(a,b):
        return tuple((a[x][0],(a[x][1]+k)%4) for x,k in b)
    def neg(a):
        return tuple((x,(z+2)%4) for x,z in a)
    def tensor(a,b):
        return tuple((2*i+j,(u+v)%4) for i,u in a for j,v in b)
    local=[((0,0),(1,0)),((1,0),(0,0)),((1,1),(0,3)),((0,0),(1,2))]
    pair=[tensor(a,b) for a,b in product(local,repeat=2)]
    anti=0
    for i,x in enumerate(pair[1:],1):
        for j,y in enumerate(pair[1:],1):
            xy=multiply(x,y)
            yx=multiply(y,x)
            check(xy==yx or xy==neg(yx))
            anti+=int(xy!=yx)
            diag=Counter(a for pos,(p,a) in enumerate(xy) if p==pos)
            check(diag[0]-diag[2]==4*(i==j) and diag[1]==diag[3])
    check(anti==120)
    # Squared sines and Frobenius errors are rational here.
    local_steps=0
    for a in range(64):
        for b in range(64-a):
            v=Q(a,64)
            e=Q(b,64)
            check(e/(1-v)<=v+e)
            local_steps+=1
    # Maximal next state with budget 3/4 in every sliding block of length 3.
    frontier={(0,0):Q(0)}
    for _ in range(50):
        nxt=Counter()
        for (x,y),s in frontier.items():
            for z in range(13-x-y):
                cost=Q(z,16)
                check(s+cost<1)
                val=cost/(1-s)
                check(val<=Q(3,4))
                nxt[y,z]=max(nxt[y,z],val)
                local_steps+=1
        frontier=nxt
    print(f"Qubit calibration: 225 Pauli products, {local_steps} stability steps.")

def reconstruction_checks():
    """Deterministic geometry of clean cuts and validation in Theorem 23."""
    cuts=coverage=grids=0
    for p in range(3,19):
        for L in range(1,p+1):
            trials=[tuple(range(i,i+L+1)) for i in range(p-L+1)]
            trials+= [w[::-1] for w in trials]
            for length in range(L+1,(p+1)//2+1):
                for i in range(p+2-2*length):
                    for j in range(i+length+(length%2),p+2-length,2):
                        def block(x):
                            return 1 if i<=x<i+length else 2 if j<=x<j+length else 0
                        def moved(x):
                            return x+(j-i)*(1 if block(x)==1 else -1 if block(x)==2 else 0)
                        kept={t for t in trials if len(set(map(block,t)))==1}
                        check({tuple(map(moved,t)) for t in kept}==kept)
                        check(all(v%2==moved(v)%2 and moved(moved(v))==v for v in range(p+1)))
                        cuts+=1
    for h in range(1,9):
        for L in (101*h,101*h+1,105*h+3):
            a=L-h
            b=16*h
            J=b//2
            # Trial offsets in increasing and decreasing orientation.
            for off in range(h+1):
                for direction in (1,-1):
                    pos=[off+i for i in range(a+1)][::direction]
                    reserved=set(range(b+h))|set(range(L+1-b-h,L+1))
                    check(set(pos[:b]+pos[-b:])<=reserved)
                    check(not set(pos[b+h:-b-h]) & reserved)
                    check(len(pos[b+h:-b-h])>=2)
                    check(not set(pos[:b]) & set(pos[-b:]))
                    grids+=1
            for p in (3*L-2,4*L+1):
                # Multiple adjacent starts are always witnessed in both orders.
                for j in range(h,p-a-h):
                    low=max(0,j+a+1-L)
                    high=min(j,p-L)
                    check(high-low+1>=h)
                # A successful run offers at least one group, whichever grid residue
                # is selected. Verify coverage of each J+1 vertex interval without
                # supposing the different successful runs share a grid.
                for t in range(p-J+1):
                    end=t+J
                    endpoint=end<b or t>=p-b+1
                    ok1=min(t,p-a-h)-max(h,end-b+1)+1>=h+1
                    ok2=min(t+b-1-a,p-a-h)-max(h,end-a)+1>=h+1
                    check(endpoint or ok1 or ok2,h,p,t)
                    coverage+=1
    # The loss of word agreement lower-bounds the loss of positional agreement.
    mixtures=0
    for b in range(2,7):
        words=[tuple(range(i,i+b)) for i in range(5)]
        words+=[w[::-1] for w in words]
        for c in combinations(words,3):
            for mult in product(range(1,5),repeat=3):
                n=sum(mult)
                loss=0
                for j in range(b):
                    counts=Counter()
                    for w,x in zip(c,mult):
                        counts[w[j]]+=x
                    loss+=n-max(counts.values())
                check(2*loss>=(b-1)*(n-max(mult)))
                mixtures+=1
    # A rational check of the binary entropy margin at tau = 1/1000.
    # H(tau) <= tau*(1+log(1000)) < 8*tau.
    check(sum(Q(7**j,factorial(j)) for j in range(35))>1000)
    check(2*Q(149,1000)**2>Q(4,100)>Q(16,1000))
    print(f"Pilot groups: {cuts} interval swaps, {grids} masks, {coverage} covers, {mixtures} mixtures.")

def adjacency_checks():
    """Compare two exact power series for pi times the adjacent Gaussian distance.

    Conditional on J~Poisson(c) the squared noncentral chi radius has
    3+2J degrees of freedom. The probability of being smaller than
    the independent three-dimensional central radius is
    I_{1/2}(J+3/2,3/2). Its rational (times pi) successive decrements
    follow from the incomplete-beta recursion.
    """
    K=64
    @cache
    def series(k):
        return Q((-1)**k,2**k*factorial(k))
    G=[series(k)/(2*k+1) for k in range(K+1)]
    E=[2**k*series(k) for k in range(K+1)]
    def dot(u,v,k):
        return sum((u[i]*v[k-i] for i in range(k+1)),Q(0))
    half=[series(k) for k in range(K+1)]
    C=[dot(half,G,k) for k in range(K+1)]
    gap=Q(2,3)
    cumulative=Q(0)
    beta=[]
    coefs=[]
    for k in range(K+1):
        beta.append(2*cumulative/factorial(k))
        rhs=2*dot(G,G,k-1)+C[k]-(C[k-1] if k else 0)-E[k]
        check(dot(E,beta,k)==rhs,k)
        coefs.append(rhs)
        cumulative+=gap
        gap*=Q(k+3,2*k+5)
    check(coefs[:2]==[0,Q(4,3)])
    # In the exposed end-axis test, the shared-axis average is
    # (2*swap-I)/3. Triple degeneracy +1 and a single -3 before scaling.
    swap=lambda j:2*(j%2)+(j//2)
    B=[[2*int(i==swap(j))-int(i==j) for j in range(4)] for i in range(4)]
    check(sum(B[i][i] for i in range(4))==0)
    check(all(sum(B[i][k]*B[k][j] for k in range(4))==3*int(i==j)-2*B[i][j]
              for i,j in product(range(4),repeat=2)))
    check(Q(3*abs(1)+abs(-3),3*4)==Q(1,2))
    positions=0
    for q in range(1,8):
        d=4*q+3
        target=None
        for paired in product((False,True),repeat=q):
            weak={4*j+i for j,together in enumerate(paired) for i in (2,3 if together else 4)}
            pairs=sum(paired)
            check(len(weak)==2*q)
            check(sum(i+1 in weak for i in weak)==pairs)
            tab=[]
            for rev in (False,True):
                # Signed conditional capacities for lambda = 1/d.
                D=4*d
                strengths={i:(Q(1,d) if i in weak else Q(1,2)) for i in range(1,d-1)}
                straight={i:(1+(-x if rev else x))*D/2 for i,x in strengths.items()}
                vs,t=layered_chain(d,straight,set(strengths),D)
                edges={(x,y):Q(z,D) for (x,y),(z,_) in t.items() if not x[0]%2 and y[0]%2}
                check(sum(edges.values())==2*d-2)
                rows=[tuple(edges.get((x,y),0) for y in vs if y[0]%2) for x in vs if not x[0]%2]
                cols=list(zip(*rows))
                check(sum(k==2 for k in Counter(rows).values())+
                      sum(k==2 for k in Counter(cols).values())==0)
                if target is not None:
                    check(sorted(edges.values())==target)
                else:
                    target=sorted(edges.values())
                # Zero-strength pilot identifies precisely the paired middles as twins.
                for i in weak:
                    straight[i]=D//2
                vs,t=layered_chain(d,straight,set(strengths),D)
                rows=[tuple(t.get((x,y),(0,None))[0] for y in vs if y[0]%2)
                      for x in vs if not x[0]%2]
                cols=list(zip(*rows))
                check(sum(k==2 for k in Counter(rows).values())+
                      sum(k==2 for k in Counter(cols).values())==pairs)
                mass=[Q(1),Q(0)]
                for u in strengths.values():
                    p=(1+(-u if rev else u))/2
                    x,y=mass
                    mass=[x*p+y*(1-p),x*(1-p)+y*p]
                tab.append(mass[0])
                positions+=1
            check(tab[0]-tab[1]==Q(1,d**(2*q)*2**(2*q+1)))
    print(f"Spacing effect: {K+1} exact coefficients, {positions} capacity and pilot spectra.")

def spin_checks():
    """Exact block probabilities from the two spin laws and the tensor spectrum."""
    counts=entries=0
    for N in range(1,21):
        for r in (Q(0),Q(1,7),Q(1,2),Q(7,8)):
            a,b=(1+r)/2,(1-r)/2
            total=dimension=0
            powers=Counter()
            for k in range(N//2+1):
                j=N-2*k
                mult=comb(N,k)-(comb(N,k-1) if k else 0)
                check(mult*(N-k+1)==comb(N,k)*(j+1))
                dimension+=mult*(j+1)
                # The coordinate w/r along the Bloch axis is uniform on [-1,1].
                mass=Q(mult*(j+1),2**N)*(1-r*r)**k*sum(
                    comb(j,h)*r**h/(h+1) for h in range(0,j+1,2))
                direct=0
                for l in range(j+1):
                    powers[l+k]+=mult
                    target=a**l*b**(j-l)
                    direct+=mult*(a*b)**k*target
                    # In the preparation integral substitute t=a*u/(b+(a-b)*u).
                    # The rational integrand reduces to degree j. Test the change
                    # at a nonsymmetric point and integrate in the monomial basis.
                    u=Q(2,7)
                    D=b+(a-b)*u
                    t=a*u/D
                    check(t**l*(1-t)**(j-l)/(t/a+(1-t)/b)**(j+2)/D**2==
                          target*u**l*(1-u)**(j-l))
                    moment=sum(Q((-1)**h*comb(j-l,h),l+h+1) for h in range(j-l+1))
                    check((j+1)*comb(j,l)*target*moment==target)
                    entries+=1
                check(mass==direct)
                total+=mass
                counts+=1
            check(dimension==2**N and total==1)
            check(powers==Counter({i:comb(N,i) for i in range(N+1)}))
    print(f"Spin laws: {counts} block masses, {entries} preparation eigenvalues.")


def verify_interpolation(k):
    nodes = tuple(range(3, 4*k + 2, 2))
    m = 4*k + 5
    beta = tuple(c * Q(t*(t+1), m*(m+1))**k
                 for t, c in zip(nodes, interp(nodes, m)))
    bell = tuple(range(1, k + 1))
    at_zero = interp(bell, 0)
    N = 457
    diff = tuple(a-b for a, b in zip(interp(bell, Q(1, N)), at_zero))
    # Depolarizing interpolation is checked on a basis of all polynomials.
    for d in (3, 7, 24):
        points = (Q(0),) + tuple(Q(i, k*(d*d-1)) for i in bell)
        weights = interp(points, 1)
        for a in range(k + 1):
            check(sum(w * t**a for w, t in zip(weights, points)) == 1)
    for a in range(k):
        check(sum(w * t**a for w, t in zip(at_zero, bell)) == int(a == 0))
        check(sum(w * (t*N)**a for w, t in zip(diff, bell)) == int(a > 0))
        check(sum((-1)**(k-t)*comb(k-1, t-1)*t**a for t in bell) ==
              (factorial(a) if a == k-1 else 0))
    one = total = 0
    for j in range(1, k + 1):
        ps = tuple(permutations(range(j)))
        for s, t in product(ps, repeat=2):
            if not connected(s, t):
                continue
            total += 1
            c, x, y = moment(s, t, m)
            if c != 1:
                continue
            one += 1
            projected = Q(0)
            for i, weight in zip(nodes, beta):
                _, a, b = moment(s, t, i)
                projected += weight * (a - b)
            check(x - y == projected, j, s, t, x, y, projected)
    return total, one


def verify_signal(k):
    tables = []
    for rows in [(0, 0), (0, 2)]:
        table = [[Q(2, 32)]*4 for _ in range(4)]
        for col, row in enumerate(rows):
            for i, j in product(range(2), repeat=2):
                table[row+i][2*col+j] += Q((-1)**(i+j), 32)
        check(all(sum(q) == Q(1, 4) for q in table))
        check(all(sum(q) == Q(1, 4) for q in zip(*table)))
        tables.append(table)
    check(sorted(sum(tables[0], [])) == sorted(sum(tables[1], [])))

    def test(table):
        return sum(sum(x*x for x in r)*sum(x**(k-1) for x in r) for r in table)

    def e(s):
        return Q(3**s + 1 - 2*2**s, 32**s)

    check(test(tables[0]) - test(tables[1]) == 4*e(2)*e(k-1) > 0)


def main():
    import sys
    if sys.argv[1:]==["--label-certificate"]:
        import json
        print(json.dumps(label_certificate(),indent=2))
        return
    direct_eight()
    small_terminal_pair()
    verify_small()
    verify_time()
    multi_verify()
    verify_paths()
    regular_matrix_three()
    spectral_checks()
    capped_checks()
    bridge_checks()
    fixed_checks()
    rotated_inputs()
    column_checks()
    cycle_checks()
    swap_graph_checks()
    combined_checks()
    ring_checks()
    odd_cycle_adaptation()
    mixed_moments()
    formal_proxy()
    power_checks()
    fingerprint_tests()
    extra_record_checks()
    certificate_test()
    normalizer_test()
    central_power_checks()
    open_cycle_checks()
    insertion_moment_tests()
    resistance_checks()
    skeleton_checks()
    window_checks()
    conditional_layers()
    block_observations()
    reconstruction_checks()
    adjacency_checks()
    spin_checks()
    check(sys.argv[1:] in ([], ['--deep']), 'optional --deep or --label-certificate')
    flat_corrections(5)
    if sys.argv[1:]:
        flat_corrections(6)
    for m in (3, 5, 7, 9):
        verify_matrices(m)
    print("Signed matrices, Clifford and exterior coefficient identities passed for m = 3, 5, 7, 9.")
    count = sum(direct_moments(3, j, wedge) for j in (1, 2, 3) for wedge in (False, True))
    print("Independent direct density contractions:", count)
    for k in (3, 4, 5):
        total, one = verify_interpolation(k)
        print(f"k = {k}, connected permutation pairs = {total}, single cycle = {one}.")
    for k in range(3, 19):
        verify_signal(k)
    print("First-signal table, all k from 3 to 18.")
    for m in (3, 5, 7, 9, 11, 21):
        c, x, y = moment((1, 2, 0), (2, 0, 1), m)
        check(c == 1)
        print(f"Third cyclic moment m={m}, Clifford {x}, exterior {y}, fraction {(x-y)/(1-y)}.")


if __name__ == "__main__":
    main()
