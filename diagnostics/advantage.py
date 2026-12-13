"""An exact six-lab calculation, using only the Python standard library.

The final coordinate of a ray is the number of requested bits. The
first fifteen are edge inventories in lexicographic order. All incidence
tests, gcd reductions, support comparisons and evaluations use integers.
No floating point geometry, LP tolerances or solver certificates.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd


T = range(3)
H = range(3,6)
EDGES = tuple(combinations(range(6),2))
DIM = len(EDGES)+1


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def dot(a,b):
    require(len(a)==len(b),"dimension")
    return sum(c*x for c,x in zip(a,b))


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b


def axes():
    return [tuple(int(i==j) for j in range(DIM)) for i in range(DIM)]


def ordinary():
    rows = []
    # The three two-block terminal splits and the one three-block split.
    for t in ((0,0,1),(0,1,0),(0,1,1),(0,1,2)):
        d = max(t)
        for h in product(range(1+d),repeat=3):
            part = t+h
            rows.append(tuple(int(part[i]!=part[j]) for i,j in EDGES)+(-d,))
    return sorted(rows,key=lambda x:(x[-1],sum(x)))


def cover_and_gadget():
    """Each point is in two cover sets, and a matched edge is in none."""
    for match in permutations(H):
        sets = [{i} for i in T]+[{i}|(set(H)-{match[i]}) for i in T]
        require(all(sum(i in a for a in sets)==2 for i in range(6)),"double cover")
        f = tuple(2-sum(set(e)<=a for a in sets) for e in EDGES)
        g = tuple(1 if i in H else 2 if j in H and match[i]!=j else 0 for i,j in EDGES)
        require(f==tuple(1+int(j in T or i in T and match[i]==j) for i,j in EDGES),
                "matching surcharge")
        yield f+(-4,),g+(4,)


def trees():
    """All inclusion-minimal trees spanning T, helpers may be omitted."""
    result = set()
    for size in range(2,6):
        for chosen in combinations(range(len(EDGES)),size):
            graph = [set() for _ in range(6)]
            for j in chosen:
                x,y = EDGES[j]
                graph[x].add(y)
                graph[y].add(x)
            used = {i for i in range(6) if graph[i]}
            if not set(T)<=used or any(len(graph[i])==1 for i in H) or len(used)!=size+1:
                continue
            seen = {0}
            for _ in range(size):
                seen |= set().union(*(graph[i] for i in seen))
            if used==seen:
                result.add(tuple(int(i in chosen) for i in range(len(EDGES)))+(1,))
    return result


def extreme_rays(rows):
    """Homogenized double description starting with the nonnegative orthant.

    Each entry stores a primitive ray and a bit set of its tight rows.
    The face of two rays is defined by the common tight rows. It is
    two-dimensional iff no third ray satisfies all those equalities.
    """
    active = [(ray,(1<<DIM)-1-(1<<i)) for i,ray in enumerate(axes())]
    counts = []
    for step,row in enumerate(rows):
        index = DIM+step
        ties = [0]*index
        positive,negative,on = [],[],[]
        for i,(r,m) in enumerate(active):
            value = dot(row,r)
            if value:
                (positive if value>0 else negative).append((value,r,m))
            else:
                on.append((r,m|(1<<index)))
            for j in bits(m):
                ties[j] |= 1<<i
        new = on+[(r,m) for _,r,m in positive]
        for v,r,m in positive:
            for d,s,u in negative:
                common = m&u
                # Fewer than DIM-2 tight rows cannot define a two-face.
                if common.bit_count()<DIM-2:
                    continue
                sup = (1<<len(active))-1
                for j in bits(common):
                    sup &= ties[j]
                    if sup.bit_count()==2:
                        break
                if sup.bit_count()!=2:
                    continue
                z = [v*y-d*x for x,y in zip(r,s)]
                factor = gcd(*z)
                require(factor>0,"new ray")
                new.append((tuple(x//factor for x in z),common|(1<<index)))
        active = new
        counts.append(len(active))
        require(len(set(r for r,m in active))==len(active),"duplicate ray")
    all_rows = axes()+rows
    for r,m in active:
        evaluations = [dot(row,r) for row in all_rows]
        require(min(evaluations)>=0 and gcd(*r)==1,"primitive feasible ray")
        require(m==sum(1<<j for j,t in enumerate(evaluations) if t==0),"tight row index")
    return [r for r,m in active],counts


def descent(generators,rows):
    """Certify a finite descent on faces; no sampling of inventories.

    For a selected pivot, every positive row contains, in its positive
    support on this face, the positive support of a child row of height
    one at the pivot. This forces the maximal step to be integral.
    """
    heights = [[dot(row,r) for r in generators] for row in rows]
    require(all(min(a)>=0 for a in heights),"negative height")
    support = [sum(1<<i for i,x in enumerate(a) if x) for a in heights]
    tall = [sum(1<<i for i,x in enumerate(a) if x>1) for a in heights]
    slack = sum(1<<i for i,r in enumerate(generators) if not r[-1])
    checked = set()
    decisions = Counter()

    def verify(face,depth):
        if face in checked:
            return
        if not face & ~slack:
            # Only coordinate axes. Every integral point is their integer sum.
            checked.add(face)
            return
        # Find inclusion-minimal nonempty positive supports for faster pivot
        # selection. Correctness is checked below for every defining row.
        uniq = {}
        for j,h in enumerate(support):
            if h&face:
                uniq.setdefault(h&face,j)
        small = {}
        for s in sorted(uniq,key=int.bit_count):
            if not any(t&s==t for t in small):
                small[s] = uniq[s]
        candidates = face
        for j in small.values():
            candidates &= ~tall[j]
        require(candidates!=0,"no possible unit pivot")
        i = min(bits(candidates),key=lambda j:(sum((s>>j)&1 for s in small),j))
        children = [(s,j) for s,j in small.items() if s>>i&1]
        require(children and all(heights[j][i]==1 and s==face&support[j]
                                 for s,j in children),"pivot height")
        for h in support:
            if h>>i&1:
                require(any(s&h==s for s,j in children),"unprotected tight row")
        for s,j in children:
            child = face & ~s
            require(child!=face,"nondecreasing face")
            verify(child,depth+1)
        decisions[depth] += 1
        checked.add(face)

    verify((1<<len(generators))-1,0)
    return dict(verified_faces=len(checked),decisions=sum(decisions.values()),
                max_decision_depth=max(decisions))


def polyhedral():
    basic = ordinary()
    covers,exceptions = map(list,zip(*cover_and_gadget()))
    require(len(set(basic))==51 and len(set(covers))==6,"constraint counts")
    slack = set(axes()[:-1])
    tree = trees()
    require(len(tree)==204,"tree enumeration")
    rational,steps = extreme_rays(basic)
    require(set(rational)==slack|tree|set(exceptions),"ordinary classification")
    classical = basic+covers
    r,counts = extreme_rays(classical)
    require(set(r)==slack|tree,"classical classification")
    all_rows = axes()+classical
    # Eliminate a violated row with the corresponding four-bit gadget.
    tests = 0
    for f,g in zip(covers,exceptions):
        require(dot(f,g)==-1,"unit deficit")
        for x in rational:
            residual = tuple(v+dot(f,x)*z for v,z in zip(x,g))
            for h in all_rows:
                require(dot(h,residual)>=0,"gadget subtraction")
                tests += 1
    # Keep a canonical order. Slack axes first, then the active positive-rate rays.
    proof = descent(axes()[:-1]+[x for x in r if x[-1]],all_rows)
    return {"rays":[len(slack),len(tree),len(exceptions)],
            "peak_ordinary":max(steps),"peak_refined":max(counts),
            "inequalities":[len(basic),len(classical)],
            "residual_tests":tests,"descent":proof}

def circuit():
    # The numerator of a label amplitude is an integer over 8.
    amplitudes = Counter()
    for x in product(range(2),repeat=3):
        for a in product(range(2),repeat=3):
            z = tuple(2*a[j]+(x[j-1]^x[j]) for j in T)
            amplitudes[z] += (-1)**sum(a[j]*x[j-1] for j in T)
    require(len(amplitudes)==32 and sum(v*v for v in amplitudes.values())==64,"unit norm")
    decoded = Counter()
    labels = []
    for z in product(range(4),repeat=3):
        a,b = [x>>1 for x in z],[x&1 for x in z]
        sgn = (-1)**(a[1]*b[0]+a[2]*(b[0]+b[1]))
        expect = 0 if z[0]^z[1]^z[2] else 2*sgn
        require(amplitudes[z]==expect,"Bell-basis interference")
        if expect:
            keys = []
            for j in T:
                local = {i:z[i] for i in T if i!=j}
                local[j] = local[(j+1)%3]^local[(j+2)%3]
                keys.append(4*local[0]+local[1])
            decoded[tuple(keys)] += sgn*amplitudes[z]
            labels.append(z)
    require(decoded==Counter({(j,j,j):2 for j in range(16)}),"phase correction")
    # Exhaust every pad string for every occurring triple. Bit-packing
    # a ciphertext as a base-4 word makes a compact uniformity test.
    channels = [(i,j) for i in T for j in T if i!=j]
    checked = 0
    for z in labels:
        observed = set()
        for pads in range(1<<12):
            encrypted = 0
            views = [dict() for _ in T]
            for k,(i,j) in enumerate(channels):
                pad = (pads>>(2*k))&3
                c = pad^z[i]
                encrypted += c<<(2*k)
                views[j][i] = c^pad
            observed.add(encrypted)
            for j,v in enumerate(views):
                v[j] = v[(j+1)%3]^v[(j+2)%3]
                require(tuple(v[k] for k in T)==z,"receiver map")
            checked += 1
        require(len(observed)==4096,"perfect transcript independence")
    return {"nonzero":len(labels),"positive":sum(x>0 for x in amplitudes.values()),
            "negative":sum(x<0 for x in amplitudes.values()),
            "basis_triples":64,"joint_cases":checked}


def gate_cost(n,t,b):
    # n incidence units on each outward link, t on each helper
    # triangle link. b gives the three inter-port ebit counts.
    B = tuple(min(x,n+t) for x in b)
    return min(4*n,3*n+2*t,2*n+t+min(B),sum(B),2*(sum(B)-max(B)))//2


def route(n,t,b,k):
    """Emit the number of coherent four-bit units, then route each
    remaining tree on explicit port subgraphs. Verify every edge."""
    B = [min(x,n+t) for x in b]
    a = max(0,4*k-6*n-3*t)
    c,h,r = n-2*a,t-a,k-4*a
    spare = [x-3*a for x in B]
    require(min(c,h,r,*spare)>=0,"coherent allocation")
    low = max(0,2*r-2*c-h)
    x = [low]*3
    for i in T:
        x[i] += min(2*r-sum(x),min(r,spare[i])-x[i])
    require(sum(x)==2*r and min(x)>=low,"side assignment")
    # Inter-port edge i joins the two clusters other than i.
    # A tree skips exactly one such edge.
    paths = [tuple(j for j in T if j!=i) for i in T for _ in range(r-x[i])]
    require(len(paths)==r,"routing deficit")
    trees = [set() for _ in paths]
    def port(j,i):
        return 3+2*j+int(i==(j+2)%3)
    allowed = Counter()
    for i in T:
        u,v = (i+1)%3,(i+2)%3
        pair = tuple(sorted((port(u,i),port(v,i))))
        allowed[pair] = spare[i]
        for j,path in enumerate(paths):
            if i in path:
                trees[j].add(pair)
    for j in T:
        v,w = (j+1)%3,(j+2)%3
        a1,a2 = port(j,v),port(j,w)
        allowed[j,a1] = allowed[j,a2] = c
        allowed[a1,a2] = h
        hub = [p for p,used in enumerate(paths) if j not in used]
        extra = {v:max(0,x[v]-c),w:max(0,x[w]-c)}
        picks = {i:set() for i in (v,w)}
        for i in (v,w):
            leaves = [p for p,used in enumerate(paths) if i in used and j in used]
            ids = (hub+leaves)[:extra[i]]
            picks[i].update(ids)
            hub = [p for p in hub if p not in picks[i]]
            require(len(ids)==extra[i],"rerouting deficit")
        for idx,path in enumerate(paths):
            for i,opposite in ((v,w),(w,v)):
                if i not in path:
                    continue
                if idx in picks[i]:
                    trees[idx].add((a1,a2))
                    trees[idx].add((j,port(j,opposite)))
                else:
                    trees[idx].add((j,port(j,i)))
    load = Counter()
    for tree in trees:
        vertices = {v for e in tree for v in e}
        seen = {0}
        for _ in tree:
            for e in tree:
                if set(e)&seen:
                    seen.update(e)
        require(len(vertices)==len(tree)+1 and set(T)<=seen==vertices,"constructed tree")
        load.update(tree)
    require(all(v<=allowed[e] for e,v in load.items()),"excess inventory")
    return a


def split_tests():
    from itertools import combinations_with_replacement
    # Edge classes for an independent calculation over all partitions.
    units = [(i,3+2*i+j,0) for i in T for j in (0,1)]
    units += [(3+2*i,4+2*i,1) for i in T]
    units += [(3+2*((i+1)%3)+1,3+2*((i+2)%3),2+i) for i in T]
    forms = set()
    for base in ((0,0,1),(0,1,0),(0,1,1),(0,1,2)):
        d = max(base)
        for word in product(range(1+d),repeat=6):
            labels = base+word
            capacity = [0]*5
            for i,j,c in units:
                capacity[c] += (labels[i]!=labels[j])
            forms.add((tuple(capacity),d))
    tested = mixed = constructions = 0
    for n in range(1,6):
        for t in range(6):
            for b in combinations_with_replacement(range(n+t+1),3):
                value = gate_cost(n,t,b)
                bound = min(dot(v,(n,t,*b))//d for v,d in forms)
                require(value==bound,"split cut bound")
                extra = route(n,t,b,value)
                constructions += value-4*extra
                mixed += int(extra>0)
                tested += 1
    # Unequal budgets outside the grid. The first budget alone is reduced.
    # This suggested adversarial case tests both truncation and the transition.
    sensitive = []
    for amount in (9,8):
        b = (amount,10,40)
        actual = gate_cost(7,3,b)
        require(actual==min(dot(v,(7,3,*b))//d for v,d in forms),"asymmetric cut")
        units_used = route(7,3,b,actual)
        key = min(14,(6*7+3*3+min(b))//4,(3*7+2*3)//2)
        sensitive.append([actual,key,units_used])
    require(sensitive==[[13,13,1],[12,13,0]],"asymmetric thresholds")
    # Exact per-copy values at n=8 full copies, including the two transitions.
    grid = []
    for amount in (0,4,8,12,16,18,20,22,24):
        c = min(32,(15*8+amount)//4)
        g = gate_cost(16,8,[amount]*3)
        route(16,8,[amount]*3,g)
        grid.append([str(Fraction(v,8)) for v in (amount,c,g)])
    return {"inventories":tested,"using_coherent_units":mixed,"trees":constructions,
            "asymmetric":sensitive,"partition_forms":len(forms),"grid":grid}


def run():
    return {"algebra":polyhedral(),"protocol":circuit(),"split":split_tests()}


if __name__=="__main__":
    print(run())
