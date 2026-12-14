"""Finite rational checks for limit.tex. Run with Python 3.11+.

The group calculation uses two-site matrix units in a product baseline.
No numerical Haar quadrature or floating point eigenvectors are used.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product, permutations
from math import comb, factorial, prod


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def falling(n, k):
    return comb(n,k)*factorial(k)


def merge_word_size(perm):
    seen = set()
    length = 0
    for i in range(len(perm)):
        if i not in seen:
            seen.add(i)
            j = perm[i]
            while j != i:
                seen.add(j)
                length += 1
                j = perm[j]
    return length


@cache
def paired(word, down_up, up_down):
    """Wick recursion. A down-up pair and an up-down pair need not agree."""
    if not word:
        return Q(1)
    return sum((down_up if word[0] == 0 else up_down)
               *paired(word[1:j]+word[j+1:],down_up,up_down)
               for j in range(1,len(word)) if word[j] != word[0])


def ladder(word, mean):
    """Exact thermal trace of a word in b (0) and b* (1) by number basis.

    Balanced paths visit each edge equally often up and down, cancelling
    all square roots. The trace of the resulting polynomial in k follows
    from finite differences and E[binom(k,j)] = mean**j.
    """
    if 2*sum(word) != len(word):
        return Q(0)
    values = []
    for initial in range(len(word)//2+1):
        k, weight = initial, 1
        for bit in reversed(word):
            if bit:
                k += 1
            else:
                weight *= k
                k -= 1
        check(weight >= 0 and k == initial)
        values.append(weight)
    result, j = Q(0), 0
    while values:
        result += values[0]*mean**j
        j += 1
        values = [b-a for a,b in zip(values,values[1:])]
    return result


def test_ladder():
    cases = 0
    for lam in (Q(1,5), Q(1,2), Q(7,8)):
        mean = lam/(1-lam)
        for h in range(11):
            for word in product(range(2),repeat=h):
                check(ladder(word,mean) == paired(word,mean+1,mean))
                cases += 1
        check(ladder((0,1),mean)-ladder((1,0),mean) == 1)
    print(f"Thermal trace: {cases} ordered words agree with independent number-basis evaluation.")


def regular_moment(word,p):
    """All overlap patterns of transpositions with side E_01 or E_10
    on each of the two sites. Enumerate ordered slots and divide by two
    per cycle. Each pattern on v slots has (m)_v embeddings.
    """
    q = 1-p
    table = Counter()
    def recurse(depth,perm,first,last):
        v = len(perm)
        if depth == len(word):
            if first != last:
                return
            length = merge_word_size(perm)
            # K normalized by sqrt(m*(m-1)/2). Take m=L -> infinity.
            check(v-len(word)-length <= 0)
            table[v,length] += p**first.count(0)*q**first.count(1)
            return
        op = word[depth]
        for a in range(v+1):
            for b in range(max(v,a+1)+1):
                if a==b:
                    continue
                new = max(v,a+1,b+1)
                g = list(perm)+list(range(v,new))
                g[a],g[b] = g[b],g[a]
                f = first + [op]*(new-v)
                z = last + [op]*(new-v)
                if z[a] != op or z[b] != op:
                    continue
                z[a],z[b] = 1-op,1-op
                if sum(x!=y for x,y in zip(f,z)) <= 2*(len(word)-depth-1):
                    recurse(depth+1,g,f,z)
    recurse(0,[],[],[])
    return table


def direct_moment(word,p,m,L):
    """Act on every side bit string and track the permutation of C slots."""
    n = comb(m,2)
    result = Q(0)
    for bits in product(range(2),repeat=m):
        terms = {(bits,tuple(range(m))):1}
        for s in reversed(word):
            future = Counter()
            for (a,perm),mult in terms.items():
                for j in range(m):
                    for k in range(j):
                        if a[k] == a[j] == 1-s:
                            b = list(a)
                            b[k],b[j] = s,s
                            u = list(perm)
                            u[j],u[k] = u[k],u[j]
                            future[tuple(b),tuple(u)] += mult
            terms = future
        for (z,perm),mult in terms.items():
            if z == bits:
                result += mult*p**bits.count(0)*(1-p)**bits.count(1)/L**merge_word_size(perm)
    return result/n**(len(word)//2)


def test_patterns():
    count = finite = 0
    for h in [2,4,6]:
        for word in product(range(2),repeat=h):
            p = Q(2,3)
            x = regular_moment(word,p)
            limit = sum(v for (j,k),v in x.items() if j-h-k==0)*Q(2**(h//2),2**h)
            check(limit == paired(word,p*p,(1-p)**2),word,x)
            count += 1
            for m,L in [(3,2),(5,3),(5,8)]:
                raw = sum(v*falling(m,j)/L**k for (j,k),v in x.items())/2**h
                check(raw/comb(m,2)**(h//2)==direct_moment(word,p,m,L),word,m,L)
                finite += 1
    print(f"Group test: {count} noncommuting moment limits, {finite} full finite bit-string comparisons.")


def test_phase():
    # A primitive 2r-th phase. Summing over uniform labels kills every
    # nonconstant charge of magnitude < r. Phase difference is pi/r.
    cases = 0
    for r in range(2,11):
        for j in range(1,r+1):
            for charge in range(-j,j+1):
                out = []
                for hypothesis in (0,1):
                    counts = Counter((charge*(hypothesis+2*k))%(2*r) for k in range(r))
                    support = sorted(counts)
                    if len(support)>1:
                        # Verify the full regular polygon with equal multiplicities.
                        step = 2*r//len(support)
                        check(support == list(range(support[0],2*r,step)))
                        check(len(set(counts.values()))==1)
                        out.append(0)
                    else:
                        check(support[0] in (0,r))
                        out.append(r if support[0]==0 else -r)
                check((out[0]!=out[1]) == (abs(charge)==r))
                cases += 1
    anchors = [(1,Q(1),Q(0)),(2,Q(0),Q(1)),(3,Q(-1,3),Q(-2,3))]
    rows = [tuple(sum(a**j*x[k] for a,*x in anchors) for k in range(2)) for j in (1,2,3)]
    check(rows==[(0,0),(-2,-2),(-8,-10)])
    check(rows[1][0]*rows[2][1]-rows[1][1]*rows[2][0]==4)
    print(f"Phase example: {cases} polygon sums and anchor determinant 4.")


def test_units():
    """Conjugate every thermal basis by a rational Householder reflection."""
    def mm(a,b):
        return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
    def outer(u,v):
        return [[x*y for y in v] for x in u]
    def trace(a):
        return sum(a[i][i] for i in range(len(a)))
    def scale(a,s):
        return [[s*x for x in row] for row in a]
    count = 0
    for lam in [Q(1,4),Q(1,2),Q(3,4)]:
        for d in range(2,8):
            p = [lam**k*(1-lam)/(1-lam**d) for k in range(d)]
            w = list(range(1,d+1))
            norm = sum(x*x for x in w)
            V = [[(i==j)-Q(2*x*y,norm) for j,y in enumerate(w)] for i,x in enumerate(w)]
            # V is real symmetric and orthogonal, so V diag(p) V has the
            # following expression using V's rows as the new basis vectors.
            B = mm(V,[scale([row],p[i])[0] for i,row in enumerate(V)])
            check(trace(B)==1)
            U = [outer(V[0],row) for row in V]
            for k,l in product(range(d),repeat=2):
                check(mm(U[l],B) == scale(mm(B,U[l]),lam**l))
                prepared = scale(mm(mm(list(zip(*U[k])),B),U[l]),1/p[0])
                unit = mm(list(zip(*U[k])),U[l])
                check(prepared == outer(V[k],V[l]))
                check(trace(prepared) == (k==l))
                check(prepared == scale(mm(unit,B),1/p[l]))
                check((prepared == scale(mm(unit,B),1/p[k])) == (k==l))
                count += 1
    print(f"Reverse channel: {count} rotated matrix units and off-diagonal orientation controls.")


if __name__ == '__main__':
    test_ladder()
    test_patterns()
    test_phase()
    test_units()
