"""Finite adversarial checks only. Run with Python 3.11+ and assertions enabled."""
from itertools import product
from math import factorial as fac

def gap(t, kind, j):
    if kind == '*':
        return 2 * fac(t + 4)
    assert 0 <= j <= t
    return fac(2*j + (3 if kind == 'a' else 4))

def start(t):
    return 2*fac(2*t + 10)

def spacing():
    # Work in exponent coordinates. Integers 2**start(t) need never be stored.
    tags = {fac(i) for i in range(1, 60)}
    seen = []
    count = 0
    for t in range(21):
        u = start(t)
        possible = {u}
        labels = [('*', 0)] + [(c, j) for c in 'ab' for j in range(t+1)]
        for kind, j in labels:
            d = gap(t, kind, j)
            assert 0 < d < fac(2*t+10) and (d in tags) == (kind != '*')
            possible.add(u + d)
        assert len(possible) == len(labels) + 1
        for v in possible:
            for x in seen:
                assert v - x not in tags
                count += 1
        seen.extend(possible)
    return count

def certificates():
    # Three letters, two copies of every word through length three.
    # A finite refutation time, or None for a valid transcript.
    words = [w for k in range(1,4) for w in product('012', repeat=k) for _ in range(2)]
    checked = 0
    for valid in product([0, 1, 5, 23, 40, None], repeat=3):
        def time(j,r):
            if valid[j] == r:
                return None
            return 1+((17*j + 19*r) % 97)
        requests = []
        for i,w in enumerate(words):
            times = [time(int(j), r) for j in w for r in range(i)]
            if None not in times:
                requests.append((max([i, len(w), *times]), i, w))
        requests.sort()
        for j,r in enumerate(valid):
            expected = {i for i,w in enumerate(words)
                        if str(j) in w and all(valid[int(k)] is None or i <= valid[int(k)] for k in w)}
            actual = {i for _,i,w in requests if str(j) in w}
            assert actual == expected
            if r is not None:
                assert all(i <= r for i in actual)
                cutoff = max([stage for stage,i,w in requests if i <= r and str(j) in w] or [-1])
                assert not any(str(j) in w for stage,_,w in requests if stage > cutoff)
            checked += 1
    return checked

def compose(f,g):
    return tuple((g[q][0], v | g[q][1]) for q,v in f)

def power(f,k):
    acc = tuple((q,1<<q) for q in range(len(f)))
    while k:
        if k & 1:
            acc = compose(acc,f)
        f = compose(f,f)
        k //= 2
    return acc

def block(z,o,t,d):
    assert d < start(t+1)-start(t)
    return compose(compose(o,power(z,d-1)),compose(o,power(z,start(t+1)-start(t)-d-1)))

def summaries():
    checks = 0
    for a,b in product(product(range(3),repeat=3),repeat=2):
        def step(f):
            return tuple((f[q],(1<<q)|(1<<f[q])) for q in range(3))
        z,o = step(a),step(b)
        powers = {}
        h = 0
        while power(z,h) not in powers:
            powers[power(z,h)] = h
            h += 1
        H = powers[power(z,h)]
        p = h-H
        for t in (3,8):
            assert gap(t,'*',0)%p == 0 and start(t)%p == start(t+1)%p == 0
            neutral = block(z,o,t,gap(t,'*',0))
            for c,j in (('a',0),('b',1),('a',t)):
                d = gap(t,c,j)
                if d%p == 0 and d-1 >= H:
                    assert block(z,o,t,d) == neutral
                    checks += 1
            # Deliberately test the second-run residue on a short artificial gap.
            assert block(z,o,t,1) == block(z,o,t+1,1)
            checks += 1
    return checks

def graph():
    from collections import deque
    # All complete 3-state binary machines. Independently search for forcing
    # words of length at most n^2 for entry and edge traversal.
    checks = 0
    for trans in product(product(range(3),repeat=2),repeat=3):
        reach = []
        for start_state in range(3):
            s = {start_state}
            for _ in range(3):
                s |= {z for q in s for z in trans[q]}
            reach.append(s)
        bottoms = {q for q in range(3) if all(reach[r]==reach[q] for r in reach[q])}
        assert bottoms
        def force(s, edge=None):
            todo = deque([(frozenset(s),())])
            seen = set()
            while todo:
                states,w = todo.popleft()
                if not states:
                    return w
                if states in seen:
                    continue
                seen.add(states)
                for k in range(2):
                    images = {trans[q][k] for q in states if (q,k)!=edge}
                    if edge is None:
                        images -= bottoms
                    todo.append((frozenset(images),w+(k,)))
            raise AssertionError('no forcing word')
        w = force(set(range(3))-bottoms)
        assert len(w) <= 9
        for q in range(3):
            for k in w:
                q = trans[q][k]
            assert q in bottoms
        for q in bottoms:
            for k in range(2):
                w = force(reach[q],(q,k))
                assert len(w) <= 9
                for r in reach[q]:
                    visited = False
                    for a in w:
                        visited |= (r,a)==(q,k)
                        r = trans[r][a]
                    assert visited
                checks += 1
    return checks

def delayed_exclusion():
    # The actual suffix uses only 0. Certification that 1 disappears may lag.
    # Compare the online negative answer with independent periodic simulation.
    count = 0
    for trans in product(product(range(3),repeat=2),repeat=3):
        for prefix in ((),(1,),(0,1,1,0,1)):
            for lag in (0,1,7):
                for target in range(3):
                    q = 0
                    actual = q == target
                    for letter in prefix+(0,)*3:
                        q = trans[q][letter]
                        actual |= q == target
                    q = 0
                    answer = None
                    for t in range(len(prefix)+lag+5):
                        if q == target:
                            answer = True
                            break
                        alphabet = (0,1) if t < len(prefix)+lag else (0,)
                        reachable = {q}
                        for _ in range(3):
                            reachable |= {trans[p][k] for p in reachable for k in alphabet}
                        if target not in reachable:
                            answer = False
                            break
                        q = trans[q][prefix[t] if t < len(prefix) else 0]
                    assert answer == actual
                    count += 1
    return count

def recurrence():
    f = [2*(2**(i//2)) if i%2==0 else 2*(3**(i//2))+1 for i in range(210)]
    assert all(f[i+6]-6*f[i+4]+11*f[i+2]-6*f[i]==0 for i in range(len(f)-6))
    return len(f)-6

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    for test in (spacing, certificates, summaries, graph, delayed_exclusion, recurrence):
        print(test.__name__,test())
