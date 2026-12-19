"""Finite stress tests of the block argument and of the perturbation nB^n+n.

Willy Nilsson directed the research. Mathematical work and code by ChatGPT.
The examples below do not test a noncomputable threshold or a jump.
"""
from itertools import product
from random import Random
import json


def ensure(ok, data):
    if not ok:
        raise ArithmeticError(data)


def cluster_cases():
    # Blocks [0,8), [8,16), ... . The low magnitude at each gap is
    # at most 6*5*u*B^u + 17, below B^(2u) already for u=8.
    rng = Random(2319)
    cases = 0
    cancellations = 0
    for B in (2, 3, 5):
        val = [n*B**n for n in range(512)]
        def sign(x):
            return (x > 0) - (x < 0)

        for k in range(1800):
            terms = [(rng.randint(-5, 5), rng.randrange(512)) for _ in range(6)]
            if k % 2:
                # A higher cluster with exact cancellation. It is safe to
                # use larger coefficients here since the lower inputs end
                # well before the first occupied high block.
                t = rng.randrange(280, 505)
                terms = [(1,t+2),(-2*B,t+1),(B*B,t)] + [(c,n % 100) for c,n in terms[3:]]
            c = rng.randint(-17, 17)
            total = c + sum(a*val[n] for a,n in terms)
            blocks = {0:c}
            for a,n in terms:
                block = max(0, n.bit_length()-3)
                blocks[block] = blocks.get(block, 0) + a*val[n]
            prev = -2
            sums = []
            for block in sorted(blocks):
                if prev + 1 != block:
                    sums.append(0)
                sums[-1] += blocks[block]
                prev = block
            cancellations += int(len(sums)>1 and sums[-1] == 0)
            answer = next((sign(x) for x in reversed(sums) if x),0)
            ensure(sign(total) == answer,(B,terms))
            cases += 1
    return cases,cancellations


def suffix_cases():
    # On a periodic tail the exact infinitely recurring states are computable
    # from the first repeated (absolute phase, state) pair. Recover them a
    # second way by synchronizing starts against representatives.
    rng = Random(8171)
    count = 0
    for size in range(1,7):
        for period in range(1,9):
            jump = [[rng.randrange(size) for _ in range(size)] for _ in range(period)]
            def run(i, q):
                seen = {}
                history = []
                while (i % period,q) not in seen:
                    seen[i % period,q] = len(history)
                    history.append(q)
                    q = jump[i % period][q]
                    i += 1
                return frozenset(history[seen[i % period,q]:])
            # At a common time, partition every state by its eventual image.
            def image(i,q,end):
                for j in range(i,end):
                    q = jump[j % period][q]
                return q
            end = period*(2*size+4)
            classes = {}
            for i,q in product(range(period+1),range(size)):
                key = image(i,q,end)
                if key not in classes:
                    classes[key]=run(i,q)
                ensure(classes[key]==run(i,q),(i,q))
                count += 1
            ensure(len(classes)<=size,"representatives")
    return count


def drift_cases():
    pairs = triples = 0
    for B in range(2,12):
        u = [n*B**n+n for n in range(82)]
        for n in range(1,80):
            x = u[n]
            for j in range(1,82):
                ensure((B*x < u[j] <= 2*B*x) == (j==n+1),(B,n,j))
                pairs += 1
            y,z = u[n+1:n+3]
            recovered,r = divmod(z-2*B*y+B*B*x+2*(B-1),(B-1)**2)
            power = y-(recovered+1)-B*(x-recovered)
            ensure(r==0 and recovered==n and power==B**(n+1),(B,n))
            triples += 1
    return pairs,triples


def logic_cases():
    # Eliminate a point either next to a named block or at a distant block.
    # A distant atom disappears only with its correct Boolean polarity.
    cases = 0
    rng = Random(2334)
    for _ in range(60):
        blocks = [range(rng.randrange(1,6)) for j in range(9)]
        pts = [(j,a) for j in range(9) for a in blocks[j]]
        def loc(x,y):
            return abs(x[0]-y[0])<=1 and (x[1]-2*y[1]+x[0])%3==0
        for y,z in (rng.sample(pts,2) for _ in range(20)):
            for positive in (True,False):
                raw = any(x[0]<z[0] and loc(x,y)==positive and not loc(x,z) for x in pts)
                found = False
                for j in range(z[0]):
                    near_y, near_z = abs(j-y[0])<=1, abs(j-z[0])<=1
                    if not near_y and positive:
                        continue
                    if not (near_y or near_z):
                        found = True
                    elif any((not near_y or loc((j,a),y)==positive) and
                             (not near_z or not loc((j,a),z)) for a in blocks[j]):
                        found = True
                ensure(raw==found,(y,z,positive))
                cases += 1
    return cases


def block_checks():
    c,z=cluster_cases()
    p,t=drift_cases()
    return dict(block_comparisons=c,vanishing_leading_runs=z,
                simultaneous_projection=logic_cases(),suffix_starts=suffix_cases(),
                drift_pairs=p,recovered_drift_triples=t)


if __name__=="__main__":
    print(json.dumps(block_checks(),sort_keys=True))
