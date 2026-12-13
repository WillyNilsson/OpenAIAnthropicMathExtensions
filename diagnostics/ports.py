"""Exact selectable-pair tests. One use chooses a single pair from its port set."""
from itertools import combinations
from diagnostics.relay import margins, partitions, trees


def profiles(n, ports):
    for p in partitions(n):
        crossing = groups = 0
        internal = [0] * (1 + max(p))
        for i, support in enumerate(ports):
            labels = {p[j] for j in support if j < n}
            if n in support:
                groups |= 1 << i
                if len(labels) == 1:
                    internal[labels.pop()] |= 1 << i
            elif len(labels) > 1:
                crossing |= 1 << i
        yield crossing, groups, internal


def event_masks(n, ports):
    # For each labelled tree assign distinct physical resources to its
    # edges via exhaustive backtracking over possible representatives.
    choices = {pair: [1 << i for i, s in enumerate(ports) if set(pair) <= s]
               for pair in combinations(range(n + 1), 2)}
    result = set()
    for size in (n, n + 1):
        for tree in trees(size):
            ways = {0}
            for pair in tree:
                ways = {a | b for a in ways for b in choices[pair] if not a & b}
            result.update((used, size - n) for used in ways)
    return sorted(result)


def check(n, sizes):
    ports = [set(t) for d in sizes for t in combinations(range(n + 1), d)]
    profiles_all = list(profiles(n, ports))
    moves = event_masks(n, ports)
    stride = 1 + len(ports) // (n - 1)
    dp = []
    feasible, nonempty = 0, 0
    for state in range(1 << len(ports)):
        outcomes = 1
        for need, use in moves:
            if state & need == need:
                outcomes |= dp[state ^ need] << (stride + use)
        dp.append(outcomes)
        data = [(len(blocks) - 1, (cross & state).bit_count(),
                 sorted([(b & state).bit_count() for b in blocks],reverse=True))
                for cross, _, blocks in profiles_all]
        y = (profiles_all[0][1] & state).bit_count()
        kmax = min((x + y - weights[0]) // r for r, x, weights in data if r)
        predicted = 0
        for k in range(kmax + 1):
            lo, hi = margins(data,y,k)
            if hi < lo:
                raise AssertionError(("empty interval", state, n, k))
            predicted |= sum(1 << (stride * k + p) for p in range(lo, hi + 1))
        if outcomes != predicted:
            raise AssertionError((state, sizes, n, bin(outcomes), bin(predicted)))
        feasible += outcomes.bit_count() - 1
        nonempty += outcomes > 1
    return {"terminals": n, "port_set_sizes": list(sizes), "instances": len(dp),
            "connected": nonempty, "positive_instance_k_p_triples": feasible}


def repeated():
    """Independent check with zero, one or two copies per pair and triple.
    Use bit masks for port sets, mixed radix for inventories and a
    separate connectivity search for the realizable single-tree moves.
    """
    from itertools import combinations_with_replacement, product
    labels = [u for u in range(1,16) if u.bit_count() in (2,3)]
    def is_move(indices, vertices):
        available = [[pair for pair in labels if pair.bit_count()==2 and
                      pair & vertices == pair and pair & labels[i] == pair] for i in indices]
        for edges in product(*available):
            reached = 1
            for _ in edges:
                for edge in edges:
                    if reached & edge:
                        reached |= edge
            if reached == vertices:
                return True
        return False

    stride = 11
    moves = []
    for helper in (0,1):
        for ix in combinations_with_replacement(range(len(labels)),2+helper):
            if ix.count(ix[0]) > 2 or not is_move(ix,15 if helper else 7):
                continue
            mask = sum((1 << (2*i+ix.count(i)-1)) for i in set(ix))
            moves.append((mask,sum(3**i for i in ix),stride+helper))

    # Blocks in each partition are nonempty disjoint bit sets.
    partitions3 = ((7,), (1,6), (2,5), (3,4), (1,2,4))
    constraints = []
    for Q in partitions3:
        for mark in range(1 << len(Q)):
            outside = []
            for i,t in enumerate(labels):
                blocks = [B for j,B in enumerate(Q) if t & 8 == 0 or (mark >> j)&1]
                if not any((t&7) & B == (t&7) for B in blocks):
                    outside.append(i)
            r,s = len(Q),mark.bit_count()
            allowed = [sum(1 << (k*stride+p) for k in range(11) for p in range(k+1)
                           if (k-p)*(r-1)+p*(r-s) <= total) for total in range(21)]
            constraints.append((Q,mark,outside,allowed))
    all_demands = sum(1 << (k*stride+p) for k in range(11) for p in range(k+1))
    dp = []
    hits,attached,active,ties,tied_sizes,total_opts=0,0,0,0,0,0
    for state,values in enumerate(product(range(3),repeat=len(labels))):
        c = values[::-1]
        on = sum(((1 << a)-1) << (2*i) for i,a in enumerate(c))
        ans = 1
        for need,step,shift in moves:
            if on & need == need:
                ans |= dp[state-step] << shift
        dp.append(ans)
        possible = all_demands
        single = {}
        zero = {}
        for Q,mark,outside,allowed in constraints:
            total = sum(c[i] for i in outside)
            possible &= allowed[total]
            if mark == 0:
                zero[Q] = total
            if mark.bit_count()==1:
                single[Q,Q[mark.bit_length()-1]]=total
        if possible != ans:
            raise AssertionError(("multiset",c,ans,possible))
        hits += ans.bit_count()-1
        attached += ans>1
        # The zero-marking capacity is x(P)+Y. Maximizing d(P)
        # is equivalent to minimizing its residual at demand k.
        for k in range(1,1+sum(c)//2):
            R = min(partitions3,key=lambda Q:zero[Q]-k*(len(Q)-1))
            slack = zero[R]-k*(len(R)-1)
            expect = bool(ans & (((1<<(k+1))-1) << (stride*k)))
            opts = [Q for Q in partitions3 if zero[Q]-k*(len(Q)-1)==slack]
            total_opts += len(opts)
            tied_sizes += len({len(Q) for Q in opts})>1
            worst = max(k*(len(Q)-1)-value for (Q,_),value in single.items())
            for R in opts:
                excesses = []
                for h in range(1,len(R)+1):
                    for H in combinations(R,h):
                        B = sum(H)
                        merged = tuple(sorted([B]+[x for x in R if x not in H]))
                        excesses.append(k*(len(merged)-1)-single[merged,B])
                passed = max(excesses)<=0
                if expect != passed or max(excesses)!=worst:
                    raise AssertionError(("subsets",c,k,slack,R))
            active += passed and k<slack
            ties += passed and k==slack
    return {"terminals":3,"instances":len(dp),"moves":len(moves),"connected":attached,
            "positive_instance_k_p_triples":hits,"strict_cap_cases":active,"ties":ties,
            "tied_sizes":tied_sizes,"total_optimizers":total_opts}


def two_helpers():
    """Two terminals, two optional vertices and eleven resource labels.
    All subsets of the labels. Compare complete four-count profiles with
    a separate component test over every subinventory."""
    from itertools import product
    labels = [x for x in range(1,16) if x.bit_count()>=2]
    vertex_sets = [3,7,11,15]
    weights = [1,2,2,3]
    radix = 12
    dim = len(labels)
    steps = []
    orientations = 0
    # A marked slot of type i spends one additional unit of that count.
    for i,W in enumerate(vertex_sets):
        choices = [[edge for edge in labels if edge.bit_count()==2 and
                    (edge & W) == edge and edge & x == edge] for x in labels]
        for ix in combinations(range(dim),weights[i]):
            for edges in product(*(choices[j] for j in ix)):
                for root in (1,2,4,8):
                    if not root & W:
                        continue
                    reached,children = root,[]
                    for _ in edges:
                        for edge in edges:
                            if (reached & edge).bit_count()==1:
                                children.append(edge ^ (reached & edge))
                                reached |= edge
                    if reached!=W:
                        break
                    if len(children)!=weights[i] or sum(children)!=W-root:
                        raise AssertionError("root orientation")
                else:
                    orientations += W.bit_count()
                    steps.append((sum(1<<j for j in ix),radix**i))
                    break

    profiles = []
    for z in product(*(range(dim//w+1) for w in weights)):
        if sum(a*b for a,b in zip(z,weights))<=dim:
            profiles.append((z,sum(a*radix**j for j,a in enumerate(z))))
    def deficiency(W,F):
        blocks = [p for p in (1,2,4,8) if p & W]
        for j,L in enumerate(labels):
            if F>>j & 1:
                touched = [B for B in blocks if B&L]
                if touched:
                    blocks = [B for B in blocks if not B&L] + [sum(touched)]
        return len(blocks)-1
    test_index = {}
    constraints = []
    for F0 in range(1<<dim):
        need = tuple(deficiency(W,F0) for W in vertex_sets)
        if need not in test_index:
            cuts = [0]*(dim+1)
            for z,index in profiles:
                required = sum(a*b for a,b in zip(z,need))
                cuts[required] |= 1<<index
            for j in range(1,dim+1):
                cuts[j] |= cuts[j-1]
            test_index[need]=cuts
        constraints.append(test_index[need])
    dp = []
    checks = count = intervals = 0
    holes = []
    for state in range(1<<dim):
        ans = 1
        for tree,shift in steps:
            if tree & state == tree:
                ans |= dp[state^tree]<<shift
        dp.append(ans)
        count += ans.bit_count()-1
        F0 = state
        ok = constraints[0][state.bit_count()]
        while True:
            ok &= constraints[F0][(state^F0).bit_count()]
            checks += 1
            if not F0:
                break
            F0 = (F0-1)&state
        if ok!=ans:
            raise AssertionError(("two-helper rank test",state))
        by_count = {}
        for profile,index in profiles:
            if ans>>index & 1:
                by_count.setdefault(sum(profile),set()).add(profile[1]+profile[3])
        for k,uses in by_count.items():
            if k:
                intervals += 1
                if len(uses)!=max(uses)-min(uses)+1:
                    holes.append([state,k,sorted(uses)])
    return {"inventories":len(dp),"rank_tests":checks,"positive_profiles":count,
            "root_orientations":orientations,"projected_intervals_checked":intervals,
            "projection_gaps":len(holes), "first_gap":holes[:1]}



def closure(cost, offers, forced=None):
    """Select prerequisite nodes at given costs and take all enabled rewards.
    Edmonds-Karp. A structural arc costs more than any finite decision.
    """
    from collections import deque
    n = len(cost)
    start, end = n+len(offers), n+len(offers)+1
    cap = [dict() for _ in range(end+1)]
    inf = sum(cost) + sum(value for value, _ in offers) + 1

    def arc(u, v, amount):
        cap[u][v] = amount
        cap[v][u] = 0

    for i, amount in enumerate(cost):
        arc(i, end, amount)
    if forced is not None:
        arc(start, forced, inf)
    for i, (value, need) in enumerate(offers, n):
        arc(start, i, value)
        for j in need:
            arc(i, j, inf)
    while True:
        parent = {start: None}
        queue = deque([start])
        while queue and end not in parent:
            u = queue.popleft()
            for v, c in cap[u].items():
                if c and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if end not in parent:
            return {i for i in range(n) if i in parent}
        v, aug = end, inf
        while v != start:
            u = parent[v]
            aug = min(aug, cap[u][v])
            v = u
        v = end
        while v != start:
            u = parent[v]
            cap[u][v] -= aug
            cap[v][u] += aug
            v = u


class PortCuts:
    """Terminals 0..n-1 as bits. A resource is (support mask, helper bit, copies).
    Operations use the multiplicities directly, including large integers.
    """
    def __init__(self, n, edges):
        if type(n) is not int or n < 2:
            raise ValueError("use at least two terminals")
        self.n, self.edges, self.cuts = n, tuple(edges), 0
        for support, helper, copies in self.edges:
            if not (type(support) is int and 0 < support < (1 << n)
                    and helper in (0, 1) and type(copies) is int and copies >= 0):
                raise ValueError("invalid resource")
        self.total = sum(c for a, h, c in self.edges)
        self.Y = sum(c for a, h, c in self.edges if h)

    def gain(self, block, helper):
        return sum(c for a, h, c in self.edges if h == helper and a & block == a)

    def optimize(self, k, p=None):
        """Maximize sum g(B) for g=k+ordinary+(helper-p)_+.
        Omit the clipped term when p is None.
        """
        def score(block):
            bonus = 0 if p is None else max(0, self.gain(block, 1)-p)
            return k + self.gain(block, 0) + bonus
        blocks = [1]
        for j in range(1, self.n):
            costs = list(map(score, blocks))
            if p is not None:
                costs.append(p)
            rewards = []
            for support, helper, c in self.edges:
                if not c or support >> (j+1) or (helper and p is None):
                    continue
                need = [i for i, b in enumerate(blocks) if support & b]
                if helper:
                    need.append(len(blocks))
                rewards.append((c, need))
            group = closure(costs, rewards)
            self.cuts += 1
            new = (1 << j) + sum(b for i, b in enumerate(blocks) if i in group)
            blocks = [b for i, b in enumerate(blocks) if i not in group]+[new]
        return tuple(blocks), sum(map(score, blocks))

    def merged(self, blocks, k):
        """Return the largest ordinary violation and its slope in k."""
        d = k*(len(blocks)-1) + self.Y-self.total + sum(self.gain(b, 0) for b in blocks)
        offers = []
        for support, helper, c in self.edges:
            need = [i for i, block in enumerate(blocks) if support & block]
            if c and (helper or len(need)>1):
                offers.append((c, need))
        result = []
        for i in range(len(blocks)):
            A = closure([k]*len(blocks), offers, i)
            self.cuts += 1
            reward = sum(c for c, need in offers if A.issuperset(need))
            result.append((d+reward-self.Y-k*(len(A)-1),len(blocks)-len(A)))
        return max(result)

    def maximum(self):
        k, previous = self.total//(self.n-1), self.n
        while True:
            blocks, _ = self.optimize(k)
            gap, slope = self.merged(blocks,k)
            if gap <= 0:
                return k
            if not 0 < slope < previous:
                raise AssertionError("ordinary slope failed to drop")
            previous = slope
            k -= (gap+slope-1)//slope

    def violation(self, k, p):
        blocks, score = self.optimize(k,p)
        s = sum(self.gain(b, 1)>p for b in blocks)
        return score+p-(k+self.total), s-1

    def interval(self, k):
        if type(k) is not int or k < 0:
            raise ValueError("invalid demand")
        _, base = self.optimize(k)
        top = min(k, k+self.total-base)
        if top < 0 or self.violation(k,top)[0] > 0:
            return None
        p, previous = 0, self.n
        while p < top:
            gap, penalty = self.violation(k,p)
            if gap <= 0:
                return (p,top)
            if not 0 < penalty < previous:
                raise AssertionError("marked slope failed to drop")
            previous = penalty
            p += (gap+penalty-1)//penalty
        if p != top:
            raise AssertionError("endpoint overrun")
        return (p,top)


def flow_checks():
    """Compare min cuts with all partitions, including every tied optimizer."""
    from random import Random
    rng = Random(1977)
    inventories = demands = marks = tied = mixed = cuts = largest = 0
    for n in range(2, 8):
        terms = [tuple(sum(1 << i for i in range(n) if part[i]==j)
                       for j in range(max(part)+1)) for part in partitions(n)]
        all_edges = [(t,h) for t in range(1,1<<n) for h in (0,1)
                     if h or t.bit_count() >= 2]
        for case in range(52):
            scale = (1<<128)+7 if case%10==0 else 1
            es = rng.sample(all_edges, rng.randrange(1,min(26,len(all_edges))+1))
            obj = PortCuts(n,[(a,h,scale*rng.randint(1,5)) for a,h in es])
            data = [(R,len(R)-1,
                     obj.total-sum(obj.gain(b,0) for b in R),
                     sorted((obj.gain(b,1) for b in R), reverse=True)) for R in terms]
            limit = min((z-y[0])//a for R,a,z,y in data if a)
            inventories += 1
            if obj.maximum()!=limit or obj.cuts > n*(2*n-1):
                raise AssertionError("maximum or cut bound")
            for k in sorted({0,1,limit//2,limit,limit+1}):
                demands += 1
                before = obj.cuts
                interval = obj.interval(k)
                if obj.cuts-before > (n+2)*(n-1):
                    raise AssertionError("interval cut bound")
                ordinary = max(k*a+y[0]-z for R,a,z,y in data)
                top0 = min(z-k*a for R,a,z,y in data)
                top = min(k,top0)
                low = 0
                for R,a,z,y in data:
                    extra = k*a-z+y[0]
                    for j,weight in enumerate(y[1:], 1):
                        extra += weight
                        low = max(low,(extra+j-1)//j)
                if interval != ((low,top) if k <= limit else None):
                    raise AssertionError(("interval endpoints",obj.edges,k,interval,low,top))
                optimizers = [R for R,a,z,y in data if z-k*a==top0]
                mixed += len(set(map(len,optimizers)))>1
                tied += len(optimizers)>1
                for R in optimizers:
                    if obj.merged(R,k)[0]!=ordinary:
                        raise AssertionError("tied optimizer")
                for p in sorted({0,k,k//2,k//3,max(0,top),min(k,low)}):
                    marks += 1
                    checked = max(k*a-z+p+sum(max(0,t-p) for t in y) for R,a,z,y in data)
                    if checked != obj.violation(k,p)[0]:
                        raise AssertionError("clipped objective")
            cuts += obj.cuts
            largest = max(largest,obj.total.bit_length())
    return {"inventories":inventories,"demands":demands,"prescribed":marks,
            "ties":tied,"different_sizes":mixed,"cuts":cuts,"max_total_bits":largest}


def run():
    return {"exhaustive":[check(3,(2,3,4)),check(4,(3,5))],"repeated":repeated(),
            "two_helpers":two_helpers(),"mincuts":flow_checks()}


if __name__ == "__main__":
    print(run())
