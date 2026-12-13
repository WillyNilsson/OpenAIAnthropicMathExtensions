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


def run():
    return {"exhaustive":[check(3,(2,3,4)),check(4,(3,5))]}


if __name__ == "__main__":
    print(run())
