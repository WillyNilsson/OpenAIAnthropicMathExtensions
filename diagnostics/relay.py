"""Exhaustive exact checks for the one-helper packing law.

Two independent routines. One counts all packings by removing a feasible
labelled tree. The other only uses partitions and edge counts. Each result
is a bit set encoding ALL (number of trees, number containing the helper).
The helper may be a leaf, as in the two graphic matroids of the paper.
"""
from itertools import combinations, product
from math import comb
from collections import Counter


def partitions(n):
    """Restricted growth words for all set partitions of {0,...,n-1}."""
    if n == 1:
        yield (0,)
        return
    for p in partitions(n - 1):
        for j in range(max(p) + 2):
            yield p + (j,)


def trees(n):
    """Enumerate via Prüfer words, independent of the partition test."""
    for word in product(range(n), repeat=n - 2):
        degree = [1] * n
        for vertex in word:
            degree[vertex] += 1
        pairs = []
        for vertex in word:
            leaf = degree.index(1)
            pairs.append(tuple(sorted((leaf, vertex))))
            degree[leaf] = 0
            degree[vertex] -= 1
        pairs.append(tuple(i for i, d in enumerate(degree) if d))
        yield pairs


def cuts(n, edges):
    result = []
    for p in partitions(n):
        crossing = [a for a, (i, j) in enumerate(edges) if j < n and p[i] != p[j]]
        spokes = [[] for _ in range(1 + max(p))]
        for a, (i, j) in enumerate(edges):
            if j == n:
                spokes[p[i]].append(a)
        result.append((crossing, spokes))
    return result


def margins(profile, total, k):
    """Integer interval for the number of spanning trees containing h."""
    missing = max(k * r - x for r, x, _ in profile)
    upper = min(k, total - missing)
    lower = 0
    for r, x, sorted_weights in profile:
        out = total - sorted_weights[0]
        if k * r > x + out:
            return 1, 0
        for i in range(1, r + 1):
            out -= sorted_weights[i]
            lower = max(lower, (k * r - x - out + i - 1) // i)
    return lower, upper


def predicted(capacity, info, stride):
    profile = []
    for crossing, groups in info:
        x = sum(capacity[a] for a in crossing)
        y = sorted((sum(capacity[a] for a in g) for g in groups), reverse=True)
        profile.append((len(y) - 1, x, y))
    total = sum(profile[0][2])
    kmax = min((x + total - y[0]) // r for r, x, y in profile if r)
    answer = 0
    for k in range(kmax + 1):
        low, high = margins(profile, total, k)
        if not (0 <= low <= high <= k):
            raise AssertionError(("empty helper interval", k, capacity, low, high))
        answer |= ((1 << (high - low + 1)) - 1) << (stride * k + low)
    return answer


def exhaustive(n, base, *, forbid_leaf=False):
    edges = list(combinations(range(n + 1), 2))
    info = cuts(n, edges)
    stride = 1 + (base - 1) * len(edges) // (n - 1)
    moves = []
    for size in (n, n + 1):
        for tree in trees(size):
            if forbid_leaf and size > n and sum(n in e for e in tree) == 1:
                continue
            positions = [edges.index(e) for e in tree]
            moves.append((sum(1 << i for i in positions), sum(base**i for i in positions),
                          stride + (size - n)))
    if not forbid_leaf and len(set(moves)) != n**(n - 2) + (n + 1)**(n - 1):
        raise AssertionError("Prüfer enumeration")
    reachable = []
    histogram = Counter()
    witnesses = 0
    for state, digits in enumerate(product(range(base), repeat=len(edges))):
        capacity = digits[::-1]
        support = sum(1 << j for j, c in enumerate(capacity) if c)
        answers = 1
        for mask, decrement, increment in moves:
            if support & mask == mask:
                answers |= reachable[state - decrement] << increment
        reachable.append(answers)
        if forbid_leaf:
            if n != 2:
                raise ValueError("the independent no-leaf formula is for two terminals")
            x, u, v = capacity
            prediction = sum(1 << (stride * (i + j) + j)
                             for i in range(x + 1) for j in range(min(u, v) + 1))
        else:
            prediction = predicted(capacity, info, stride)
        if answers != prediction:
            raise AssertionError((n, base, edges, capacity, bin(answers), bin(prediction)))
        histogram[(answers.bit_length() - 1) // stride] += 1
        witnesses += answers.bit_count() - 1
    if sum(histogram.values()) != base**comb(n + 1, 2):
        raise AssertionError("missing graphs")
    return {"terminals": n, "max_multiplicity": base - 1, "graphs": len(reachable),
            "positive_graph_k_p_triples": witnesses,
            "histogram_by_max_tree_count": {str(k): histogram[k] for k in sorted(histogram)}}


def run():
    rows = [exhaustive(n, b) for n, b in ((2, 6), (3, 5), (4, 3), (5, 2))]
    alt = exhaustive(2, 6, forbid_leaf=True)
    if (alt["positive_graph_k_p_triples"] != 1695 or
            alt["histogram_by_max_tree_count"] != rows[0]["histogram_by_max_tree_count"]):
        raise AssertionError("helper leaf sensitivity")
    return {"cases": rows, "two_terminals_no_leaf": alt, "graphs": sum(r["graphs"] for r in rows),
            "positive_graph_k_p_triples": sum(r["positive_graph_k_p_triples"] for r in rows)}


if __name__ == "__main__":
    print(run())
