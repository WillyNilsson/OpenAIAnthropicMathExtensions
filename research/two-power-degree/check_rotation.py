"""Exact integer checks for Rotation.md, Section 1 and Recovery.md. Standard library only."""
from bisect import bisect_left
from itertools import combinations
from collections import Counter

C = (25, -40, 26, -8, 1)
M = ((0, 0, 1, 0), (2, -1, 2, -1), (6, -8, 3, -4), (6, -33, 2, -11))


def det(rows):
    if not rows:
        return 1
    return sum((-1)**i * a * det([r[:i]+r[i+1:] for r in rows[1:]])
               for i, a in enumerate(rows[0]))


def tree():
    nodes, zeros = {}, []

    def step(hist=(), u=0, v=0):
        nodes[hist] = (u, v)
        if hist and (u, v) == (0, 0):
            zeros.append(hist)
            return
        unused = [a for a in C if a not in hist]
        if not unused:
            return
        for a in unused + ([0] if hist else []):
            x, y = 2*(u+a)+v, 2*v-u-a
            if x % 5 == y % 5 == 0:
                step(hist + (a,), x//5, y//5)

    step()
    assert zeros == [C]
    assert len(nodes) == 11
    for hist, carry in nodes.items():
        print(hist, carry)
    print("determinant", det(M))
    assert det(M) != 0


def scan(limit):
    a, b = 1, 0
    values, states = [], []
    for n in range(limit):
        values.append(2*n*a)
        states.append((a, b, n*a, n*b))
        a, b = 2*a-b, a+2*b
    for n in range(limit-4):
        assert sum(c*y for c, y in zip(C, values[n:n+5])) == 0
        assert [2*sum(k*x for k, x in zip(row, states[n])) for row in M] == values[n:n+4]
    # Keep every representation, including any ties.
    positive = sorted((y, n) for n, y in enumerate(values) if y > 0)
    ys = [y for y, _ in positive]
    bad, starts = [], []
    candidates = 0
    for i, (y0, n0) in enumerate(positive):
        end = bisect_left(ys, 40*y0)
        for j, k, l in combinations(range(i+1, end), 3):
            y1, y2, y3 = ys[j], ys[k], ys[l]
            if not y0 < y1 < y2 < y3:
                continue
            candidates += 1
            y4 = 8*y3-26*y2+40*y1-25*y0
            if y4 <= y3:
                continue
            h = bisect_left(ys, y4, l+1, end)
            while h < end and ys[h] == y4:
                inds = tuple(positive[idx][1] for idx in (i, j, k, l, h))
                if inds == tuple(range(n0, n0+5)):
                    starts.append(n0)
                else:
                    bad.append(inds)
                h += 1
    starts.sort()
    expected = [n for n in range(limit-4) if
                0 < values[n] < values[n+1] < values[n+2] < values[n+3] < values[n+4] < 40*values[n]]
    assert starts == expected and starts
    print("indices", limit, "positive", len(positive), "four-value candidates", candidates,
          "recognized consecutive", len(starts), "other matches", len(bad), bad[:10])
    print("observed gaps between starts", sorted(Counter(b-a for a, b in zip(starts, starts[1:])).items()))
    assert not bad


def recovery_regressions():
    # The uncorrected rule fails even for a nondegenerate polynomial.
    coeff = (1, -2, 0, 1)
    w = [0, 0, 1]
    for _ in range(120):
        w.append(2*w[-2] - w[-3])
    windows = [[c*w[s+i] for i, c in enumerate(coeff)] for s in range(len(w)-3)]
    assert not any(windows[0]) and any(w[:4])
    assert all(sum(row) == 0 for row in windows)
    for start in range(0, len(windows), 3):
        index = next(s for s in range(start, start+3) if w[s])
        first, second = sorted(map(abs, windows[index]), reverse=True)[:2]
        assert 0 < second <= first <= 3*second
    # In a pool of powers and their triples, both satisfy the same stride
    # recurrence. The two sets of allowed residues separate them modulo 7.
    good = {pow(2, n, 7) for n in range(3)}
    assert good == {1, 2, 4} and pow(2, 3, 7) == 1
    assert good.isdisjoint({3*x % 7 for x in good})
    for stride in (1, 2, 3, 7):
        for r in range(100):
            for factor in (1, 3):
                y = [factor*2**(r+j*stride) for j in range(5)]
                assert all(a*(2**stride) == b for a,b in zip(y, y[1:]))
                assert (y[0] % 7 in good) == (factor == 1)
    # Opposite directions for a quadratic unit with an integral reverse orbit.
    # A(x,y)=(y,x+y), starting at (1,2). Fixed orientation guard Q=4,K=2.
    def step(v):
        x, y = v
        return y, x+y
    v = (1, 2)
    for _ in range(100):
        v = (v[1]-v[0], v[0])
    for n in range(-100, 101):
        ahead = step(step(step(step(v))))
        if abs(n) >= 10:
            assert (max(map(abs,ahead)) > 2*max(map(abs,v))) == (n > 0)
        v = step(v)
    print("window groups 40, modular examples 800, orientation cases 182")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    recovery_regressions()
    tree()
    scan(10000)
