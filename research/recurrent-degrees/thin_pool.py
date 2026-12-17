"""Finite exact checks for the construction in ThinPool.md.

Small illustrative exponents do not stand in for the exponent obtained
from Baker and Wüstholz. All searches are over finite prefixes.
"""
from math import comb

PRIMES = ((2, 1), (3, 2), (4, 1))


def multiply(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def powers(a, b, length):
    """Real parts of (a+bi)^(2n) for the indicated prefix."""
    x, y = 1, 0
    p, q = a*a-b*b, 2*a*b
    for _ in range(length):
        yield x
        x, y = p*x-q*y, q*x+p*y


def real_part_factor(d, h, m, real):
    """Annihilator of the exponential terms, in ascending degree."""
    rho = h*d**m
    p = multiply([-rho, 1], [-rho, 1])
    for k in range(1, m+1):
        q = [rho*rho, -2*h*d**(m-k)*real[k], 1]
        p = multiply(p, multiply(q, q))
    return p


def ap_offsets(a, middle, last):
    return {b-a for b in middle if b >= a and 2*b-a <= 2*a and 2*b-a in last}


def decode(pool, i):
    """Use only the pooled nonnegative values, with no supplied indices."""
    slots = [set() for _ in range(5)]
    for x in pool:
        value, tag = divmod(x, 15)
        group, j = divmod(tag, 5)
        if group == i:
            slots[j].add(value)
    graph = set()
    for a in slots[0]:
        indices = ap_offsets(a, slots[1], slots[2])
        squares = ap_offsets(a, slots[3], slots[4])
        graph.update((t, y) for t in indices for y in squares)
    return graph


def check(m, length=256):
    h = 2**(5*m+4)
    annihilator = [-1, 3, -3, 1]  # (X-1)^3
    interleaved = [0]*(15*length)
    expected = []
    for i, (a, b) in enumerate(PRIMES):
        d = a*a+b*b
        real = list(powers(a, b, length))
        p = real_part_factor(d, h, m, real)
        annihilator = multiply(annihilator, p)
        hits = {}
        for t, z in enumerate(real):
            v = d**(m*t)-2*t*(d**t-z)**m
            w = h**t*v
            assert v % 2 == 1
            if v > 0:
                hits[t] = t*t
            for j, offset in enumerate((0, t, 2*t, t*t, 2*t*t)):
                tag = 5*i+j
                term = 15*(w+offset)+tag
                assert (term >= 0) == (v > 0)
                if v > 0:
                    assert h**t <= w+offset <= h**(2*t)
                interleaved[15*t+tag] = term
        expected.append(hits)

    # Check P(E^15) directly at all phases in the initial four blocks.
    assert length >= len(annihilator)+3
    for n in range(60):
        assert sum(c*interleaved[n+15*k] for k, c in enumerate(annihilator)) == 0

    # Check the arithmetic behind the nonzero real Fourier mode.
    assert comb(2*m, m) == sum(comb(m, k)**2 for k in range(m+1))
    pool = {x for x in interleaved if x >= 0}
    graphs = [decode(pool, i) for i in range(3)]
    for graph, hits in zip(graphs, expected):
        assert graph == set(hits.items())
    triples = 0
    seen = set()
    for t, y0 in graphs[0]:
        for u, y1 in graphs[1]:
            x = u-t
            if x < 0:
                continue
            for r, y2 in graphs[2]:
                if r == u+x:
                    assert y0+y2-2*y1 == 2*x*x
                    seen.add(x)
                    triples += 1
    assert seen
    print(f"m={m}, length={length}, hits={[len(g) for g in graphs]}, "
          f"triples={triples}, distinct x={len(seen)}")


if __name__ == "__main__":
    for power in (1, 2, 4, 8):
        check(power)
