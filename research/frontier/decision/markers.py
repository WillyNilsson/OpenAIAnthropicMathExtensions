"""Finite witness tests for one-coefficient encodings. Python 3.10+, no packages.

The circuit checks t = e * B**e via a power, three square gates and a linear
identity. Coefficients and exponents are exact integers. The huge indices and
the coordinates themselves are evaluated as sparse sums. This checks supplied
witnesses and counterexamples, not an infinite proof or a halting matrix.
"""

from random import Random


class Rejection(Exception):
    """A row of the encoded system failed."""


def require(test, row):
    if not test:
        raise Rejection(row)


def combine(*terms):
    """Sum coefficient times sparse vector, retaining integer coefficients."""
    out = {}
    for coeff, values in terms:
        for i, a in values.items():
            out[i] = out.get(i, 0) + coeff * a
    return {i: a for i, a in out.items() if a}


def sign(B, poly):
    """Exact sign of sum a_i B**i. Avoid expansion across enormous gaps."""
    if not poly:
        return 0
    bound = sum(map(abs, poly.values())).bit_length()
    digits = sorted(poly, reverse=True)
    prev, value = digits[0], 0
    for i in digits:
        gap = prev - i
        # A nonzero leading integer dominates all remaining coefficients
        # when B**gap exceeds the sum of their absolute values.
        if value and gap >= bound:
            break
        value = (value * B**gap if value else 0) + poly[i]
        prev = i
    return (value > 0) - (value < 0)


def difference(B, x, y, a=1, b=1):
    return sign(B, combine((a, x), (-b, y)))


class Circuit:
    """Assign the raw coordinates, then test the rows on their linear forms.

    For a position N+d, factor B**(N-1) out of every homogeneous row.
    The raw restricted column becomes (N+d) B**(d+1), with sparse N.
    Caches reuse equal values for evaluation. Each requested pair itself is
    built from sequence terms, never assumed to equal a power on input.
    """

    def __init__(self, base, e, padding, fault=""):
        self.B, self.fault = base, fault
        B = base
        v = B**e + (fault == "base power")
        t = e * v + (fault == "product")
        u, q = e + 3, v + 3
        self.wire = dict(e=e, v=v, t=t, u=u, q=q, w=t+3, r=u+q,
                         du=2*u*u, dq=2*q*q, dr=2*(u+q)**2)
        if fault == "square guard":
            # A larger congruent exponent can pass the square equation.
            self.wire["du"] += u * (B**u - 1)
        self.slot = {name: j for j, name in enumerate(self.wire, 1)}
        offsets = [0]
        for x in self.wire.values():
            offsets.append(offsets[-1] + x + 1)
        self.C = C = offsets[-1] + padding
        self.D = D = C + B**C + (fault == "boundary")
        self.offsets = offsets + [C]
        self.N = {D+c: 1 for c in self.offsets}
        self.pairs, self.readings = {}, {}
        self.anchor = self.raw(0)
        self.powers = [self.pair(D+c)[1] for c in self.offsets]
        require(all(difference(B, y, x) > 0 for x, y in
                    zip(self.powers, self.powers[1:])), "anchor order")
        require(difference(B, self.powers[-1], self.powers[-2], 1,
                           B**padding) == 0, "padding")
        require(sign(B, combine((1, self.anchor),
                                *((-1, x) for x in self.powers))) == 0, "anchor")

    def raw(self, d):
        a = {i+d+1: 1 for i in self.N}
        if d:
            a[d+1] = d
        return a

    def pair(self, d):
        if d not in self.pairs:
            B = self.B
            p = self.raw(d-1)
            q = self.raw(d + (self.fault == "pair" and d == 0))
            require(sign(B, p) > 0 and difference(B, q, p, 1, B) > 0
                    and difference(B, q, p, 1, 2*B) < 0, "pair")
            self.pairs[d] = q, combine((1, q), (-B, p))
        return self.pairs[d]

    def read(self, d):
        if d not in self.readings:
            B = self.B
            A, T = self.pair(d)
            require(difference(B, T, self.pair(0)[1], B) > 0
                    and difference(B, T, self.powers[0], 1, B) < 0, "window")
            top = [self.pair(d+self.D+c)[1] for c in self.offsets]
            if self.fault == "remainder" and d == 0:
                top[-1] = self.pair(d+self.D+self.C+1)[1]
            require(all(difference(B, y, x) > 0 for x, y in
                        zip([T]+top, top)), "reading order")
            R = combine((1, A), *((-1, x) for x in top))
            require(sign(B, combine((1, T), (1, R))) > 0
                    and difference(B, top[0], R) > 0, "remainder")
            self.readings[d] = T, top, R
        return self.readings[d]

    def path(self, d, *moves):
        for move in moves:
            old, powers, _ = self.read(d)
            if isinstance(move, int):
                d += move
                require(difference(self.B, self.read(d)[0], old, 1,
                                   self.B**move) == 0, "fixed shift")
            else:
                i = self.slot[move]
                d += self.wire[move] + (self.fault == "translation" and move == "e")
                require(difference(self.B, powers[i], self.read(d)[1][i-1],
                                   1, self.B) == 0, "translation")
        return d

    def square(self, name):
        B = self.B
        a, b = self.wire[name], self.wire["d"+name]
        modulus = B**a - 1
        delta = (B**b - 1 - 2*a*(modulus+1)*modulus) // modulus**2
        delta += (self.fault == "square equality" and name == "u")
        T, _, R = self.read(delta)
        one = self.path(delta, name)
        two = self.path(one, name)
        out = self.path(delta, "d"+name)
        require(difference(B, self.read(self.path(0, name))[0],
                           self.read(0)[0], 1, B*B) > 0, "square input")
        require(sign(B, combine((1, self.read(two)[2]), (-2, self.read(one)[2]),
                                (1, R), (1, T), (-1, self.read(out)[0]))) == 0,
                "square equality")
        at_b = self.path(0, "d"+name)
        at_sum = self.path(at_b, name)
        require(difference(B, self.read(at_b)[2], self.read(at_sum)[0],
                           1, 3) < 0, "square guard")

    def verify(self, z):
        B = self.B
        end, last, _ = self.read(self.D)
        _, pre, rem = self.read(self.D-self.C)
        require(difference(B, end, self.powers[0]) == 0
                and difference(B, pre[-1], last[0]) == 0
                and difference(B, rem, end) == 0, "boundary")
        for a, b in [(["e", 3], ["u"]), (["v", 3], ["q"]),
                     (["t", 3], ["w"]), (["u", "q"], ["r"])]:
            require(difference(B, self.read(self.path(0, *a))[0],
                               self.read(self.path(0, *b))[0]) == 0, "wire sum")
        at_v = self.path(0, "v")
        at_in = self.path(at_v, "e")
        require(difference(B, self.read(at_v)[2], self.read(at_in)[0]) == 0,
                "base power")
        for name in ("u", "q", "r"):
            self.square(name)
        left = self.path(0, "dr", 48)
        right = self.path(0, "du", "dq", *(["w"]*4 + ["u", "q"]*12))
        require(difference(B, self.read(left)[0], self.read(right)[0]) == 0,
                "product")
        top = self.read(self.path(0, "e"))[1]
        self.shifted = combine(*((1, x) for x in top))
        require(difference(B, self.anchor, self.shifted, z) == 0, "coefficient")
        return self


def collapsed(a, b, z):
    """Test z(A_0+A_1)=R_0+R_1 on the two different anchor scales."""
    B = a.B
    low = combine((z, a.anchor), (-1, a.shifted))
    high = combine((z, b.anchor), (-1, b.shifted))
    # Verify disjoint digit blocks, and a separate bound sufficient for
    # comparing low + B**(N_1-N_0) * high even for incorrect z.
    separation = a.D + a.C + a.wire["e"]
    magnitude = max(low, default=0) + sum(map(abs, low.values())).bit_length()
    require(difference(B, b.N, combine((1, a.N),
            (1, {0: max(separation, magnitude)}))) > 0, "separation")
    return sign(B, high) == 0 and sign(B, low) == 0


def main():
    rng = Random(48917)
    for _ in range(3000):
        B = rng.randint(2, 13)
        p = {rng.randrange(150): rng.randint(-9999, 9999) for _ in range(14)}
        n = sum(c * B**d for d, c in p.items())
        require(sign(B, p) == (n > 0) - (n < 0), "sparse sign")
    print("Sparse arithmetic agrees with 3000 direct integer evaluations.")
    for fault in ("pair", "remainder", "translation", "boundary", "base power",
                  "square equality", "square guard", "product", "coefficient"):
        try:
            Circuit(2, 0, 7, fault).verify(1 + (fault == "coefficient"))
        except Rejection as err:
            if str(err) != fault:
                raise
        else:
            raise RuntimeError(f"Undetected perturbation: {fault}")
    print("Nine altered witnesses rejected at the intended rows.")
    count = trials = 0
    for B in (2, 3, 5, 7):
        first = [Circuit(B, e, 7).verify(B**e) for e in range(3 if B <= 3 else 2)]
        pad = max(a.C for a in first) + 10
        second = [Circuit(B, e, pad).verify(B**e) for e in range(3 if B <= 3 else 2)]
        count += len(first) + len(second)
        for i, a in enumerate(first):
            for j, b in enumerate(second):
                for z in (0, 1, B, B+1, B*B, B**3):
                    require(collapsed(a, b, z) == (i == j and z == B**i),
                            "collapsed coefficient")
                    trials += 1
    print(f"{count} interlocked arithmetic witnesses and {trials} paired inputs checked.")
    print("Finite controls only. No universal system or infinite theorem was verified.")


if __name__ == "__main__":
    main()
