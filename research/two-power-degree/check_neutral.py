"""Exact diagnostics for mixed neutral conjugates and a curved zero set."""
from fractions import Fraction as F
from math import lcm

D = 6
LAST = (-1, 8, -18, 15, -18, 8)
C = 1000


def shift(v):
    return v[1:] + [sum(a*b for a, b in zip(LAST, v))]


def inverse(q):
    # Invert A^q - I by exact row operations, clear denominators.
    rows = []
    for i in range(D):
        basis = [F(int(i == j)) for j in range(D)]
        v = basis
        for _ in range(q):
            v = shift(v)
        rows.append([x-y for x, y in zip(v, basis)] + basis)
    # Rows hold the transpose.
    for j in range(D):
        k = next(k for k in range(j, D) if rows[k][j])
        rows[k], rows[j] = rows[j], rows[k]
        rows[j] = [v/rows[j][j] for v in rows[j]]
        for k in range(D):
            if k != j:
                rows[k] = [a-rows[k][j]*b for a, b in zip(rows[k], rows[j])]
    den = lcm(*(x.denominator for row in rows for x in row[D:]))
    mat = [[int(den*rows[j][D+i]) for j in range(D)] for i in range(D)]
    for j, col in enumerate(zip(*mat)):
        v = list(col)
        for _ in range(q):
            v = shift(v)
        assert [x-y for x,y in zip(v,col)] == [den*int(j == k) for k in range(D)]
    return mat, den


def mixed():
    g = lambda y: y*(y-3)*(y-5)+1
    assert [g(y) for y in (-1,0,3,4,5)] == [-23,1,1,-3,1]
    assert g(1) and g(-1)  # monic cubic with unit constant
    for z in range(1,21):
        assert z**3*g(z+F(1,z)) == z**D - sum(c*z**i for i,c in enumerate(LAST))
    assert 4*(1+sum(map(abs,LAST))) < C
    total, last, silent = 0, 0, 0
    e = 40*D
    for q in range(2, 13):
        mat, den = inverse(q)
        for j in range(D):
            v = [int(i == j) for i in range(D)]
            scale = den**e
            # Keep full lifts during inversion. Reducing modulo 1 between
            # inversions would not commute with the rational inverse.
            for _ in range(e):
                v = [sum(a*b for a,b in zip(row,v)) for row in mat]
            # Balance expanding and contracting coordinates before measuring.
            for _ in range(e*q//2):
                v = [x % scale for x in shift(v)]
            if not any(v):
                continue
            check = v
            for _ in range(e):
                nxt = check
                for _ in range(q):
                    nxt = shift(nxt)
                check = [(x-y) % scale for x,y in zip(nxt,check)]
            assert not any(check)
            for k in range((e+1)*q+1):
                if max(min(x,scale-x) for x in v)*C > 3*scale:
                    break
                silent += 1
                v = [x % scale for x in shift(v)]
            else:
                raise AssertionError((q,j))
            total += 1
            last = max(last,k)
    assert total > 0 and silent > 0
    print("exact kernel points", total, "latest first escape", last, "small shifts", silent)


def guard():
    # Exact rational model of corrected scalar readings, including equalities
    # at both endpoints of the forbidden interval.
    count = 0
    for base in (F(3,2), F(2), F(7,3)):
        for y in range(1024, 1152):
            for err in (F(0),F(1,513),F(-1,513)):
                tau, h, cap, length = F(1,8), 3, 500, 3
                readings = [base**j * F(y,64)-err for j in range(length+1)]
                assert all(h <= r//1 <= cap for r in readings)
                direct = all(min(r%1,(-r)%1)<tau for r in readings)
                # The row test uses only offsets w, u. Compare all allowed
                # pairs exactly after clearing the denominators.
                intervals = [(8*r.numerator, r.denominator) for r in readings]
                bad = any(b <= a-8*w*b <= 7*b
                          for w in range(h,cap+1) for u in range(w,w+length+1)
                          for a,b in [intervals[u-w]])
                assert direct == (not bad)
                count += 1
    print("bounded row tests", count)


def curves():
    # No trigonometry, floating point or threshold rounding.
    a,b,c,d,p,r,s = 1,0,1,0,1,1,1
    hits, strong = 0,0
    sizes = {}
    for n in range(8192):
        v = r*a + p*c - s
        full = s*s
        u = full - n*v*v
        if n and u > 0:
            hits += 1
            strong += int(2*u >= full)
            k = 1 << (n.bit_length()-1)
            sizes[k] = sizes.get(k,0)+1
        a,b = 3*a-4*b, 4*a+3*b
        c,d = 5*c-12*d, 12*c+5*d
        p,r,s = 5*p, 13*r, 65*s
        if n < 100:
            assert a*a+b*b == p*p and c*c+d*d == r*r and s == r*p
    print("curved hits", hits, "at least half scale", strong, "dyadic blocks", sizes)
    assert hits > 0 and strong > 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    mixed()
    guard()
    curves()
