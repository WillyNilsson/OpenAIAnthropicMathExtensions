"""Exact integer recurrence tools for the note on late zeros and quantum memory.

Lag order is newest first.  The command line reads {"lag":[...],"initial":[...]}
from stdin.  It tries exact shortcuts and admits when a tail is unresolved.
No call to an unbounded search is made from the command line.
All arithmetic, including the handling of isolated late roots, is exact.
"""
from fractions import Fraction as Q
from math import comb, factorial, gcd, lcm
import argparse
import json
import sys


def require(condition, detail="invalid recurrence certificate"):
    if not condition:
        raise ValueError(detail)


def terms(lag, initial, count, modulus=None):
    k = len(lag)
    require(k == len(initial) and k > 0 and count >= 0)
    out = list(initial[:count])
    if modulus:
        out = [x % modulus for x in out]
    for i in range(k, count):
        x = sum(c*out[i-j-1] for j, c in enumerate(lag))
        out.append(x if modulus is None else x % modulus)
    return out


def echelon(rows):
    """Rational elimination.  Return reduced rows with their pivot columns."""
    a = [list(map(Q, row)) for row in rows]
    if not a:
        return [], []
    w = len(a[0])
    require(all(len(row) == w for row in a))
    pivots = []
    for j in range(w):
        i = len(pivots)
        k = next((k for k in range(i, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        scale = a[i][j]
        a[i] = [x/scale for x in a[i]]
        for k, row in enumerate(a):
            if k != i and row[j]:
                a[k] = [x-row[j]*y for x, y in zip(row, a[i])]
        pivots.append(j)
        if len(pivots) == len(a):
            break
    return a[:len(pivots)], pivots


def solve(a, b):
    require(len(a) == len(b) and all(len(row) == len(b) for row in a))
    v, p = echelon([list(row)+[x] for row, x in zip(a, b)])
    require(p == list(range(len(b))), "singular system")
    return [row[-1] for row in v]


def integer(x):
    require(x.denominator == 1, "integral coefficient expected")
    return x.numerator


def minimize(lag, initial):
    # The first dependent column gives the minimal annihilator.
    k = len(lag)
    data = terms(lag, initial, 2*k)
    rows, p = echelon([data[i:i+k+1] for i in range(k)])
    d = next(i for i in range(k+1) if i not in p)
    if not d:
        return [], []
    co = [integer(row[d]) for row in rows[:d]][::-1]
    require(terms(co, data[:d], 2*k) == data)
    return co, data[:d]


def trimmed(poly):
    a = list(poly)
    while a and not a[-1]:
        a.pop()
    return a


def value(poly, t):
    z = 0
    for a in reversed(poly):
        z = z*t+a
    return z


def multiply(u, v):
    if not u or not v:
        return []
    out = [0]*(len(u)+len(v)-1)
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            out[i+j] += x*y
    return trimmed(out)


def divide(u, v):
    r, v = trimmed(u), trimmed(v)
    require(v, "zero divisor")
    q = [0]*max(0, len(r)-len(v)+1)
    while len(r) >= len(v):
        j = len(r)-len(v)
        q[j] = Q(r[-1], v[-1])
        for i, x in enumerate(v):
            r[i+j] -= q[j]*x
        r = trimmed(r)
    return q, r


def common_factor(rows):
    a = []
    for row in rows:
        b = trimmed(row)
        while b:
            a, b = b, divide(a, b)[1]
        if a:
            a = [Q(x, a[-1]) for x in a]
    if not a:
        return [], []
    parts = []
    for row in rows:
        q, r = divide(row, a)
        require(not r)
        parts.append(q)
    den = lcm(*(x.denominator for row in parts for x in row))
    return a, [[integer(den*x) for x in row] for row in parts]


def sign_runs(poly, end):
    """Maximal intervals of constant sign on [0,end] intersected with Z."""
    if end < 0:
        return []
    layers = []
    p = trimmed(poly)
    while len(p) > 1 and len(layers) < end:
        layers.append(p)
        p = trimmed([sum(comb(j, i)*p[j] for j in range(i+1, len(p)))
                     for i in range(len(p)-1)])
    sign = lambda a: int(a > 0)-int(a < 0)
    runs = [(0, end-len(layers), sign(value(p, 0)))]
    for p in reversed(layers):
        prev, runs = runs, []

        def put(a, b, s):
            if a > b:
                return
            if runs and runs[-1][2] == s:
                require(runs[-1][1]+1 == a)
                runs[-1] = runs[-1][0], b, s
            else:
                runs.append((a, b, s))

        for a, b, s in prev:
            # Differences at a,...,b control the values at a,...,b+1.
            left, right = a+int(bool(runs)), b+1
            if s == 0:
                put(left, right, sign(value(p, left)))
                continue

            def first(positive):
                lo, hi = left, right+1
                while lo < hi:
                    mid = (lo+hi)//2
                    v = s*value(p, mid)
                    if v > 0 or (v == 0 and not positive):
                        hi = mid
                    else:
                        lo = mid+1
                return lo

            x, y = first(False), first(True)
            put(left, x-1, -s)
            put(x, y-1, 0)
            put(y, right, s)
    return runs


def integer_roots(poly):
    """Nonnegative roots of one nonzero rational polynomial in binary."""
    p = trimmed(poly)
    require(p, "identically zero polynomial")
    if len(p) == 1:
        return []
    stop = 2+max(abs(x)//abs(p[-1]) for x in p[:-1])
    roots = [t for a, b, sig in sign_runs(p, stop)
             if not sig for t in range(a, b+1)]
    require(len(roots) < len(p) and all(value(p, x) == 0 for x in roots))
    return roots


def trace_powers(lag, step, count):
    """Newton sums with multiplicities, discarding zero roots even at t=0."""
    c = trimmed(lag)
    d = len(c)
    require(step >= 1 and count >= 1)
    if d == 0:
        return [0]*count
    out = [d]
    buf = [0]*d
    for m in range(1, step*(count-1)+1):
        a = m*c[m-1] if m <= d else 0
        a += sum(c[j]*buf[(m-j-1) % d] for j in range(min(m-1, d)))
        buf[m % d] = a
        if m % step == 0:
            out.append(a)
    return out


def root_count(lag, step, dimension):
    if not dimension:
        return 0
    table = trace_powers(lag, step, 2*dimension-1)
    return len(echelon([table[i:i+dimension] for i in range(dimension)])[1])


def totient(n):
    v = n
    p = 2
    while p*p <= n:
        if n % p == 0:
            v -= v//p
            while n % p == 0:
                n //= p
        p += 1
    return v-v//n if n > 1 else v


def split_period(lag):
    q = s = root_count(lag, 1, len(lag))
    step = 1
    for m in range(2, 2*q**4+1):
        if s <= 1:
            break
        if step % m == 0 or totient(m) > q*q:
            continue
        new = root_count(lag, step*m, s)
        if new < s:
            step, s = step*m, new
    return q, s, step


def trace_polys(lag, initial):
    """Exact prefix and residue-wise tables.  Q_j use ascending monomial order."""
    k = len(lag)
    q, s, step = split_period(lag)
    offset = k-len(trimmed(lag))
    out = dict(order=k, offset=offset, roots=q, modes=s, step=step, traces=[], tables=[])
    if not s:
        return out
    # The rectangular system may be larger than
    # the minimal recurrence. A common degree bound is k-q for every mode.
    h = k-offset-q+1
    size = s*h
    trace = trace_powers(lag, step, max(2*s, size+s-1))
    data = terms(lag, initial, offset+step*size)
    rows = [[trace[m+j]*m**i for j in range(s) for i in range(h)]
            + data[offset+step*m:offset+step*(m+1)] for m in range(size)]
    reduced, pivots = echelon(rows)
    require(pivots == list(range(size)))
    out["traces"] = trace
    for a in range(step):
        coeff = [row[size+a] for row in reduced]
        out["tables"].append([trimmed(coeff[h*j:h*(j+1)]) for j in range(s)])
    return out


def root_annihilator(trace, s):
    # Return the monic polynomial for the distinct powered roots.
    co = solve([trace[i:i+s] for i in range(s)], trace[s:2*s])
    return [-integer(v) for v in co]+[1]


def residual(plan, parts):
    """Remove common roots and form a smaller integral recurrence."""
    s = plan["modes"]
    height = max(map(len, parts))
    trace = plan["traces"]
    factor = root_annihilator(trace, s)
    annihilator = [1]
    for _ in range(height):
        annihilator = multiply(annihilator, factor)
    lag = [-x for x in reversed(annihilator[:-1])]
    x = [sum(value(p, t)*trace[t+j] for j, p in enumerate(parts))
         for t in range(s*height)]
    return minimize(lag, x)


def last_mixed_bound(lag, step, q, rows):
    """Return a triple (low, scale, exponent) representing low+scale*2^exponent.

    The constant in this *proven* bound is normally too large to expand.
    The input is the full rational table, before polynomial gcd removal.
    """
    k, s = len(lag), len(rows)
    require(q >= s >= 2)
    d = factorial(q)
    house = 1+max(map(abs, lag))
    den = lcm(*(x.denominator for p in rows for x in p))
    peak = max(abs(integer(x*den)) for p in rows for x in p)
    H = (den.bit_length()+(s*k*k*peak).bit_length()
         + step*(s-1)*house.bit_length())
    L = (1+d*house.bit_length()
         + d*d*(2*q*(d*d+1)*house).bit_length())
    e = q*q
    inv = 2*e*(1+e*e*(2*4**e+1)**(e+1))
    G = 2+2*(q+1)**2
    W = q*4**q*(q+1)**2
    # Project 11, singleBound q (q+1) d 1. Nat.log 2 x + 1 = bit_length(x).
    exp = ((16*(2*q+2))**(3*q+70)
           * (d+1)**7 * 2**6 * (2*(d+1)).bit_length()**7)
    return 2*inv*G*(H+W)+(inv*G*k)**2, 2*inv*L, exp


def in_bound(m, bound):
    low, scale, exponent = bound
    if m <= low:
        return True
    z = m-low
    gap = z.bit_length()-(scale.bit_length()+exponent)
    return gap < 0 or (gap == 0 and z <= scale << exponent)


def split_prime(lag):
    """Find p and an explicit short period. No bounds assumed in this search."""
    from math import isqrt
    k = len(lag)
    require(k and lag[-1])
    p = k+1
    while True:
        p += 1
        if not lag[-1] % p or any(p % u == 0 for u in range(2, isqrt(p)+1)):
            continue
        f = [1]+[-x % p for x in lag]
        L = 1
        for a in range(1, p):
            power = 0
            while len(f) > 1:
                g = [1]
                for x in f[1:-1]:
                    g.append((x+a*g[-1]) % p)
                if (f[-1]+a*g[-1]) % p:
                    break
                power += 1
                f = g
            if power:
                j, x = 1, a
                while x != 1:
                    x = (x*a) % p
                    j += 1
                L = lcm(L, j, p if power > 1 else 1)
        if len(f) == 1:
            return p, L


def quotient_product(u, v, lag, modulus):
    # Multiplication in (Z/modulus)[X] / (characteristic polynomial).
    k = len(lag)
    out = multiply(u, v)+[0]*(2*k-1)
    for i in range(2*k-2, k-1, -1):
        a = out[i] % modulus
        for j, b in enumerate(lag):
            out[i-j-1] += a*b
    return tuple(x % modulus for x in out[:k])


def power_mod(base, n, lag, modulus):
    require(n >= 0 and modulus > 1)
    ans = (1,)+(0,)*(len(lag)-1)
    # In order one the residue of X is the lag itself.
    if len(lag) == 1 and tuple(base) == (0, 1):
        base = (lag[0] % modulus,)
    while n:
        if n & 1:
            ans = quotient_product(ans, base, lag, modulus)
        base = quotient_product(base, base, lag, modulus)
        n //= 2
    return ans


def evaluate_mod(lag, initial, n, modulus):
    poly = power_mod((0,1), n, lag, modulus)
    return sum(a*b for a,b in zip(poly, initial)) % modulus


def valuation(x, p):
    require(x != 0)
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def candidates(lag, initial, end):
    """Deterministic covering list through the inclusive nonnegative bound end.

    The only possible zeros are the returned candidates and the progressions.
    Each progression is identically zero. A candidate need not be a zero.
    The input horizon is in binary. The algorithm is not a fast heuristic
    for arbitrary degree or for the large general number-theoretic cutoff.
    """
    require(type(end) is int and end >= 0)
    require(len(lag) == len(initial) and len(lag) > 0)
    require(all(type(x) is int for row in (lag,initial) for x in row))
    lag, initial = minimize(lag, initial)
    nu = len(lag)-len(trimmed(lag))
    points = [i for i in range(min(nu, end+1)) if not initial[i]]
    progressions = []
    summary = {"candidates": points, "progressions": progressions, "end": end}
    if nu > end:
        return summary
    lag, initial = trimmed(lag), initial[nu:]
    k = len(lag)
    if not k:
        progressions.append((nu, 1))
        return summary
    p, L = split_prime(lag)
    data = terms(lag, initial, k*L)
    summary.update(prime=p, step=L, max_width=0, levels=0)
    for a in range(min(L, end-nu+1)):
        start = nu+a
        section = data[a::L]
        if not any(section):
            progressions.append((start, L))
            continue
        last = (end-start)//L
        depth, radix = 0, 1
        while radix <= last:
            radix *= p
            depth += 1
        m0 = min(valuation(x,p) for x in section if x)
        mod = p**(m0+k*depth+1)
        pivot = power_mod((0,1), a, lag, mod)
        step = power_mod((0,1), L, lag, mod)
        require(tuple(x % p for x in step) == (1,)+(0,)*(k-1))
        nodes = [(0,pivot,k-1)]
        radix = 1
        for h in range(depth):
            if not nodes:
                break
            nxt = []
            children = {}
            diff = (step[0]-1,)+step[1:]
            total = 0
            for z, base, budget in nodes:
                q = base
                ds = []
                for i in range(k):
                    ds.append(sum(x*y for x,y in zip(q,initial)) % mod)
                    if i < k-1:
                        q = quotient_product(q, diff, lag, mod)
                require(any(ds), "insufficient modular precision")
                order = min(valuation(x,p) for x in ds if x)
                require(order <= m0+h*k)
                small = [x//(p**order) % p for x in ds]
                deg = max(i for i, x in enumerate(small) if x)
                require(deg <= budget)
                total += deg
                if not deg:
                    continue
                count = 0
                for c in range(p):
                    if z+radix*c > last:
                        break
                    if not small[0]:
                        # Pass the parent degree, checking the sharper
                        # total degree bound and total width at every level.
                        if c not in children:
                            children[c] = power_mod(step, c, lag, mod)
                        child = quotient_product(base, children[c], lag, mod)
                        nxt.append((z+radix*c, child, deg))
                        count += 1
                    small = [(x+y) % p for x,y in zip(small,small[1:]+[0])]
                require(count <= deg)
            require(len(nxt) <= total <= k-1)
            nodes = nxt
            summary["max_width"] = max(summary["max_width"], len(nodes))
            summary["levels"] = max(summary["levels"], h+1)
            radix *= p
            if h+1 < depth and nodes:
                step = power_mod(step, p, lag, mod)
        points.extend(start+L*z for z,_,_ in nodes)
    points.sort()
    return summary


def screen(lag, initial, cover, moduli, direct_count=128):
    """Use only exact exclusions. Return undecided candidates explicitly."""
    table = terms(lag, initial, direct_count)
    accepted, unresolved, discarded = [], [], []
    for n in cover["candidates"]:
        if n < len(table):
            if table[n] == 0:
                accepted.append(n)
            else:
                discarded.append((n, 0))
            continue
        for p in moduli:
            if evaluate_mod(lag, initial, n, p):
                discarded.append((n,p))
                break
        else:
            unresolved.append(n)
    return {"points": accepted, "progressions": cover["progressions"],
            "end": cover["end"], "unresolved": unresolved, "discarded": discarded,
            "complete_through_bound": not unresolved}


def positive_tail(lag, values):
    k = len(lag)
    return (any(lag) and min(lag) >= 0
            and (min(values[-k:]) > 0 or max(values[-k:]) < 0))


def dominated(plan, parts, first):
    """Integer-base dominance certificate for all m >= first."""
    if first < 1:
        return False
    s, trace = plan["modes"], plan["traces"]
    f = root_annihilator(trace, s)
    roots = integer_roots(f)+[-x for x in integer_roots(
        [c*(-1)**i for i, c in enumerate(f)])]
    if len(roots) != s or len(set(map(abs, roots))) != s:
        return False
    weights = solve([[x**i for x in roots] for i in range(s)], trace[:s])
    polys = []
    for beta, w in zip(roots, weights):
        p = trimmed([w*sum(row[i]*beta**j for j, row in enumerate(parts)
                           if i < len(row))
                     for i in range(max(map(len, parts)))])
        if p:
            polys.append((abs(beta), p))
    require(polys)
    polys.sort(reverse=True)
    a, f = polys[0]
    if first*abs(f[-1]) <= 2*sum(map(abs, f[:-1])):
        return False
    if len(polys) == 1:
        return True
    b = polys[1][0]
    height = sum(abs(c) for _, p in polys[1:] for c in p)
    e = max(0, max(len(p)-len(f) for _, p in polys[1:]))
    return (a*first**e >= b*(first+1)**e and
            abs(f[-1])*a**first > 2*height*b**first*first**e)


def return_period(lag, p, cap):
    """Find a bounded L with x^L=1 mod (p, characteristic polynomial)."""
    k = len(lag)
    if lag[-1] % p == 0:
        return None
    one = [1]+[0]*(k-1)
    v = one[:]
    for L in range(1, cap+1):
        leading = v[-1]
        v = [(x+leading*c) % p for x, c in zip([0]+v[:-1], reversed(lag))]
        if v == one:
            return L
    return None


def mirrored(lag, initial):
    # u[-j] * D^j = u[j] on the bilateral extension. Both sides
    # satisfy the same recurrence if the polynomial is D-reciprocal.
    k = len(lag)
    lead = -lag[-1]
    if not lead or initial[0]:
        return False
    lo, hi = 1, abs(lead)**2
    while lo < hi:
        mid = (lo+hi)//2
        if mid**k < lead**2:
            lo = mid+1
        else:
            hi = mid
    D = lo
    f = [-x for x in reversed(lag)]+[1]
    if any(f[k-i]*D**(k-i) != f[i]*lead for i in range(k+1)):
        return False
    w = list(map(Q, initial))
    for j in range(1, k):
        a = (w[-1]-sum(x*y for x, y in zip(lag[:-1], reversed(w[:-1]))))/lag[-1]
        if a*D**j != initial[j]:
            return False
        w = [a]+w[:-1]
    return True


def lifted_budget(samples, p):
    # For p odd, j-v_p(j!) >= (j+1)/2 for j>=1. Stop after j=5
    # if some divided difference has valuation at most 3.
    require(len(samples) == 6 and p >= 3)
    v = []
    row = list(samples)
    for j in range(6):
        x = row[0]
        if x == 0:
            power = 7
        else:
            power = 0
            while x % p == 0:
                x //= p
                power += 1
        if j >= p:  # exactly one factor p in j! here
            power -= 1
        v.append(power)
        row = [y-x for x, y in zip(row, row[1:])]
    best = min(v)
    return max(i for i, t in enumerate(v) if t == best) if best <= 3 else None


def sieve(lag, initial, known, period_cap=2048, merge_cap=65536):
    """Exclude all remaining terms by finite modular and p-adic tests, if possible."""
    g = gcd(*initial)
    require(g > 0)
    initial = [x//g for x in initial]
    mirror = mirrored(lag, initial)
    unresolved, period, proof = {0}, 1, []
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        L = return_period(lag, p, period_cap)
        if L is None:
            continue
        x = terms(lag, initial, 6*L, p**7)
        found = {}
        for m in known:
            found[m % L] = found.get(m % L, 0)+1
        keep = set()
        for i in range(L):
            if x[i] % p:
                continue
            r = lifted_budget(x[i::L], p)
            if r is not None and (r <= found.get(i, 0)
                                  or (i == 0 and mirror and r <= 2)):
                continue
            keep.add(i)
        if len(keep) == L:
            continue
        common = lcm(period, L)
        if not keep:
            unresolved = set()
        elif common <= merge_cap:
            unresolved = {i for i in range(common)
                          if i % period in unresolved and i % L in keep}
        else:
            continue
        proof.append((p, L, len(keep)))
        if not unresolved:
            return proof
        period = common
    return None


def zero_set(lag, initial, scan=128):
    """Compute a union of isolated indices and infinite arithmetic progressions.

    scan is a per-section work cap, or None for the mathematical exhaustive
    algorithm. Only pass None if the potentially infeasible bound is intended.
    If complete is false, any listed points and progressions are still proved.
    """
    require(isinstance(lag, (list, tuple)) and isinstance(initial, (list, tuple)))
    require(0 < len(lag) == len(initial))
    require(all(type(x) is int for row in (lag, initial) for x in row))
    require(scan is None or (type(scan) is int and scan >= 1))
    lag, initial = minimize(lag, initial)
    k = len(lag)
    if not k:
        return {"complete": True, "order": 0, "roots": 0, "period": 1,
                "points": [], "progressions": [(0, 1)], "sections": []}
    plan = trace_polys(lag, initial)
    q, s, step = plan["roots"], plan["modes"], plan["step"]
    points = {i for i, x in enumerate(initial[:plan["offset"]]) if not x}
    infinite = [] if s else [(k, 1)]
    sections = []
    for a, rows in enumerate(plan["tables"]):
        start = plan["offset"]+a
        record = {"start": start, "step": step}
        sections.append(record)
        common, parts = common_factor(rows)
        if not common:
            infinite.append((start, step))
            record["proof"] = "zero polynomial table"
            continue
        common_roots = integer_roots(common)
        record["common_roots"] = common_roots
        points.update(start+step*m for m in common_roots)
        if s == 1:
            record["proof"] = "single mode"
            continue
        c, v = residual(plan, parts)
        require(c)
        stop = max(128 if scan is None else scan, len(c))
        vals = terms(c, v, stop)
        roots = {i for i, x in enumerate(vals) if not x}
        points.update(start+step*m for m in roots)
        record["tested"] = stop
        if positive_tail(c, vals):
            record["proof"] = "invariant sign"
        elif dominated(plan, parts, stop):
            record["proof"] = "integer dominance"
        elif (cert := sieve(c, v, roots)):
            record["proof"] = "modular"
            record["filters"] = cert
        else:
            bound = last_mixed_bound(lag, step, q, rows)
            if scan is not None and in_bound(stop, bound):
                record["proof"] = "unresolved"
                record["next_index"] = start+step*stop
                continue
            # The formal finite fallback. Never expand the tower.
            state = vals[-len(c):]
            while in_bound(stop, bound):
                x = sum(a*b for a, b in zip(c, reversed(state)))
                if not x:
                    points.add(start+step*stop)
                state = state[1:]+[x]
                stop += 1
            record["tested"] = stop
            record["proof"] = "height bound"
    return {"complete": all(x["proof"] != "unresolved" for x in sections),
            "order": k, "roots": q, "period": step, "points": sorted(points),
            "progressions": infinite, "sections": sections}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", type=int, default=128,
                        help="residual prefix per section, at least its recurrence order")
    parser.add_argument("--through", type=int,
                        help="instead list and screen candidates through this inclusive horizon")
    args = parser.parse_args()
    data = json.load(sys.stdin)
    if args.through is None:
        ans = zero_set(data["lag"], data["initial"], args.scan)
        ok = ans["complete"]
    else:
        lag, init = data["lag"], data["initial"]
        cover = candidates(lag, init, args.through)
        ans = screen(lag, init, cover, [65537, 1000000007, 1000000009], args.scan)
        ans["cover"] = cover
        ok = ans["complete_through_bound"]
    print(json.dumps(ans, indent=2))
    sys.exit(0 if ok else 2)
