"""Interlace affine geometric branches, returning an equation and membership tests.

Input is a nonempty JSON list of rows [p,a,r,c] with p in {2,3}, a,r>0 and
c>=0. The i-th progression is a*p**(r*n)+c. Coefficients are oldest first.
Alternatively supply {"rows": [...], "modulus": m, "covered": [residues]}.
In this form all numbers in the listed classes also belong to the pool.
"""
import json
import sys


def prime_free(a, p):
    while a % p == 0:
        a //= p
    return a


def analyze(rows):
    if not isinstance(rows, list) or not rows:
        raise ValueError("expected at least one branch")
    for row in rows:
        if not isinstance(row, list) or len(row) != 4 or any(type(t) is not int for t in row):
            raise ValueError("expected four integers [p,a,r,c] per branch")
        p, a, r, c = row
        if p not in (2, 3) or min(a, r) < 1 or c < 0:
            raise ValueError("expected p in {2,3}, a,r positive and c nonnegative")
    width = len(rows)
    # E**width acts as a single shift on every individual progression.
    roots = {p**r for p, _, r, _ in rows}
    if any(c for _, _, _, c in rows):
        roots.add(1)
    poly = [1]
    for b in sorted(roots):
        out = [0] * (len(poly) + width)
        for i, t in enumerate(poly):
            out[i] -= b*t
            out[i+width] += t
        poly = out
    initial = [a*p**(r*n)+c for n in range(len(roots)) for p, a, r, c in rows]
    ceiling = max(c for _, _, _, c in rows)
    bases = sorted({row[0] for row in rows})
    tests = []
    for p in bases:
        _, a, r, c = max((row for row in rows if row[0] == p),
                         key=lambda row: prime_free(row[1], p))
        # Smaller than the uniform M used in Rays.read. Only the inequality
        # on p**(r*M) is needed by Rays.repeat_hit.
        bound = (p**(r*width) + 2)*(c+ceiling+1)
        m = 0
        while p**(r*m) <= bound:
            m += 1
        tests.append(dict(base=p, a=a, r=r, c=c, M=m, packet_size=width+1))
    return dict(initial=initial, coefficients=[-v for v in poly[:-1]], tests=tests,
                both_bases=len(bases) == 2)


def accepts(member, test, x):
    """Use only the unlabelled membership oracle on the supplied arguments."""
    p, a, r, c, m = [test[key] for key in ('base', 'a', 'r', 'c', 'M')]
    return x > 0 and any(all(member(x*a*p**(e+r*(m+k))+c)
                             for k in range(test['packet_size'])) for e in range(r))


def masked(rows, modulus, covered):
    """Split at the first repeat of the power residue, retaining uncovered rays.

    Each returned progression has only unmasked values. The unmasked tail
    differs from the original unmasked range by at most the 'prefix' values.
    """
    base = analyze(rows)
    if type(modulus) is not int or modulus < 1:
        raise ValueError("positive mask modulus required")
    if not isinstance(covered, list) or not all(type(x) is int and 0 <= x < modulus for x in covered):
        raise ValueError("covered must be a list of residues")
    mask = set(covered)
    prefix = set()
    clean = []
    for p, a, r, c in rows:
        first = {}
        y = 1 % modulus
        factor = pow(p, r, modulus)
        while y not in first:
            first[y] = len(first)
            y = y * factor % modulus
        start = first[y]
        period = len(first) - start
        for y, i in first.items():
            if (a*y+c) % modulus in mask:
                continue
            if i < start:
                prefix.add(a*p**(r*i)+c)
            else:
                clean.append([p, a*p**(r*i), r*period, c])
    bases = sorted({row[0] for row in clean})
    return dict(initial=base['initial'], coefficients=base['coefficients'],
                modulus=modulus, covered=sorted(mask), prefix=sorted(prefix),
                uncovered=clean, surviving_bases=bases,
                target={0: "addition alone", 1: "single power predicate",
                        2: "two power predicates"}[len(bases)])


def report(data):
    if isinstance(data, dict):
        if set(data) != {"rows", "modulus", "covered"}:
            raise ValueError("expected rows, modulus, covered")
        return masked(**data)
    return analyze(data)


if __name__ == '__main__':
    try:
        print(json.dumps(report(json.load(sys.stdin)), indent=2))
    except ValueError as exc:
        sys.exit(str(exc))
