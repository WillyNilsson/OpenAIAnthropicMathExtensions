#!/usr/bin/env python3
"""Independent exact checks for the dephased-Bell finite formation problem.

No numerical optimizer or original Python module is imported. Certificate
decimal literals are read as exact rationals. The Krawtchouk matrix is built
from its defining binomial expansion, independently of the original recurrence.

Example:
  python verify_bell_certificates.py --certificates research_kit/coin-certs.json

The output certifies finite LP bounds, not the analytic asymptotic formula.
Only Python's standard library is needed.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import comb
from pathlib import Path
import platform
import sys

if sys.flags.optimize:
    raise SystemExit("Run with assertions enabled")


def pi_interval(terms: int = 55) -> tuple[Q, Q]:
    """Machin's formula and explicit alternating-series remainders."""
    def atan_bounds(d: int) -> tuple[Q, Q]:
        value = sum((Q((-1)**k, (2*k+1)*d**(2*k+1))
                     for k in range(terms)), Q(0))
        after = value + Q((-1)**terms, (2*terms+1)*d**(2*terms+1))
        return min(value, after), max(value, after)
    a_lo, a_hi = atan_bounds(5)
    b_lo, b_hi = atan_bounds(239)
    return 16*a_lo-4*b_hi, 16*a_hi-4*b_lo


def target_interval(n: int) -> tuple[list[Q], Q]:
    pi_lo, pi_hi = pi_interval()
    p_lo, p_hi = Q(1, 2)+1/pi_hi, Q(1, 2)+1/pi_lo
    denominator = 10**40
    p = Q((p_lo*denominator).__floor__(), denominator)
    delta = p_hi-p
    assert 0 < p <= p_lo <= p_hi < 1
    law = [comb(n, j)*p**j*(1-p)**(n-j) for j in range(n+1)]
    assert sum(law) == 1
    # Independent Bernoulli couplings bound total variation by n*delta.
    return law, n*delta


def coefficient(n: int, r: int, j: int) -> int:
    """[z^r] (1+z)^j (1-z)^(n-j), computed by expansion."""
    return sum((-1)**(r-a)*comb(j, a)*comb(n-j, r-a)
               for a in range(max(0, r-(n-j)), min(r, j)+1))


def certificate_bounds(cert: dict) -> tuple[Q, Q]:
    n, k = cert['n'], cert['k']
    rank = 1 << k
    K = [[coefficient(n, r, j) for j in range(n+1)]
         for r in range(n+1)]
    p, perturbation = target_interval(n)
    q = [Q(x) for x in cert['q']]
    assert len(q) == n+1 and min(q) >= 0
    Kq = [sum((Q(a)*b for a, b in zip(row, q)), Q(0)) for row in K]
    scale = max(Q(1), sum(q), sum(map(abs, Kq))/rank)
    q = [v/scale for v in q]
    Kq = [v/scale for v in Kq]
    assert sum(q) <= 1 and sum(map(abs, Kq)) <= rank
    upper_error = 1-sum(min(a, b) for a, b in zip(p, q))+perturbation

    z = [Q(x)/rank for x in cert['z']]
    assert len(z) == n+1
    dual_field = [sum((K[r][j]*z[r] for r in range(n+1)), Q(0))
                  for j in range(n+1)]
    lam = max(Q(0), Q(cert['lam']), -min(dual_field))
    assert lam >= 0 and all(lam+h >= 0 for h in dual_field)
    overlap_cap = (sum((a*max(Q(0), 1-lam-h)
                        for a, h in zip(p, dual_field)), Q(0))
                   + lam + rank*max(map(abs, z)))
    lower_error = max(Q(0), 1-overlap_cap-perturbation)
    upper_error = min(Q(1), upper_error)
    assert lower_error <= upper_error
    return lower_error, upper_error


def walsh(q: list[Q]) -> list[Q]:
    return [sum((v*((-1)**((u&s).bit_count())) for s, v in enumerate(q)), Q(0))
            for u in range(len(q))]


def completion_checks() -> dict:
    """Exact scalar eigenvalue checks of the physical completion.

    On equal-word vectors, X has eigenvalues q_s. On each off-diagonal
    word pair its transpose has eigenvalues +/-|hat(q)(u)|/D. These
    checks verify all relevant matrix inequalities through those blocks.
    Boundary cases include zero law, uniform law, B<1, B=1, and B>1.
    """
    cases = 0
    branches = {'below_one': 0, 'at_one': 0, 'above_one': 0, 'uniform': 0}
    for d in (2, 4, 8):
        templates = [[Q(0)]*d, [Q(1, d)]*d, [Q(1, 2*d)]*d]
        for den in (1, 2, 3, 5):
            templates.append([Q(1, den)]+[Q(0)]*(d-1))
        for seed in range(1, 13):
            weights = [((j+1)*(seed+3)+j*j) % 17 for j in range(d)]
            mass = Q((seed % 7)+1, 8)
            templates.append([mass*w/sum(weights) for w in weights])
        for q in templates:
            alpha = sum(q)
            hats = walsh(q)
            B = sum(map(abs, hats))
            assert Q(0) <= alpha <= 1 and B >= alpha
            assert max(q) <= B/d
            rank = max(1, -((-B.numerator)//B.denominator))
            for M in (rank, rank+1):
                assert B <= M
                if B < 1:
                    # Completion has transpose blocks |a|I+aF and a
                    # nonnegative product-state filler of mass 1-B.
                    assert 1-B >= 0
                    for a in hats[1:]:
                        assert abs(a)+a >= 0 and abs(a)-a >= 0
                    branches['below_one'] += 1
                elif B == alpha:
                    assert B == alpha == 1
                    assert all(x == 0 for x in hats[1:])
                    branches['uniform'] += 1
                else:
                    lam = (1-alpha)/(B-alpha)
                    assert 0 <= lam <= 1
                    assert 1-M*lam <= (1-lam)*alpha
                    # Eigenvalues of T and MT-Y on the equal-word space.
                    Tdiag = [(1-lam)*alpha/d+lam*x for x in q]
                    assert min(Tdiag) >= 0
                    assert min(M*t-x for t, x in zip(Tdiag, q)) >= 0
                    # On the two-word sectors: T=|a|I, Y=lam|a|I.
                    assert all((M-lam)*abs(a) >= 0 for a in hats[1:])
                    # Absolute-value identity for Y^Gamma, both signs.
                    for a in hats[1:]:
                        a /= d
                        assert abs(lam*abs(a)+a) == abs(a)+lam*a
                        assert abs(lam*abs(a)-a) == abs(a)-lam*a
                    if M > 1:
                        ztrace = (M*B-1)/(M*M-1)
                        assert 0 <= ztrace <= 1
                    else:
                        assert B == 1
                    branches['at_one' if B == 1 else 'above_one'] += 1
                cases += 1
    return {'exact_completion_cases': cases, 'branches': branches}


def outward(value: Q, scale: int, upward: bool = False) -> int:
    x = value*scale
    return -((-x).__floor__()) if upward else x.__floor__()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificates', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    raw = args.certificates.read_bytes()
    certs = json.loads(raw, parse_float=Q)
    seen = set()
    records = []
    for cert in certs:
        n, k = cert['n'], cert['k']
        assert (n, k) not in seen
        seen.add((n, k))
        lo, hi = certificate_bounds(cert)
        assert 0 <= lo <= hi <= 1 and hi-lo < Q(1, 100000)
        records.append({'n': n, 'input_bell_pairs': k,
                        'lower_millionths': outward(lo, 10**6),
                        'upper_millionths': outward(hi, 10**6, True),
                        'width_upper_1e12': outward(hi-lo, 10**12, True)})
    assert all((64, k) in seen for k in range(32, 46))
    pi_lo, pi_hi = pi_interval()
    assert 2**45 < (1+2/pi_hi)**64 <= (1+2/pi_lo)**64 < 2**46
    report = {'status': 'PASS', 'python': platform.python_version(),
              'arithmetic': 'fractions.Fraction; decimal literals interpreted exactly',
              'certificate_sha256': hashlib.sha256(raw).hexdigest(),
              'finite_certificate_count': len(records),
              'exact_preparation_n64_min_input_bell_pairs': 46,
              **completion_checks(), 'finite_bounds': records,
              'scope': 'Finite rational LP bounds and exact scalar completion blocks; no analytic asymptotic verification.'}
    text = json.dumps(report, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text)


if __name__ == '__main__':
    main()
