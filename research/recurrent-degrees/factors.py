"""Produce checkable sufficient conditions for the degree of one signed range.

Input format as in content.py. A missing growth certificate or a failed
sufficient test is inconclusive. The finite computations are separate from
the Lean proofs. Coefficients and polynomials are in increasing degree.
"""
from fractions import Fraction
from math import comb, lcm
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from content import analyze, terms


def divide(p, b):
    """Quotient by X-b and remainder."""
    q = [0] * (len(p)-1)
    carry = 0
    for i in range(len(p)-1, 0, -1):
        carry = carry*b + p[i]
        q[i-1] = carry
    return q, carry*b + p[0]


def split(p):
    """All nonnegative integer roots with multiplicities, or None.

    If p splits this way, the largest root is the first nonnegative
    integer t with p(t+X) coefficientwise nonnegative. This condition
    is monotone. Test exact division even for nonsplit inputs.
    """
    roots = []
    while len(p) > 1:
        low, high = -1, 1 + max(map(abs, p[:-1]))
        while high - low > 1:
            t = (high+low)//2
            if all(sum(comb(i, j)*p[i]*t**(i-j) for i in range(j, len(p))) >= 0
                   for j in range(len(p))):
                high = t
            else:
                low = t
        p, rem = divide(p, high)
        if rem:
            return None
        roots.append(high)
    return roots[::-1]


def multiplicity(p, b):
    count = 0
    while len(p) > 1:
        p, rem = divide(p, b)
        if rem:
            break
        count += 1
    return count


def certificate(initial, c, rates, k):
    """Direct evaluation of Extensions.Growth.Certificate."""
    if not rates or rates[0] < 1:
        return None
    r = len(c)
    v = terms(initial[:r], c, k+1+len(rates)+r)[k:]
    first = []
    for b in [1, *rates]:
        v = [y-b*x for x, y in zip(v, v[1:])]
        first.append(v[0])
    if first[0] <= 0 or min(first) < 0 or any(v):
        return None
    return {"start": k, "rates": rates, "first_differences": first[:-1], "residual": v}


def readings(initial, c, roots):
    """Solve the Hankel systems for the readings used by the tests.

    Each returned row gives scale*v(n) = sum(weights[j]*u(n+j)).
    The first r matches suffice since the targets solve the same equation.
    """
    r = len(c)
    u = terms(initial[:r], c, 2*r)
    targets = {}
    if roots.count(1) >= 2:
        targets["n"] = list(range(r))
    if roots.count(1) >= 3:
        targets["n^2"] = [i*i for i in range(r)]
    for b in sorted(set(roots) - {0, 1}):
        targets[f"{b}^n"] = [b**i for i in range(r)]
        if roots.count(b) >= 2:
            targets[f"n*{b}^n"] = [i*b**i for i in range(r)]
    if not targets:
        return {}
    matrix = [list(map(Fraction, u[i:i+r]+[v[i] for v in targets.values()]))
              for i in range(r)]
    for j in range(r):
        pivot = next((i for i in range(j, r) if matrix[i][j]), None)
        if pivot is None:
            raise ArithmeticError("singular minimal Hankel matrix")
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        matrix[j] = [x/matrix[j][j] for x in matrix[j]]
        for i in range(r):
            if i != j and matrix[i][j]:
                matrix[i] = [x-matrix[i][j]*y for x, y in zip(matrix[i], matrix[j])]
    out = {}
    for j, (name, v) in enumerate(targets.items(), start=r):
        column = [row[j] for row in matrix]
        scale = lcm(*(x.denominator for x in column))
        weights = [int(x*scale) for x in column]
        if any(sum(w*u[i+l] for l, w in enumerate(weights)) != scale*x for i, x in enumerate(v)):
            raise ArithmeticError("invalid shift reading")
        out[name] = {"scale": scale, "weights": weights}
    return out


def classify(initial, coefficients):
    report = analyze(initial, coefficients)
    c = report["minimal_coefficients"]
    p = [-v for v in c] + [1]
    roots = split(p)
    report["nonnegative_integer_splitting"] = roots
    if not roots:
        return report
    # Ignore the transient, and remove one 1 because we start with Δu.
    rates = [b for b in roots if b]
    if 1 in rates:
        rates.remove(1)
    # A bounded search for a witness. Failure never proves nongrowth.
    for offset in (0, 1, 2, 4, 8, 16, 32, 64, 128):
        cert = certificate(initial, c, rates, roots.count(0)+offset)
        if cert:
            break
    else:
        return report
    # Strict integer growth makes this a safe, possibly loose, record time.
    k = cert["start"]
    prefix = terms(initial, coefficients, k+1)
    cert["record_from"] = k + max(0, max([0]+[v+1 for v in prefix[:k]])-prefix[k])
    report["growth_certificate"] = cert
    report["shift_readings"] = readings(initial, c, roots)
    simple = {b for b in roots if b >= 2}
    double = sorted(b for b in simple if multiplicity(p, b) >= 2)
    ones = multiplicity(p, 1)
    theorem = None
    if ones >= 3:
        theorem = "Factors.triple"
    elif ones >= 2 and double:
        theorem = "Factors.indexed_weighted"
    elif ones >= 2 and {2, 3} <= simple:
        theorem = "Factors.indexed"
    if theorem:
        report.update(theorem="Extensions."+theorem,
                      conclusion="true arithmetic, a noncomputable fixed query")
    elif double:
        report["weighted_base"] = double[0]
        if report["unbounded_common_tail_divisors"]:
            report.update(theorem="Extensions.Factors.weighted_bounds",
                          conclusion="two jumps using the separate FixedQuery.Tarski lower bound")
        else:
            report.update(theorem="Extensions.Factors.weighted",
                          conclusion="at least two jumps using the separate FixedQuery.Tarski lower bound")
    elif {2, 3} <= simple:
        report.update(theorem="Extensions.OneJump.growing_lower",
                      conclusion="at least one jump")
    return report


if __name__ == "__main__":
    try:
        data = json.load(sys.stdin)
        print(json.dumps(classify(data["initial"], data["coefficients"]), indent=2))
    except (ValueError, KeyError, TypeError) as error:
        sys.exit(f"Invalid recurrence input ({error})")
