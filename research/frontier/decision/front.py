"""Compile a matrix with up to three restricted columns into a target decider.

    from front import solver
    accepts = solver([[1, -3, 0], [0, 1, -1]], [0, 1], B=2)
    print(accepts([0, 8]), accepts([0, 9]))     # True False

Use Python 3.10+ and the local three.py. No external dependencies.
The matrix has at least one row. All its entries and all targets are integers.
Variables range over natural numbers including 0. S uses zero-based column
indices. Each selected variable must equal n*B**n for some n >= 0.

Preprocessing can be very expensive. The polynomial bound applies to queries
after compilation with the template fixed. This program imposes no trial cutoff.
Willy Nilsson directed the research. ChatGPT developed the proof and the code.
"""

from dataclasses import dataclass
from itertools import combinations, product
from math import gcd, lcm

from three import threshold_table


@dataclass(frozen=True, order=True)
class _Atom:
    """modulus zero requires a nonnegative form. Otherwise require divisibility.

    Each form lists the constant, target coefficients, restricted coefficients,
    and finally ordinary coefficients. Eliminate from the right.
    """
    form: tuple[int, ...]
    modulus: int = 0


def _reduce(atoms):
    """Return a canonical conjunction, or None on a constant contradiction."""
    kept = set()
    for atom in atoms:
        f, q = atom.form, atom.modulus
        scale = gcd(*f, q) or 1
        q //= scale
        f = tuple(x // scale for x in f)
        if q:
            f = tuple(x % q for x in f)
        if any(f[1:]):
            kept.add(_Atom(f, q))
        elif (f[0] != 0 if q else f[0] < 0):
            return None
    return tuple(sorted(kept))


def _choices(branch):
    """Candidate least witnesses T/a for the last ordinary variable."""
    # A surviving equality fixes the last variable outright. In particular
    # a dedicated slack variable needs no disjunction of possible values.
    weak = {atom.form for atom in branch if not atom.modulus}
    for f in weak:
        if f[-1] > 0 and tuple(-v for v in f) in weak:
            yield tuple(-v for v in f[:-1]), f[-1]
            return

    period = lcm(*(atom.modulus for atom in branch if atom.modulus))
    width = len(branch[0].form) - 1
    for value in range(period):
        yield (value,) + (0,) * (width - 1), 1

    # A least witness y >= period cannot be decreased by period, although
    # every congruence would be preserved. Some inequality a*y+R >= 0
    # therefore satisfies a>0 and 0 <= a*y+R < a*period.
    for atom in branch:
        a = atom.form[-1]
        if atom.modulus or a <= 0:
            continue
        tail = tuple(-x for x in atom.form[1:-1])
        for gap in range(a * period):
            yield (gap - atom.form[0],) + tail, a


def _project(branch):
    if not branch:
        yield ()
        return
    for numerator, denominator in _choices(branch):
        # T >= 0 and a divides T. Multiplying a congruence by a also
        # multiplies its modulus. This makes the substitution reversible.
        atoms = [_Atom(numerator), _Atom(numerator, denominator)]
        for atom in branch:
            weight = atom.form[-1]
            form = tuple(denominator * x + weight * y
                         for x, y in zip(atom.form[:-1], numerator))
            atoms.append(_Atom(form, atom.modulus * denominator))
        result = _reduce(atoms)
        if result is not None:
            yield result


def _prepare(branch, m, k, B):
    """Precompute the joint patterns for every nonempty high subset."""
    q = lcm(*(atom.modulus for atom in branch if atom.modulus))
    coeff = tuple(atom.form[m+1:] for atom in branch)
    for count in range(k, -1, -1):
        for high in combinations(range(k), count):
            low = tuple(i for i in range(k) if i not in high)
            if high:
                matrix = [tuple(row[i] for i in high) for row in coeff]
                patterns = threshold_table(B, matrix, q, count)
            else:
                patterns = {((0, 0),) * len(branch): None}
            small = tuple(tuple(row[i] for i in low) for row in coeff)
            yield high, low, small, patterns


def _match(branch, values, pattern):
    for atom, low, (sign, residue) in zip(branch, values, pattern):
        if atom.modulus:
            if (low + residue) % atom.modulus:
                return False
        elif sign < 0 or (sign == 0 and low < 0):
            return False
    return True


def _query(branch, tables, b, bounds, B):
    k = len(bounds)
    H = max([1] + [abs(t) for t in b])
    offsets = []
    for atom in branch:
        f = atom.form
        value = f[0] + sum(t * a for t, a in zip(b, f[1:]))
        offsets.append(value)
        H = max(H, abs(value) + sum(abs(a) for a in f[1+len(b):]))

    # Doubling selects D = O(log(H+2)) for fixed k and ensures the strict
    # separation needed for all rows, with H also bounding all finite caps.
    D = 1
    while (1 << D) <= H * (1 + k*D):
        D *= 2
    readings = [n * B**n for n in range(k*D + 1)]
    domains = [range(len(readings)) if cap is None else
               range(sum(y <= cap for y in readings)) for cap in bounds]
    for high, low, coeff, patterns in tables:
        # A capped value cannot be high since its magnitude is <= H < B**D.
        if any(bounds[i] is not None for i in high):
            continue
        for indices in product(*(domains[i] for i in low)):
            # Use the first cut after the largest chosen low index. Any later
            # admissible cut would only strengthen the lower bound on high ones.
            j = (max(indices, default=0) + D - 1) // D
            limit = (j+1) * D
            xs = tuple(readings[n] for n in indices)
            values = [c + sum(a*x for a, x in zip(row, xs))
                      for c, row in zip(offsets, coeff)]
            for pattern, cap in patterns.items():
                if cap is None or cap > limit:
                    if _match(branch, values, pattern):
                        return True
    return False


def solver(M, S, B=2):
    """Return accepts(b) deciding M x = b with columns S restricted to U_B."""
    M, S = tuple(tuple(row) for row in M), tuple(S)
    if type(B) is not int or B < 2 or not M:
        raise ValueError("use an integer base >= 2 and a nonempty matrix")
    m, d = len(M), len(M[0])
    if any(len(row) != d or any(type(a) is not int for a in row) for row in M):
        raise ValueError("expected a rectangular matrix of integers")
    if any(type(i) is not int or not 0 <= i < d for i in S):
        raise ValueError("invalid restricted column index")
    S = tuple(sorted(set(S)))
    k = len(S)
    if k > 3:
        raise ValueError("at most three distinct restricted columns are supported")
    order = S + tuple(i for i in range(d) if i not in S)
    initial = []
    for j, row in enumerate(M):
        params = (0,) * (j+1) + (-1,) + (0,) * (m-1-j)
        equation = params + tuple(row[i] for i in order)
        initial.extend((_Atom(equation), _Atom(tuple(-a for a in equation))))
    branches = {_reduce(initial)}
    for _ in range(d-k):
        branches = {child for parent in branches for child in _project(parent)}
    compiled = [(branch, tuple(_prepare(branch, m, k, B))) for branch in branches]

    def accepts(b):
        b = tuple(b)
        if len(b) != m or any(type(x) is not int for x in b):
            raise ValueError("expected one integer target per row")
        # Same-sign equations give optional upper bounds on some variables.
        bounds = [None] * k
        for row, target in zip(M, b):
            if all(x >= 0 for x in row):
                direction = 1
            elif all(x <= 0 for x in row):
                direction = -1
            else:
                continue
            if direction * target < 0:
                return False
            for i, col in enumerate(S):
                if row[col]:
                    cap = target // row[col]
                    bounds[i] = cap if bounds[i] is None else min(bounds[i], cap)
        return any(_query(branch, tables, b, bounds, B)
                   for branch, tables in compiled)
    return accepts
