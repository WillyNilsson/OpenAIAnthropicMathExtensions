#!/usr/bin/env python3
"""Exact polynomial observations of rational affine orbits -> integer LRS.

Original research infrastructure. Mathematical work: ChatGPT, directed by
Willy Nilsson. This file contains no copied Alpöge proof source.

The output is a certificate-producing reduction, not a practical implementation
of the enormous general Skolem bound. Run this file to reproduce the examples.
Only SymPy is required.
"""

from __future__ import annotations

from dataclasses import dataclass
from math import lcm
from pathlib import Path
import json

import sympy as sp


def exponents(n: int, degree: int):
    """All multi-indices of total degree at most degree, deterministically."""
    def fixed(dim: int, total: int):
        if dim == 0:
            if total == 0:
                yield ()
            return
        for first in range(total + 1):
            for tail in fixed(dim - 1, total - first):
                yield (first,) + tail
    for total in range(degree + 1):
        yield from fixed(n, total)


def denominator_lcm(values) -> int:
    q = 1
    for value in values:
        value = sp.Rational(value)
        q = lcm(q, int(value.q))
    return q


def integer_matrix(matrix: sp.Matrix) -> sp.Matrix:
    if any(not entry.is_Integer for entry in matrix):
        raise ValueError("Expected an exact integer matrix")
    return matrix


def monomial(x, exponent):
    return sp.prod(xi ** ei for xi, ei in zip(x, exponent))


@dataclass
class RecurrenceCertificate:
    basis: list
    lift: sp.Matrix
    integral_lift: sp.Matrix
    initial_lift: sp.Matrix
    observation: sp.Matrix
    scale_dynamic: int
    scale_initial: int
    scale_observation: int
    characteristic_polynomial: sp.Poly
    recurrence_polynomial: sp.Poly
    coefficients_newest_first: list[int]
    initial_values: list[int]
    certificates: dict[str, bool]

    def as_dict(self):
        size = len(self.coefficients_newest_first)
        height = max([abs(x) for x in self.coefficients_newest_first + self.initial_values] + [0])
        return {
            "lift_dimension": self.integral_lift.rows,
            "recurrence_order": size,
            "basis_exponents": self.basis,
            "integer_transition": [list(map(int, row)) for row in self.integral_lift.tolist()],
            "integer_initial_lift": list(map(int, self.initial_lift)),
            "integer_observation": list(map(int, self.observation)),
            "positive_scales": {
                "dynamic_q": self.scale_dynamic,
                "initial_s": self.scale_initial,
                "observation_r": self.scale_observation,
            },
            "identity": "v[n] = r * s * q**n * p(x[n])",
            "characteristic_polynomial": str(self.characteristic_polynomial.as_expr()),
            "recurrence_polynomial": str(self.recurrence_polynomial.as_expr()),
            "coefficients_newest_first": self.coefficients_newest_first,
            "initial_values": self.initial_values,
            "SkolemProblem_input": {"N": size, "M": height},
            "certificates": self.certificates,
        }


def matrix_polynomial(poly: sp.Poly, matrix: sp.Matrix) -> sp.Matrix:
    out = sp.zeros(matrix.rows)
    identity = sp.eye(matrix.rows)
    for coefficient in poly.all_coeffs():
        out = out * matrix + coefficient * identity
    return out


def compile_orbit(A, b, x0, variables, polynomial) -> RecurrenceCertificate:
    """Compile p(x[n]) for x[n+1]=A*x[n]+b, using exact rational arithmetic.

    Cayley-Hamilton proves the recurrence for every n. A smaller recurrence is
    certified on an entire length-N Krylov span, not merely guessed from terms.
    No invertibility, diagonalizability, or nonzero eigenvalue hypothesis occurs.
    """
    A, b, x0 = sp.Matrix(A), sp.Matrix(b), sp.Matrix(x0)
    variables = tuple(variables)
    m = len(variables)
    if A.shape != (m, m) or b.shape != (m, 1) or x0.shape != (m, 1):
        raise ValueError("Inconsistent affine-system dimensions")
    if any(not v.is_Rational for v in list(A) + list(b) + list(x0)):
        raise ValueError("This compiler accepts rational data only")
    p = sp.Poly(polynomial, *variables, domain=sp.QQ)
    degree = 0 if p.is_zero else int(p.total_degree())
    basis = list(exponents(m, degree))
    substitutions = dict(zip(variables, A * sp.Matrix(variables) + b))
    basis_polys = [monomial(variables, e) for e in basis]
    lift = sp.Matrix([
        [sp.Poly(q.subs(substitutions, simultaneous=True), *variables, domain=sp.QQ).coeff_monomial(e)
         for e in basis]
        for q in basis_polys
    ])
    y0 = sp.Matrix([q.subs(dict(zip(variables, x0))) for q in basis_polys])
    observation = sp.Matrix([p.coeff_monomial(e) for e in basis])
    q = denominator_lcm(lift)
    s = denominator_lcm(y0)
    r = denominator_lcm(observation)
    B = integer_matrix(q * lift)
    w0 = integer_matrix(s * y0)
    a = integer_matrix(r * observation)
    N = B.rows
    t = sp.Symbol("t")
    charpoly = sp.Poly(B.charpoly(t).as_expr(), t, domain=sp.ZZ)
    krylov_vectors = []
    w = w0
    samples = []
    for j in range(2 * N + 1):
        if j < N:
            krylov_vectors.append(w)
        samples.append(int((a.T * w)[0]))
        w = B * w
    krylov = sp.Matrix.hstack(*krylov_vectors)

    if all(v == 0 for v in samples[:N]):
        recur = sp.Poly(t, t, domain=sp.ZZ)
    else:
        recur = charpoly
        for k in range(1, N + 1):
            lhs = sp.Matrix([[samples[i + j] for j in range(k)] for i in range(N)])
            rhs = sp.Matrix([samples[i + k] for i in range(N)])
            unknowns = sp.symbols(f"c0:{k}")
            solutions = sp.linsolve((lhs, rhs), unknowns)
            if solutions is sp.EmptySet or not solutions:
                continue
            coeffs = next(iter(solutions))
            free = set().union(*(c.free_symbols for c in coeffs))
            coeffs = [sp.simplify(c.subs({v: 0 for v in free})) for c in coeffs]
            if any(not c.is_Integer for c in coeffs):
                continue
            candidate = sp.Poly(t ** k - sum(c * t ** j for j, c in enumerate(coeffs)), t, domain=sp.ZZ)
            if a.T * matrix_polynomial(candidate, B) * krylov == sp.zeros(1, N):
                recur = candidate
                break

    k = recur.degree()
    newest = [-int(recur.nth(k - 1 - i)) for i in range(k)]
    certificates = {
        "affine_monomial_substitution_identity": all(
            sp.expand(bp.subs(substitutions, simultaneous=True) -
                      sum(lift[i, j] * basis_polys[j] for j in range(N))) == 0
            for i, bp in enumerate(basis_polys)
        ),
        "observation_polynomial_identity": sp.expand(
            sum(observation[j] * basis_polys[j] for j in range(N)) - p.as_expr()
        ) == 0,
        "cayley_hamilton_exact_matrix_identity": matrix_polynomial(charpoly, B) == sp.zeros(N),
        "reduced_recurrence_entire_krylov_span":
            a.T * matrix_polynomial(recur, B) * krylov == sp.zeros(1, N),
        "all_exported_data_integral": all(v.is_Integer for v in list(B) + list(w0) + list(a)),
    }
    if not all(certificates.values()):
        raise ArithmeticError("A symbolic reduction certificate failed")
    return RecurrenceCertificate(basis, lift, B, w0, a, q, s, r, charpoly, recur,
                                 newest, samples[:k], certificates)


def recurrence_terms(coefficients_newest_first, initial_values, count):
    """Match the reversal convention of SkolemProblem.recStep exactly."""
    order = len(coefficients_newest_first)
    values = list(initial_values)
    while len(values) < count:
        values.append(sum(coefficients_newest_first[j] * values[-1-j] for j in range(order)))
    return values[:count]


def parity_exception_automaton():
    """Canonical binary words for even digit parity OR the exceptional index 2."""
    states = [(parity, prefix) for parity in range(2) for prefix in range(4)]
    # Prefix states: empty, '1', '10', mismatch.
    prefix_step = {0: {0: 3, 1: 1}, 1: {0: 2, 1: 3}, 2: {0: 3, 1: 3}, 3: {0: 3, 1: 3}}
    ids = {state: i for i, state in enumerate(states)}
    return {
        "base": 2,
        "word_convention": "canonical most-significant-digit first, zero represented by '0'",
        "states": states,
        "initial_state": ids[(0, 0)],
        "accepting_states": [ids[(p, q)] for p, q in states if p == 0 or q == 2],
        "transitions": [[ids[(p ^ digit, prefix_step[q][digit])] for digit in (0, 1)] for p, q in states],
    }


def accepts(machine, n):
    state = machine["initial_state"]
    for char in bin(n)[2:]:
        state = machine["transitions"][state][int(char)]
    return state in machine["accepting_states"]


def run_examples():
    x, y = sp.symbols("x y")
    examples = [
        ("affine_two_hits", [[1]], [1], [0], (x,), (x-5)*(x-9)),
        ("rational_affine", [[sp.Rational(1, 2)]], [sp.Rational(1, 3)], [0], (x,), x-sp.Rational(7, 12)),
        ("singular_transient", [[0, 0], [0, 2]], [0, 1], [1, 0], (x, y), x),
        ("simultaneous_polynomial_equalities", [[1, 0], [0, 2]], [1, 0], [0, 1], (x, y), (x-3)**2+(y-8)**2),
        ("two_qubit_schmidt_rank", [[sp.Rational(3, 5), sp.Rational(-4, 5)],
                                    [sp.Rational(4, 5), sp.Rational(3, 5)]], [0, 0], [1, 0], (x, y), x*y),
    ]
    results = {}
    for name, A, b, x0, variables, p in examples:
        cert = compile_orbit(A, b, x0, variables, p)
        values = recurrence_terms(cert.coefficients_newest_first, cert.initial_values, 80)
        state = sp.Matrix(x0)
        for n, value in enumerate(values):
            observed = sp.expand(p).subs(dict(zip(variables, state)))
            expected = cert.scale_observation * cert.scale_initial * cert.scale_dynamic ** n * observed
            if value != expected:
                raise ArithmeticError(f"Independent iteration mismatch: {name}, n={n}")
            state = sp.Matrix(A)*state + sp.Matrix(b)
        result = cert.as_dict()
        result["independent_direct_iteration_checks"] = len(values)
        result["zeros_in_checked_prefix"] = [n for n, value in enumerate(values) if value == 0]
        result["prefix_scope"] = "0 <= n < 80; the prefix check alone is not a zero-freeness proof"
        result["first_values"] = values[:12]
        results[name] = result

    machine = parity_exception_automaton()
    for n in range(4096):
        t = n.bit_count() % 2
        value = t * (9 * 2 ** n - 4 * 3 ** n)
        if accepts(machine, n) != (value == 0):
            raise ArithmeticError(f"Automatic-selector example mismatch at {n}")
    results["automatic_selector"] = {
        "sequence": "u[n] = parity(popcount_binary(n)) * (9*2**n - 4*3**n)",
        "exact_zero_set": "{n : binary popcount(n) is even} union {2}",
        "proof": "For n>=2, the bracket is 36*(2**(n-2)-3**(n-2)); it vanishes only at n=2. The n=0,1 cases are checked directly.",
        "checked_exact_indices": 4096,
        "automaton": machine,
        "zeros_below_64": [n for n in range(64) if accepts(machine, n)],
    }
    return results


if __name__ == "__main__":
    output = Path(__file__).with_name("orbit_recurrence_results.json")
    results = run_examples()
    output.write_text(json.dumps(results, indent=2) + "\n")
    for name, result in results.items():
        if name != "automatic_selector":
            print(f"{name}: lift={result['lift_dimension']}, recurrence={result['recurrence_order']}, "
                  f"all symbolic certificates pass, 80 direct-iteration checks")
    print("automatic_selector: 4096 exact comparisons pass")
    print(output)
