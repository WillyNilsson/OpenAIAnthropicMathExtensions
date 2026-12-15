#!/usr/bin/env python3
"""Exact witnesses for the arithmetic-to-quantum-dynamics transfer.

Mathematical/technical work: ChatGPT, directed by Willy Nilsson.
Uses the accompanying original orbit compiler; imports no Alpoge proof source.
These are reduction certificates and worked examples, not an implementation of
the general Positivity/MSO oracle or a Lean proof of the complete transfer.
"""

from __future__ import annotations

import argparse
from itertools import combinations
import json
from pathlib import Path
import random

import sympy as sp

from orbit_compiler import compile_orbit, recurrence_terms


def encoded(matrix):
    return [[str(v) for v in row] for row in matrix.tolist()]


def l1(vector):
    return sum(abs(v) for v in vector)


def mixing_embedding(A, u, v):
    """u^T A^n v becomes a fixed-cutpoint effect on a uniformly mixing chain."""
    A, u, v = map(sp.Matrix, (A, u, v))
    d = A.rows
    assert d >= 1 and A.shape == (d, d) and u.shape == v.shape == (d, 1)
    assert all(x.is_Rational for x in list(A) + list(u) + list(v))
    m = d + 1
    one = sp.ones(m, 1)
    pi = one / m
    J = one * one.T / m
    E = sp.eye(d).col_join(-sp.ones(1, d))
    F = sp.eye(d).row_join(sp.zeros(d, 1)) - sp.ones(d, m) / m
    assert F * E == sp.eye(d) and E * F == sp.eye(m) - J
    assert one.T * E == sp.zeros(1, d) and F * one == sp.zeros(d, 1)
    B = E * A * F
    t = sp.Rational(1, 2 * m) / max([sp.Integer(1)] + [abs(x) for x in B])
    P = J + t * B
    assert P * one == one and one.T * P == one.T
    assert min(P) >= sp.Rational(1, 2 * m)
    Q = 2 * P - J
    assert min(Q) >= 0 and Q * one == one and one.T * Q == one.T
    eta = sp.Rational(1, 2 * m) / max([sp.Integer(1)] + [abs(x) for x in E * v])
    x = pi + eta * E * v
    r = F.T * u
    beta = sp.Rational(1, 4) / max([sp.Integer(1)] + [abs(z) for z in r])
    effect = one / 2 + beta * r
    assert min(x) >= sp.Rational(1, 2 * m) and sum(x) == 1
    assert min(effect) >= sp.Rational(1, 4) and max(effect) <= sp.Rational(3, 4)
    assert l1(x - pi) <= sp.Rational(1, 2)
    assert (effect.T * pi)[0] == sp.Rational(1, 2)
    assert P * E == t * E * A
    return dict(P=P, Q=Q, x=x, effect=effect, t=t, eta=eta, beta=beta, pi=pi)


def check_embeddings():
    rng = random.Random(20261215)
    cases = []
    checks = 0
    for d in range(1, 5):
        for case in range(5):
            A = sp.Matrix(d, d, lambda i, j: sp.Rational(rng.randint(-3, 3), rng.randint(1, 3)))
            u = sp.Matrix([rng.randint(-3, 3) for _ in range(d)])
            v = sp.Matrix([rng.randint(-3, 3) for _ in range(d)])
            emb = mixing_embedding(A, u, v)
            y, w = emb['x'], v
            for n in range(16):
                prob = (emb['effect'].T * y)[0]
                s = (u.T * w)[0]
                assert prob - sp.Rational(1, 2) == emb['beta'] * emb['eta'] * emb['t'] ** n * s
                assert abs(prob - sp.Rational(1, 2)) <= sp.Rational(1, 2) ** (n + 3)
                assert l1(y - emb['pi']) <= sp.Rational(1, 2) ** (n + 1)
                checks += 1
                y, w = emb['P'] * y, A * w
            cases.append({'dimension': d, 'case': case, 'scale': str(emb['t'])})
    A = sp.Matrix([[1, 1], [0, 1]])
    u, v = sp.Matrix([1, 0]), sp.Matrix([-3, 1])
    e = mixing_embedding(A, u, v)
    probability = [(e['effect'].T * e['P'] ** n * e['x'])[0] for n in range(9)]
    assert [n for n, p in enumerate(probability) if p == sp.Rational(1, 2)] == [3]
    return {
        'seed': 20261215, 'random_exact_cases': cases, 'time_step_checks': checks,
        'known_zero_example': {
            'sequence': 'n - 3', 'P': encoded(e['P']), 'initial': encoded(e['x']),
            'effect': encoded(e['effect']), 't': str(e['t']),
            'eta': str(e['eta']), 'beta': str(e['beta']),
            'probabilities_n_0_through_8': list(map(str, probability)),
            'exact_zero_set': [3],
        },
    }


def vector(matrix):
    return sp.Matrix(list(matrix))


def partial_transpose(rho):
    return sp.Matrix(4, 4, lambda i, j: rho[2 * (i // 2) + j % 2, 2 * (j // 2) + i % 2])


def krylov_restriction(M, x):
    cols = []
    w = x
    while True:
        candidate = sp.Matrix.hstack(*(cols + [w]))
        if candidate.rank() == len(cols):
            break
        cols.append(w)
        w = M * w
    K = sp.Matrix.hstack(*cols)
    left = (K.T * K).inv() * K.T
    R = left * M * K
    start = left * x
    assert M * K == K * R and K * start == x
    return K, R, start


def oldest_first_terms(coefficients, initial, count):
    state = list(initial)
    values = []
    for _ in range(count):
        values.append(state[0])
        state = state[1:] + [sum(a * b for a, b in zip(coefficients, state))]
    return values


def check_simple_boundaries():
    z1, z2 = sp.symbols('z1 z2')
    zero_eigenvalue = sp.diag(0, 2)
    init = sp.ones(2, 1)
    first = compile_orbit(zero_eigenvalue, sp.zeros(2, 1), init, (z1, z2), z1 + z2)
    tail = compile_orbit(zero_eigenvalue, sp.zeros(2, 1), zero_eigenvalue * init, (z1, z2), z1 + z2)
    assert first.recurrence_polynomial.nth(0) == 0
    assert tail.recurrence_polynomial.nth(0) != 0
    assert tail.recurrence_polynomial.gcd(tail.recurrence_polynomial.diff()).degree() == 0
    jordan = sp.Matrix([[1, 1], [0, 1]])
    nonsimple = compile_orbit(jordan, sp.zeros(2, 1), sp.Matrix([0, 1]), (z1, z2), z1)
    assert nonsimple.recurrence_polynomial.gcd(nonsimple.recurrence_polynomial.diff()).degree() == 1
    K, R, c = krylov_restriction(jordan, sp.Matrix([1, 0]))
    assert K.cols == 1 and R == sp.ones(1, 1)
    identically_zero = compile_orbit(jordan, sp.zeros(2, 1), sp.ones(2, 1), (z1, z2), 0)
    assert identically_zero.initial_values == [0]
    return {
        'zero_eigenvalue_prefix_recurrence': str(first.recurrence_polynomial.as_expr()),
        'zero_eigenvalue_tail_recurrence': str(tail.recurrence_polynomial.as_expr()),
        'Jordan_observation_rejected_as_nonsimple': str(nonsimple.recurrence_polynomial.as_expr()),
        'Jordan_matrix_with_semisimple_actual_span_dimension': R.rows,
        'identically_zero_observation': 'Handled directly; no invalid nonzero-constant oracle call',
    }


def check_quantum_example():
    """Two qubits: rational CNOT followed by 10% depolarizing noise."""
    U = sp.Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
    ident = sp.eye(4)
    M = sp.Rational(9, 10) * sp.kronecker_product(U, U) + vector(ident) * vector(ident).T / 40
    psi = sp.Matrix([1, 0, 1, 0])
    product = psi * psi.T / 2
    bell = U * product * U.T
    K, R, start = krylov_restriction(M, vector(product))
    assert K.cols == 3
    eq = ident / 4
    plus, minus = (product + bell) / 2 - eq, (product - bell) / 2
    basis = sp.Matrix.hstack(vector(eq), vector(plus), vector(minus))
    D = sp.diag(1, sp.Rational(9, 10), sp.Rational(-9, 10))
    assert M * basis == basis * D and basis * sp.ones(3, 1) == vector(product)
    z1, z2 = sp.symbols('z1 z2')
    rho = eq + z1 * plus + z2 * minus
    pt = partial_transpose(rho)
    A = sp.diag(sp.Rational(9, 10), sp.Rational(-9, 10))
    certificates = []
    polynomial_to_id = {}
    minors = []
    for size in range(1, 5):
        for subset in combinations(range(4), size):
            p = sp.Poly(sp.expand(pt.extract(subset, subset).det()), z1, z2)
            key = str(p.as_expr())
            if key not in polynomial_to_id:
                cert = compile_orbit(A, sp.zeros(2, 1), sp.ones(2, 1), (z1, z2), p.as_expr())
                assert cert.recurrence_polynomial.gcd(cert.recurrence_polynomial.diff()).degree() == 0
                assert cert.recurrence_polynomial.nth(0) != 0
                entry = cert.as_dict()
                entry.update({
                    'polynomial': key,
                    'simple_nonzero_constant_recurrence': True,
                    'positivityDecision_input': {
                        'coefficients_oldest_first': list(reversed(cert.coefficients_newest_first)),
                        'initial_values': cert.initial_values,
                    },
                    'finite_positivity_cutoff_symbolic': 'tower_2(height=7, base=order! + H + 490)',
                })
                polynomial_to_id[key] = len(certificates)
                certificates.append((cert, entry))
            minors.append({'indices': list(subset), 'certificate': polynomial_to_id[key]})

    sequences = [recurrence_terms(c.coefficients_newest_first, c.initial_values, 41) for c, _ in certificates]
    for seq, (cert, entry) in zip(sequences, certificates):
        exported = entry['positivityDecision_input']
        assert seq == oldest_first_terms(exported['coefficients_oldest_first'], exported['initial_values'], 41)
    negatives = []
    checks = 0
    state = product
    for n in range(41):
        expected = eq + sp.Rational(9, 10) ** n * ((product if n % 2 == 0 else bell) - eq)
        assert state == expected
        values = []
        directpt = partial_transpose(state)
        for minor in minors:
            c, _ = certificates[minor['certificate']]
            ind = minor['indices']
            val = directpt.extract(ind, ind).det()
            assert sequences[minor['certificate']][n] == c.scale_initial * c.scale_observation * c.scale_dynamic ** n * val
            values.append(val)
            checks += 1
        is_npt = min(values) < 0
        assert is_npt == (n % 2 == 1 and 3 * sp.Rational(9, 10) ** n > 1)
        if is_npt:
            negatives.append(n)
        state = sp.Matrix(4, 4, list(M * vector(state)))
    assert negatives == [1, 3, 5, 7, 9]
    assert 3 * sp.Rational(9, 10) ** 9 > 1 and 3 * sp.Rational(9, 10) ** 11 < 1
    return {
        'description': 'Phi(rho) = (9/10) CNOT rho CNOT* + (1/10) Tr(rho) I_4/4',
        'state': '|+0><+0|', 'superoperator_dimension': 16, 'trajectory_span_dimension': 3,
        'krylov_basis': encoded(K), 'krylov_transition': encoded(R), 'krylov_start': encoded(start),
        'exact_diagonal_transition': encoded(D),
        'principal_minor_count': len(minors), 'distinct_polynomial_count': len(certificates),
        'principal_minor_time_step_checks': checks,
        'minors': minors, 'certificates': [entry for _, entry in certificates],
        'NPT_times_exact_by_closed_formula': [1, 3, 5, 7, 9],
        'closed_formula': 'even n: PPT; odd n: NPT iff 3*(9/10)^n > 1',
        'scope': 'Exact reduction and example. Does not execute the astronomical generic cutoff or MSO algorithm.',
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true', help='Compare regenerated evidence with the tracked receipt')
    parser.add_argument('--output', type=Path, default=Path(__file__).with_name('evidence.json'))
    args = parser.parse_args()
    result = {
        'schema': 1, 'arithmetic': 'exact rational SymPy', 'sympy_version': sp.__version__,
        'mixing_embeddings': check_embeddings(), 'quantum_channel': check_quantum_example(),
        'simple_interface_boundary_cases': check_simple_boundaries(),
    }
    text = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.check:
        assert args.output.read_text() == text, 'Tracked dynamics evidence differs from exact recomputation'
    else:
        args.output.write_text(text)
    print(json.dumps({
        'status': 'passed',
        'embedding_steps': result['mixing_embeddings']['time_step_checks'],
        'principal_minor_checks': result['quantum_channel']['principal_minor_time_step_checks'],
        'NPT_times': result['quantum_channel']['NPT_times_exact_by_closed_formula'],
    }))


if __name__ == '__main__':
    main()
