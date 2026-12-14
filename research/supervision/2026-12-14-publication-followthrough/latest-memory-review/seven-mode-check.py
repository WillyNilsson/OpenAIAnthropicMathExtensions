"""Independent exact check of the smallest boundary.tex connected design.

No project diagnostics, build or proof checker is invoked. Unnormalized rays
have entries in Q(i); denominators enter only in density projectors.
"""
import json
from pathlib import Path
import sympy as s

OUT = Path(__file__).resolve().parent
d = 7
e = [s.eye(d)[:, j] for j in range(d)]


def design(z_a, z_b):
    a = [e[0] - e[1], e[1] - e[2], e[2] + z_a * e[0], e[2] - z_a * e[0]]
    b = [e[3] - e[4], e[4] - e[6], e[3] - e[5], e[5] - e[6],
         e[6] + z_b * e[3], e[6] - z_b * e[3]]
    return a + b + [e[1] + e[4] - e[5]]


def projector(v):
    return v * v.conjugate().T / (v.conjugate().T * v)[0]


def constraints(vectors):
    rows = []
    for v in vectors:
        j = next(j for j in range(d) if v[j] != 0)
        for i in range(d):
            if i == j:
                continue
            row = [s.Integer(0)] * (d * d)
            for k in range(d):
                row[i * d + k] += v[j] * v[k]
                row[j * d + k] -= v[i] * v[k]
            rows.append(row)
    return s.Matrix(rows)


def connected(vectors):
    seen, pending = {0}, [0]
    while pending:
        i = pending.pop()
        for j in range(len(vectors)):
            if j not in seen and (vectors[i].conjugate().T * vectors[j])[0] != 0:
                seen.add(j)
                pending.append(j)
    return len(seen) == len(vectors)


both, one = design(s.I, s.I), design(s.I, s.Integer(1))
mean = lambda vs: sum((projector(v) for v in vs), s.zeros(d)) / len(vs)
rank_both = constraints(both).rank()
rank_one = constraints(one).rank()
Q = (e[3] + e[6]) * (e[3] + e[4] + e[5] + e[6]).T / 2
qvec = s.Matrix(list(Q))
result = {
    'schema': 1,
    'source_commit': '69900e79af447ae0e998c3df976bd1efb4a3afad',
    'target': 'boundary.tex Theorem 24, d=3, phi=pi/2',
    'arithmetic': 'Exact rational and Gaussian rational arithmetic in SymPy; no floating-point ranks.',
    'dimension': d,
    'labels': len(both),
    'same_mean_density': mean(both) == mean(one),
    'full_signal_span': [s.Matrix.hstack(*vs).rank() == d for vs in [both, one]],
    'connected_overlap_graphs': [connected(vs) for vs in [both, one]],
    'ray_endomorphism_nullities': {'both_phases_i': d*d-rank_both, 'only_A_phase_i': d*d-rank_one},
    'B_plus_projection_idempotent': Q*Q == Q,
    'B_plus_projection_preserves_only_A_design': constraints(one) * qvec == s.zeros(constraints(one).rows, 1),
    'B_plus_projection_kills_connector': Q * one[-1] == s.zeros(d, 1),
    'mean_is_nonflat': mean(both) != s.eye(d)/d,
    'limitation': 'Finite algebraic witness only. Does not prove the general asymptotic compression or channel-simulation theorem.',
}
assert result['same_mean_density']
assert all(result['full_signal_span']) and all(result['connected_overlap_graphs'])
assert result['ray_endomorphism_nullities'] == {'both_phases_i': 1, 'only_A_phase_i': 2}
assert result['B_plus_projection_idempotent'] and result['B_plus_projection_preserves_only_A_design']
assert result['B_plus_projection_kills_connector'] and result['mean_is_nonflat']
(OUT/'seven-mode-check.json').write_text(json.dumps(result, indent=2)+'\n')
print(json.dumps(result, indent=2))
