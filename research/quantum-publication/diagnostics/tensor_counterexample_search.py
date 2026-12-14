"""Deterministic local-optimization search, not a proof or global certificate.

Both optima are LOWER bounds. A ratio above one is only a candidate requiring
a certified single-copy upper bound; a ratio at one does not prove anything.
"""
import json
import numpy as np

rng = np.random.default_rng(2026121401)


def regroup(omega, dims):
    m = len(dims)
    pair = np.kron(omega, omega).reshape(dims * 4)
    rows = [j for i in range(m) for j in (i, i + m)]
    perm = rows + [i + 2 * m for i in rows]
    return pair.transpose(perm).reshape(int(np.prod(dims)) ** 2, -1)


def optimize(omega, dims, seeds=None):
    m = len(dims)
    tensor = omega.reshape(dims * 2).transpose([j for i in range(m) for j in (i, i + m)])
    labels = ''.join(chr(97 + i) for i in range(2 * m))
    equations = []
    for i in range(m):
        others = [j for j in range(m) if j != i]
        eq = labels + ',' + ','.join(labels[2*j:2*j+2][::-1] for j in others)
        equations.append(eq + '->' + labels[2*i:2*i+2])
    best = -1
    best_x = None
    initial = list(seeds or [])
    for _ in range(10):
        row = []
        for d in dims:
            g = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
            x = g @ g.conj().T
            row.append(x / np.linalg.norm(x))
        initial.append(row)
    for start in initial:
        xs = [x.copy() for x in start]
        last = -1
        for iteration in range(150):
            for i in range(m):
                a = np.einsum(equations[i], tensor, *[xs[j] for j in range(m) if j != i], optimize=True)
                a = (a + a.conj().T) / 2
                assert np.linalg.eigvalsh(a).min() > -1e-10
                xs[i] = a / np.linalg.norm(a)
            value = float(np.trace(a @ xs[-1]).real)
            if abs(value - last) < 1e-13:
                break
            last = value
        if value > best:
            best, best_x = value, [x.copy() for x in xs]
    return best, best_x


rows = []
for case in range(16):
    dims = [2, 2, 2] if case < 12 else [2, 2, 3]
    size = int(np.prod(dims))
    rank = [1, 2, 3, size][case % 4]
    g = rng.normal(size=(size, rank)) + 1j * rng.normal(size=(size, rank))
    if case % 3 == 0:
        g = g.real
    omega = g @ g.conj().T
    omega /= np.trace(omega)
    b1, xs = optimize(omega, dims)
    b2, _ = optimize(regroup(omega, dims), [d*d for d in dims],
                     [[np.kron(x, x) for x in xs]])
    rows.append(dict(case=case, dimensions=dims, rank=rank,
                     single_copy_lower_bound=b1, two_copy_lower_bound=b2,
                     diagnostic_ratio=b2/(b1*b1)))
print(json.dumps(dict(seed=2026121401, cases=rows,
    largest_diagnostic_ratio=max(r['diagnostic_ratio'] for r in rows),
    candidate_indices=[r['case'] for r in rows if r['diagnostic_ratio'] > 1+1e-8],
    scope='Nonconvex local search. No global optimum or multiplicativity is certified.'), indent=2))
