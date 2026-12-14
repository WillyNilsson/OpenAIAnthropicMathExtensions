# Finite PPT test compactness handoff

## Research brief

The literal finite Rains test set is compact and nonempty, and the actual objective `Re Tr(T rho)` attains its maximum. The constraints are `0 ≤ T ≤ I` and `−M⁻¹ I ≤ pt(T) ≤ M⁻¹ I`; no feasibility constraints are replaced by scalar proxies. The operator-norm bound follows from Loewner order, partial transpose is shown coordinatewise continuous, the order constraints are closed, and finite-dimensional closed-ball compactness supplies attainment. The result holds for arbitrary finite local spaces and every complex input matrix; positivity or normalization of `rho` is not needed for this topological statement. The real parameter may satisfy `M ≥ 0`, while operational use has integer `M ≥ 1`. All seven explicit named theorems compile under the pinned strict settings and use only standard Lean axioms. The operational agent owns the channel/test equivalence and attained quantum optimum; general asymptotic computability remains outside this module.

## Source and principal theorem

Source: `Extensions/PPTTestCompactness.lean`.

Namespace/import: `Extensions.PPTTestCompactness`.

Dependency: `Extensions.PPTDistillationChannel` plus pinned Mathlib C-star order, finite-dimensional normed spaces, matrix topology and compact extrema.

`exists_maximizer (M : ℝ) (hM : 0 ≤ M) (rho : Mat (A × B))` states:

```text
∃ T, testFeasible M T ∧
  ∀ S, testFeasible M S → Third.rt (S * rho) ≤ Third.rt (T * rho).
```

Only finite index-type and decidable-equality instances are required. No nonempty local-space premise, density normalization, assumed compactness or assumed optimum occurs. The theorem is mathematically valid even in zero-dimensional matrix spaces. Physical nonzero-space conditions are supplied by the operational theorem that uses it.

## Proof and normalization

The scoped norm is `Matrix.Norms.L2Operator`. `testFeasible_norm_le` derives `norm T ≤ norm I` directly from `0 ≤ T ≤ I` by C-star order monotonicity of the norm. This works also for an empty index type, where `I=0`.

`continuous_partialTranspose` uses the actual coordinate permutation `(a,b),(c,d) ↦ (c,b),(a,d)`. `testFeasible_closed` intersects the four closed Loewner inequalities, including both signed partial-transpose bounds. `testFeasible_compact` embeds the set in a finite-dimensional closed ball. The zero matrix is feasible when `M ≥ 0` because `M⁻¹ ≥ 0`; at `M=0`, this is an algebraic boundary statement using Lean's inverse-zero convention, not a physical zero-dimensional-resource claim. Operational use should continue to require `M ≥ 1`.

`continuous_testObjective` is continuity of the ordinary unnormalized complex trace followed by its real part. No factor of local dimension is inserted. Compact extrema then gives the maximum.

## Verification

Strict compilation passed with Lean 4.33.1, the repository's pinned Mathlib, `-DwarningAsError=true -DautoImplicit=false`. A separate importing audit printed axioms for all seven explicit named theorems, and every report was a subset of `propext`, `Classical.choice`, `Quot.sound`. Root owns combined compilation, fresh replay, registration and publication.

Source SHA-256: `32c85050da321d3d8755d16994f17eff0445e3242caaffdd2024918dc2b14cc0`.

## Full explicit theorem registration list

```text
Extensions.PPTTestCompactness.continuous_partialTranspose
Extensions.PPTTestCompactness.testFeasible_closed
Extensions.PPTTestCompactness.testFeasible_norm_le
Extensions.PPTTestCompactness.testFeasible_compact
Extensions.PPTTestCompactness.zero_testFeasible
Extensions.PPTTestCompactness.continuous_testObjective
Extensions.PPTTestCompactness.exists_maximizer
```
