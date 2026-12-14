# Actual regularized support and the complete root limit

## Definitions and completed conclusions

`Extensions/RepetitionRate.lean` defines the actual sequence

```lean
supportRoot Y n = support (copies (K := Fin n) Y) ^ ((n : ℝ)⁻¹)
```

and `regularizedSupport Y` as the real supremum of its positive-copy-count
values, with zero explicitly included. The zero-copy value is irrelevant to
both the supremum and the limit.

For every positive score, it proves

```text
support Y ≤ regularizedSupport Y ≤ pairValue Y.
```

For every positive score satisfying `Yᵀ = Y`, it proves all of the following:

```lean
regularizedSupport_eq_pairValue Y hY hreal
tendsto_supportRoot Y hY hreal
tendsto_supportRoot_regularized Y hY hreal
regularizedSupport_eq_sqrt_support_two Y hY hreal
```

These are respectively the exact regularized value, convergence of the full
root sequence to the conjugate-pair value, convergence to the supremum
definition itself, and the direct identity

```text
regularizedSupport Y = sqrt (support (copies (K := Fin 2) Y)).
```

The symmetry condition concerns the input matrix. Every support optimization
continues to permit arbitrary complex local vectors and arbitrary
entanglement among the copies held by a single laboratory.

## Why the full limit follows

The source proves the actual product-vector factorization of scores and
normalization. A supremum argument then proves

```text
support (Y ⊗ Z) ≥ support Y * support Z
```

for positive `Y`, and hence supermultiplicativity of the literal repeated
supports. No existence of an optimizer is assumed.

For nonzero positive `Y`, a positive diagonal coefficient is obtained from
its positive trace. The corresponding normalized product basis vector gives
`support Y > 0`. This step also handles potentially empty local dimensions:
a nonzero positive matrix itself supplies the necessary global basis witness.

Write `h = support Y` and `g = pairValue Y`. The completed even-copy law in
`RepetitionLaw` and actual independent-input supermultiplicativity imply,
for every copy count, the exact lower bound

```text
(h / g) * g^n ≤ support (copies (K := Fin n) Y),
```

provided `g > 0`. The even case uses the exact even law and `h ≤ g`; the odd
case combines an even-copy input with a one-copy input. The upper bound is
the already-proved all-copy control law `support(copies Y) ≤ g^n`.

The scalar lemma `root_tendsto_of_geometric_bounds` takes nth roots of these
two bounds. Since `(h/g)^(1/n)` tends to one, both bounds converge to `g`.
The zero matrix is handled separately by the all-copy upper bound and
nonnegativity. Thus the theorem covers the full sequence, including odd
copy counts, rather than only an even subsequence.

The supremum equality is also proved independently: every positive-copy
root is at most `g`, and the two-copy root is exactly `g`.

## Verification and scope

The source passes strict Lean 4.33.1 with `autoImplicit=false` and
`warningAsError=true`, without admitted proofs or custom axioms.

* 291 source lines and 22 public theorems.
* Module build passed in 3.8 seconds.
* All 22 public theorems were axiom-audited; their only axioms are
  `propext`, `Classical.choice`, and `Quot.sound`.
* SHA-256: `4c5ff098e19be29a144e025b2a23794ae51f6a4cac442aea77128e34c440a2d6`.
* Git blob: `91977b75d53258ecb39f1a434bed5b4d4699f480`.

The full root-limit equality proved here is for real symmetric positive
scores, precisely the equality needed for the paper's real-score result.
The general positive complex-score upper chain and supermultiplicativity
are proved, but the file does not claim `regularizedSupport = pairValue`
without the symmetry hypothesis.
