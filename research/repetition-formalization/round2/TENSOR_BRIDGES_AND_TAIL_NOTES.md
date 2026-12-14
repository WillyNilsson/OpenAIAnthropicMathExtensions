# Tensor-power, selected-block, and physical tail bridges

This handoff records the frozen modules completed by the coordination/Haar
agent after the Haar and classical stages. The earlier construction notes
are `HAAR_NOTES.md` and `CLASSICAL_NOTES.md` in the same directory.

## RepetitionTensorPower

The sequence is the actual positive local Hilbert--Schmidt norm of the
literal regrouped copies:

```lean
powerNorm Ω n := positiveLocalNorm (copies (K := Fin n) Ω)
```

The module proves local reindexing invariance, positive homogeneity,
tensor-product lower bounds, `powerNorm_zero`, `powerNorm_one`,
`powerNorm_supermultiplicative`, and strict positivity for a nonzero
positive score. It also handles the zero operator explicitly. No
attainment of the local norm supremum is assumed.

`copies_norm_eq_powerNorm` connects arbitrary finite copy-label types to
the canonical natural-number sequence. `localTensor` and `pairEquiv`
preserve the actual laboratory grouping. The later exact-power theorem
uses these proved sequence properties rather than accepting an abstract
sequence purported to represent the matrix norms.

## RepetitionBlockContraction

Given embeddings `e f : K ↪ I` with disjoint ranges, the module constructs
the actual common complement and a literal three-part basis equivalence.
`mergeWords` assembles the first block, second block, and complement;
`selectedTest` is exactly the original local test reindexed by that
equivalence. Its Hilbert--Schmidt square is unchanged.

The insertion identities transport the root module's actual coordinate
insertions to `insertLeft` and `insertRight` with the actual copied
purification. `insertion_disjoint_trace` and `insertion_diagonal_trace`
then apply the canonical contraction identities. The diagonal retains
exactly `Fintype.card (K → R)` as its purifier dimension factor.

The remaining operator is `residualOperator e f hd Ω`, defined as the
local tensor of the uncontracted selected block and the common
complement. `residualOperator_norm` proves that its norm is precisely

```lean
powerNorm Ω (Fintype.card I - Fintype.card K)
```

The final public interfaces are:

```text
physicalGram_disjoint_eq e f hd T X
physicalGram_diagonal_eq e f hd T X
physicalGram_offDiagonal_bound e f hd T X p hp hsum A B hA hB η hAD hBD hη
physicalGram_diagonal_bound e f hd T X hXunit
```

The off-diagonal theorem uses the actual constructed covariance and its
actual `covarianceCost`. Its mixture hypotheses concern literal selected
marginals and actual positive matrices dominated by that covariance. The
remaining-copy norm multiplies the whole error term. The diagonal theorem
uses actual Hilbert--Schmidt normalization of the original tests.

### Instance transport lesson

Finite function types retain their index `DecidableEq` instance inside
their `Fintype` instances. A silently chosen classical instance can cause
large definitional-equality searches when it is compared with a
structural product/function instance. This was corrected with explicit
instances and, where required, equality transport through
`Subsingleton.elim`, without new axioms or disabled linters.

In particular, `pairedLift_split` exposes the auxiliary-triple
decidability instance. The two trace transports supply the exact
structural product instance used by the canonical insertion theorem.
Changing this detail can make identical-looking trace statements fail to
elaborate at default heartbeat limits.

## RepetitionEffectBound

`product_score_unnormalized` proves the physical support bound for
arbitrary local vectors, including zero vectors. Expanding actual local
Gram matrices into their finite columns gives
`productGram_score_le_support`; choosing their positive square roots gives
`product_density_score_le_support` for arbitrary local density matrices.

The paired product-vector quadratic form is identified with a literal
matrix trace. Hilbert--Schmidt Cauchy controls it by two actual product
Gram-state expectations of `Y * Y`. This proves

```text
support_pair_le_square Y hY0
support_pair_le_effect M hM0 hM1
```

The first is `h(Y ⊗ conjugate(Y)) ≤ h(Y²)` for positive scores; the second
is `h(M ⊗ conjugate(M)) ≤ h(M)` for effects. No final norm inequality,
spectral ensemble, or separability assertion is assumed as a premise.

Other reusable endpoints are `support_mono`, `effect_square_le`,
`support_effect_le_one`, and `support_affine_le`. No nonempty local-space
assumptions are added.

## RepetitionTail

The probability distribution and success count are the actual finite Born
objects from `RepetitionMeasurement`, not abstract probabilities chosen
to satisfy a moment estimate. The input is a member of the actual convex
hull `separableStates` on the complete repeated laboratory registers.

`support_repetition_half_rpow` proves

```text
h(M^⊗n) ≤ h(M)^((n : ℝ)/2).
```

`separable_repetition_half_rpow` gives that bound for every allowed input's
literal all-success Born score. Both include zero scores and zero copies.

`effect_affine_square_le` derives the squared tilted-observable domination
from the actual effect inequality `M*M ≤ M`. Combined with the exact Born
moment identity, this yields `moment_bound` and the finite `tail_chernoff`
bound for every nonnegative tilt.

The scalar function is explicitly

```lean
binaryRelativeEntropy t s :=
  t * Real.log (t / s) + (1 - t) * Real.log ((1 - t) / (1 - s))
```

`chernoff_evaluation` proves the exact value at the finite tilt
`log (t*(1-s)/(s*(1-t))) / 2`; it does not assume an optimization formula.
`tail_binary_relativeEntropy_closed` gives

```text
Pr[L_n ≥ n*t] ≤ exp (-(n : ℝ)/2 * binaryRelativeEntropy t s)
```

for `0 < s = support M < t ≤ 1`. The endpoint `t=1` uses the actual
`RepetitionMeasurement.tail_one` identity and the all-success bound.

The definition of real logarithm is total, so its value at zero must not
be mistaken for extended relative entropy. The separate theorem
`tail_eq_zero_of_support_zero` establishes the correct physical endpoint:
if `s=0`, `n>0`, and `t>0`, the actual tail probability is exactly zero.
Its proof uses a finite explicit tilt to contradict any positive tail
probability, without assigning an infinite entropy a real value.

## Frozen verification snapshot

Each source passed a strict direct check with `autoImplicit=false` and
`warningAsError=true`, and its module build succeeded. The displayed
endpoint audits contained only `propext`, `Classical.choice`, and
`Quot.sound`. The supervisor's combined replay and comprehensive audit
remain the authoritative packet-level evidence.

| Module | Lines | SHA-256 |
| --- | ---: | --- |
| `RepetitionTensorPower.lean` | 439 | `18c2aeced0521d134dfa097d19f7b3619cac6776a846f104d68e6b4d4ec78423` |
| `RepetitionBlockContraction.lean` | 586 | `40abfb7b3adce3b2e36977ac024020c483334ff3ded00c64b3ed78744c157ca4` |
| `RepetitionEffectBound.lean` | 298 | `21db85ef2ef0b4d0b1127a58a3bad58d6f05d1eb78fecdaf74d1a3785b49cf85` |
| `RepetitionTail.lean` | 261 | `a7ff0a0bc20feecdf11881bad379ce6de9975ca16c4bb11a864794bea50c435d` |

All four sources are frozen. No outstanding mathematical construction
within their stated scope is left to a successor. Further publication,
claim registration, and manuscript coverage decisions belong to the
supervisor.
