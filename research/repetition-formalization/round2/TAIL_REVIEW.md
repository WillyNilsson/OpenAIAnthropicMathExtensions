# Internal AI semantic cross-review: operational effect and tail bounds

**Review status:** internal AI review, 2026-12-14. This is not external human
peer review and does not replace the supervisor's assessment or the final
clean build, transitive axiom audit, and fresh kernel replay.

**Reviewer:** the `symmetric_projection` AI subagent. The reviewer authored
other repetition modules, including `RepetitionRate` and
`RepetitionOperationalProduct`, but did not author the three main modules
reviewed below. This is a cross-review within the same AI formalization
team, not an independent external certification.

## Finding

**No mathematical blocker was found in the declared effect-bound and
binary-tail theorem scopes.** The probability distribution is the actual
normalized Born distribution of the original binary tests. The threshold
is the real number `n*t`, and the half exponent is genuinely the real
number `n/2`. The complete-success endpoint, zero support, and zero-copy
case are handled correctly without assuming a scalar moment bound.

A separate coverage issue in the complete `op:control` claim was identified
by the supervisor during this review: the existing general complex-score
regularized supremum had not yet been identified with the actual root
limit. That issue is now closed by the new
`RepetitionComplexRate.tendsto_supportRoot_regularized` theorem, with no
reality assumption. The reviewed effect and tail proofs did not require
source correction. No existing Lean proof or verification script was
changed for this review.

## Reviewed snapshot and scope

| Source | Lines | SHA-256 |
|---|---:|---|
| `Extensions/RepetitionEffectBound.lean` | 298 | `21db85ef2ef0b4d0b1127a58a3bad58d6f05d1eb78fecdaf74d1a3785b49cf85` |
| `Extensions/RepetitionTail.lean` | 261 | `a7ff0a0bc20feecdf11881bad379ce6de9975ca16c4bb11a864794bea50c435d` |
| `Extensions/RepetitionMeasurement.lean` | 208 | `c74890239279d57498e51d20fd813062fe8c02541e8947ccd6c0eb4a08b2195f` |

The review compared those sources with manuscript labels `op:control`,
`op:chain`, `op:tail`, and `op:tailbound` in `notes/repetition.tex`. It also
read the relevant definitions and density/score lemmas in
`RepetitionOperational`, the all-copy bound in `RepetitionLaw`, and the
definition of `pairValue` in `RepetitionPurification`.

This review does not certify the subsequent channel corollary,
nonidentical-measurement extension, sharpness construction, statistical
rate formulas, or the rest of the manuscript. Those are distinct claims.

## 1. Physical inputs and the actual support optimization

The single-column score is a complex matrix on the basis `∀ l, H l`. The
n-column input is a matrix on `∀ l, Fin n → H l`: all copies held by one
laboratory are grouped in one local register.

`productScores` optimizes the real quadratic form over actual normalized
complex local vectors. `separableStates` is the convex hull of their
rank-one product density matrices. Thus the allowed input can entangle
all copies inside a laboratory and can be a classical mixture across the
laboratories. It is not required to factor from column to column.

`separableStates_density` proves both positivity and trace one for every
allowed input, and `separable_score_le_support` proves its actual trace
score is at most the support function. The final probability theorems do
not silently require the caller to supply either density property.

The score/effect itself need not be separable across laboratories. The
tail theorems assume precisely `0 ≤ M` and `M ≤ 1`. There is no PPT,
rank-one, projectivity, reality, or separability hypothesis on `M`.

The inserted zero in the support supremum handles degenerate local spaces
and does not change the usual support for a nonzero physical PSD input.
When a positive-copy local space is empty, the normalized separable-input
premise has no witness; the theorems do not manufacture a probability
state in that case.

## 2. Operator inequalities match the manuscript

| Manuscript step | Actual formal endpoint | Semantic assessment |
|---|---|---|
| `h(Y ⊗ conjugate(Y)) ≤ h(Y²)` | `support_pair_le_square` | Matches for PSD complex `Y`; its Hermitian transpose convention makes `Yᵀ` the entrywise conjugate. |
| `M² ≤ M` for an effect | `effect_square_le` | Derived from positivity of the commuting factors `M` and `1-M`; both effect hypotheses are present. |
| `g(M) ≤ sqrt(h(M))` | `pairValue_effect_le` | Takes the square root of the actual support bound, not a surrogate norm. |
| `h(M^⊗n) ≤ s^(n/2)` | `support_repetition_half_rpow` | Follows from the all-copy law and the preceding effect estimate, with the exponent explicitly in `ℝ`. |
| `Y_u² ≤ Y_(2u)` | `tilted_square_le` | Uses the literal observable `Y_u = I+(exp u-1)M` and the proved effect-square inequality. |
| `g(Y_u) ≤ sqrt(1-s+s exp(2u))` | `tilted_pairValue_le` | Uses the general positive-score square bound, Loewner monotonicity of actual support, and the affine support bound. |

The proof of `support_pair_le_square` is a valid alternative to the
manuscript's displayed commuting-operator argument. A paired local vector
is reshaped into an actual matrix `X_l` with Hilbert--Schmidt norm one.
The two products of its local Gram matrices are genuine product density
matrices. Hilbert--Schmidt Cauchy--Schwarz controls the paired score by
their two expectations of `Y²`, and each is bounded by the same physical
support. Zero columns in the Gram expansion are handled explicitly by
`product_score_unnormalized`; no normalization of a zero vector is used.

An important scope detail is correct: the tilted observable can exceed
the identity. The proof applies the general positive-score repetition
theorem to it, and does not mistakenly invoke an effect-only theorem on
the tilted observable. The nonnegative tilt ensures its positivity.

The new `RepetitionComplexRate.operational_control_chain` combines the
proved general root-limit identification with these bounds to give the
entire general complex PSD chain `h ≤ h∞ ≤ g ≤ sqrt(h(Y²))`.

## 3. The distribution and its moment are constructed, not assumed

`binaryEffect M true = M` and `binaryEffect M false = I-M`. For a complete
record `y : Fin n → Bool`, `outcomeEffect M y` is the actual tensor product
of those column effects, regrouped into the laboratory basis. The proofs
establish positivity of every such effect and that their finite sum is
the identity.

The probability is literally

```lean
probability M ρ y = Third.rt (ρ * outcomeEffect M y)
```

where `Third.rt` is the real part of the ordinary matrix trace. With a
PSD trace-one input, `probability_isProb` proves that every number is
nonnegative and that their sum is one. The final tail theorem obtains
those input properties from `separableStates_density`.

The effects are tensor products because the original binary test is
performed on separate columns. The state may correlate the columns, so
the outcome distribution is not assumed to be independent or binomial.

`successCount y` is the natural-number sum of the Boolean success
indicators. The proof of `moment_identity` expands the actual finite POVM
sum and proves exactly

```text
sum_y probability(y) * exp(u * successCount(y))
  = Re Tr[ρ * copies(I + (exp u - 1) M)].
```

This is an algebraic identity for the actual matrices, valid before any
probability bound is applied. `moment_bound` then derives the bound from
that identity, the all-copy positive-score law, and the operator bounds
above. No moment premise, abstract probability oracle, independence
assumption, or assumed quantum-realizability condition is supplied by the
caller.

## 4. Threshold and exponent normalization

`tailProbability M ρ t` sums the actual record probabilities over exactly

```lean
(Fintype.card K : ℝ) * t ≤ successCount y.
```

At `K = Fin n`, the proof explicitly simplifies `Fintype.card_fin`, giving
the manuscript event `L_n ≥ n*t`. The right side is the real coercion of
the integer count. Consequently the theorem includes irrational
thresholds and has the usual implicit ceiling behavior of an integer
count compared with a real threshold. It does not divide by `n`, replace
`n*t` by `t`, or normalize by the number of laboratories.

The all-success real-power theorem concludes

```lean
support (copies (K := Fin n) M) ≤ support M ^ ((n : ℝ) / 2).
```

The cast occurs before division. There is no natural-number floor of
`n/2`. The source proves the exact conversion from `(sqrt s)^n` by real
power identities, using the established nonnegativity of `s`.

The finite Chernoff estimate is

```text
Pr[L_n ≥ n*t] ≤ exp(-u*n*t) * sqrt(1-s+s*exp(2u))^n.
```

For `0 < s < t < 1`, the displayed tilt is

```text
u = (1/2) log(t*(1-s)/(s*(1-t))).
```

Its denominator and logarithm arguments are positive, and `s<t` makes it
nonnegative. `chernoff_evaluation` proves the exact value at that tilt:

```text
exp(-(n:ℝ)/2 * binaryRelativeEntropy t s).
```

It does not rely on an unproved assertion about an optimizer. The
logarithms are natural, so the divergence and exponent use nats, as in
the manuscript.

## 5. Boundary-case review

| Case | Formal behavior | Assessment |
|---|---|---|
| `n = 0` | There is one empty record, its count is zero, the tensor effect is the identity, and an allowed normalized input gives total probability one. The event is `0*t ≤ 0`. Both all-success bounds have right side one, and the finite entropy bound has `exp(0)=1`. | Correct. No undefined empirical fraction is used in the definition. |
| `s = 0`, `n > 0`, `t > 0` | `tail_eq_zero_of_support_zero` proves the actual tail probability is exactly zero. The all-success bound is also zero. | Correct and stronger than a vacuous finite real-log expression. The theorem explicitly requires positive `n` and `t`. |
| `s = 0`, `n = 0` | The zero-tail theorem does not apply; the empty-record event still has probability one. The convention `0^0=1` in the all-success bound is appropriate. | Correct; no erroneous zero-probability conclusion is asserted. |
| `t = 1`, `s > 0` | `full_success_iff` identifies the event with the unique all-true record. `tail_one` gives its exact Born score. `sqrt_pow_eq_entropy_one` proves the endpoint divergence formula directly. | Correct. A finite optimizer at `t=1` is not falsely assumed. |
| `s = 1` | The hypothesis `s<t≤1` has no solution. The separate complete-success theorem still gives the valid bound one. | Correct. |
| `t = s` or `t = 0` | The optimized upper-tail theorem does not claim these cases. Generic nonnegative-tilt Chernoff remains available. The zero-support exact-zero theorem excludes `t=0`. | Matches the stated strict upper-tail range. |
| `n = 1` | The all-success theorem gives `sqrt(s)`, not `s^0` or `s^1` by an integer-division error. | Correct, though deliberately weaker than the known one-copy value when `0<s<1`. |

The definition `binaryRelativeEntropy : ℝ → ℝ → ℝ` is a total real-valued
formula, not an extended-real divergence. In particular its raw value at
reference probability zero should not be read as positive infinity:
Lean's real division and logarithm are totalized. The optimized entropy
theorems therefore require `0 < s`, and the intended `s=0` behavior is
proved by a separate exact-zero theorem. This is a deliberate and sound
API split, but documentation must preserve it when summarizing the result.

At `t=1`, the term with coefficient `1-t` is zero, so the real formula
reduces to `log(1/s)` for `s>0`; it has the intended finite endpoint value.

## 6. Review limits and recommended reporting

The source inspection found no admitted proof, custom axiom, unsafe
construction, weakened norm, or supplied probability-moment hypothesis
in the three reviewed modules. This statement concerns the inspected
source; the supervisor's complete dependency audit and fresh kernel
replay remain the verification evidence for the entire formalization.

The final report may accurately state that the actual original binary
measurements, arbitrary grouped separable inputs, real half exponent,
finite optimized relative-entropy tail, complete-success endpoint, and
zero-support endpoint are proved. It should describe the zero-support
case separately from the positive-reference real-valued divergence
formula. The general complex root-limit gap is closed by the new
`RepetitionComplexRate` module, not by changing the earlier symmetric
root-limit theorem's scope.

**Required source correction from this review: none.**
