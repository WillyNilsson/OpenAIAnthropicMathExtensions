# Semantic cross-review: regularized rate and operational product law

**Review status:** AI internal source review, 2026-12-14. This is not an
independent human mathematical review or an additional kernel implementation.
No Lean source, verifier, audit script, claim registry, or manuscript was
changed during this review. The supervisor's combined clean build, axiom
audit, and fresh replay are separate evidence.

## Verdict and precise coverage

The named endpoints in `RepetitionRate.lean` and
`RepetitionOperationalProduct.lean` match their stated mathematical meanings.
I found no concrete semantic blocker in the following claims:

- The actual full sequence of roots converges to the two-copy conjugate
  value for positive scores satisfying `Yᵀ = Y`, including odd copy counts
  and the zero operator.
- For those scores, the supremum over all positive copy counts equals the
  actual limit and the square root of the actual two-copy support.
- The actual conjugate-pair value is multiplicative for two positive
  scores on a common laboratory grouping, with independent and possibly
  unequal local dimensions.
- Every relevant local vector and matrix optimization remains complex.

**Coverage qualification:** for arbitrary positive complex scores, this
packet proves the bounds on `regularizedSupport`, defined as a supremum of
positive-copy roots. The reviewed `tendsto_supportRoot` and
`tendsto_supportRoot_regularized` theorems require `Yᵀ = Y`. They do not
prove convergence of the general complex-score root sequence to its
supremum. The manuscript defines `h∞` as a limit for every positive score;
its general limit/supremum identification therefore remains a separate
coverage item. The real-score convergence and the mixed conjugate-pair
product law are unaffected. This distinction was reported to the
supervisor during the review.

## Source snapshot

| Source | SHA-256 |
| --- | --- |
| `Extensions/RepetitionRate.lean` | `4c5ff098e19be29a144e025b2a23794ae51f6a4cac442aea77128e34c440a2d6` |
| `Extensions/RepetitionOperationalProduct.lean` | `2345fb5fb4a09a13bb993bee7c37d65c30919e1392fd8c391d72987f8eb70b45` |
| `Extensions/RepetitionOperational.lean` | `b7a6eb2a75a63073335be1a1ac4579b0ddf6094ed9177f523e9e060ae46cc6ad` |
| `Extensions/RepetitionPurification.lean` | `1d593afa8e9eb3639dff5cbfb9a75636408270b21592f3d5137ad28fa924b324` |
| `Extensions/RepetitionLaw.lean` | `0c99395657542a753c37192a6f105f7383c168f09817a9b965c9773d3aa94122` |
| `Extensions/RepetitionTensorTheorem.lean` | `51fcc92be7db8a569f90ba4385fd49516dffbf9c8ebff17501750468b656f994` |

The manuscript comparison used the introduction and Section
“Separable-input repetition and its sharpness” in `notes/repetition.tex`,
particularly `op:control`, `op:gproduct`, and `op:realexact`. This review
does not extend to the manuscript's later type law, memory argument,
Werner-state entropy formulas, or optimality of the universal coefficient.

## 1. The optimized quantities are actual physical quantities

`RepetitionOperational.productScores Y` ranges over families
`x : ∀ l, H l → ℂ` with `vecSq (x l) = 1`, and takes the literal matrix
quadratic form of `Y` in their product vector. `support Y` is the real
supremum of those scores, with zero inserted to give a defined convention
when a normalized local vector cannot exist.

At `n` copies, the local basis is `Fin n → H l`. A local vector on that
basis is an arbitrary complex vector on the laboratory's whole repeated
register; it is not required to factor over the copies. This preserves the
manuscript's permission for entanglement within each laboratory.

`separableStates` is the actual real convex hull of normalized pure
product density matrices. `separable_score_le_support` controls the
literal Born score of every such mixture. Pure product states are the
generators of that convex hull, so replacing the physical optimization by
the product-vector supremum does not discard an advantageous classical
mixture. The source does not replace the support by an abstract symbol
equipped with assumed tensor identities.

The matrix `copies Y` is the literal product of matrix entries regrouped
by laboratory. `localTensor Y Z` is the Kronecker product transported by
the explicit `pairEquiv`; its local basis at laboratory `l` is
`H l × G l`. `support_reindex` proves invariance under the local basis
equivalences used by the copy and product arguments.

## 2. Full root sequence and the zero-copy convention

`supportRoot Y n` is exactly

```lean
support (copies (K := Fin n) Y) ^ ((n : ℝ)⁻¹)
```

The domain is all natural numbers. With Lean's total inverse and real
power conventions, its value at `n = 0` is one. The definition of
`regularizedSupport` deliberately uses `supportRoot Y (n + 1)` and does
not include that zero-copy root. This is necessary for the zero operator:
including the zero-copy root in the supremum would force its regularized
value to be at least one. Adding zero to the set of positive-copy roots
does not change their supremum, since every root is nonnegative.

For `Y = 0`, `pairValue_zero` gives zero. The upper bound on every
positive-copy root and its nonnegativity force those roots to be zero.
The limit proof uses an eventual `n ≥ 1` condition, so the isolated
zero-copy value causes no exception. The regularized value also equals
zero under the real-score theorem.

For a nonzero positive score, `support_pos` obtains a positive diagonal
coefficient from the strictly positive trace. The corresponding global
basis vector is explicitly a product of normalized local basis vectors.
This gives an actual strictly positive physical score. It does not
assume an optimizer, strict positive definiteness, or a separately
supplied positive support value. In an empty-dimensional case, a nonzero
positive score cannot provide the required basis witness; the zero case
already handles that situation.

## 3. Odd copy counts are controlled by an actual lower bound

`productVector_tensor_score` proves factorization for the literal tensor
product of two actual product vectors, and `vecSq_tensorVector` proves
their normalization. The supremum argument in `support_localTensor_ge`
then gives the physical supermultiplicativity inequality. Applying local
copy reindexing yields `support_copies_supermultiplicative`.

For a positive real score, write `h = support Y` and `g = pairValue Y`.
The exact even-copy result comes from `RepetitionLaw` and the proved
operational purification identities. The nonzero case has `h > 0` and
`g ≥ h > 0`. The theorem `support_copies_lower_ratio` proves

```text
(h / g) * g^n ≤ support (copies Y)
```

at every copy count. For even `n`, this follows from exact even repetition
and `h/g ≤ 1`. For odd `n = 2r + 1`, supermultiplicativity combines the
actual `2r`-copy support with the actual one-copy support, giving
`g^(2r) * h`. The displayed lower bound is exactly that quantity.

`root_tendsto_of_geometric_bounds` is a general scalar helper. Its
geometric bounds are premises, but the physical theorem supplies them
from the independently proved lower bound and all-copy upper bound.
Consequently, no desired physical limit is hidden in an assumption of
`tendsto_supportRoot`. Taking roots squeezes the full sequence between
`(h/g)^(1/n) * g` and `g`; this proves convergence of the odd terms as well
as the even terms.

## 4. Supremum and limit are related at the right boundary

For all positive scores, `supportRoots_bddAbove` establishes an actual
finite upper bound, `pairValue Y`, on the inserted-zero set of roots.
The use of `sSup` therefore has its required boundedness justification.
The one-copy member gives

```text
support Y ≤ regularizedSupport Y ≤ pairValue Y.
```

Under `Yᵀ = Y`, `supportRoot_two` identifies the actual two-copy member
with `pairValue Y`. Together with the upper bound, this proves
`regularizedSupport_eq_pairValue`. The full sequence convergence is
proved separately and then rewritten to yield
`tendsto_supportRoot_regularized`.

Thus the real-score equality is not obtained merely by defining a
regularized value to equal the desired two-copy number. Conversely, for
general positive complex scores the supremum definition alone should not
be described as a completed proof of the manuscript's general root-limit
existence. A separate supermultiplicative root-limit theorem could close
that identification without changing the physical definitions.

## 5. Mixed product law, unequal dimensions, and conjugation

`RepetitionOperationalProduct` permits independent families `H` and `G`
over the same finite laboratory set `L`. There is no equality-of-dimension
assumption. The rectangular purifications also have independent finite
column types `R` and `Q`.

`tensorPurification T U` is the literal entrywise rectangular tensor
product. Its Gram identity is proved by the actual finite sums over
`R × Q`. The purifying register is placed at `none` in `Option L`, while
the original laboratory registers remain at `some l`.
`tensorSpaceEquiv` explicitly identifies the combined registers, and
`rankOne_tensorPurification` proves the corresponding rank-one matrix
identity entrywise.

`pairValue Y` is the square root of the actual support of
`localTensor Y Yᵀ`. Positive matrices are Hermitian, so their transpose
is their entrywise conjugate. For the Gram matrices in the intermediate
lemmas this is automatic. The final theorem requires positivity of both
scores, so it matches the manuscript's `Y ⊗ conjugate(Y)` convention.
It does not replace the conjugate by a second identical copy for an
arbitrary complex score.

The norm-to-operational bridge applies the actual purification identity
and local reindexing. The product step uses
`RepetitionTensorTheorem.positiveLocalNorm_localTensor`, which takes only
the two positive matrices as mathematical hypotheses. Its identical-square
premises in the lower-level mixed lemma are discharged by the completed
`powerNorm_eq_pow` theorem. The latter constructs and supplies its finite
Gram estimates; it does not take tensor multiplicativity or operational
repetition as a premise. The import direction runs from those matrix
results to the operational product law, not conversely.

Finally, `CFC.sqrt Y` and `CFC.sqrt Z` supply actual Gram purifications of
the arbitrary positive input scores. There is no trace-one restriction,
invertibility restriction, optimizer hypothesis, or local reality
restriction. Singular and zero scores are included by the same theorem.

## Recommended registration wording

It is accurate to register the reviewed results as:

> Exact conjugate-pair multiplicativity for arbitrary positive complex
> scores with a common grouping of laboratories; exact even repetition,
> complete odd-and-even root convergence, and exact regularized/two-copy
> identification for positive scores real in a product basis. All local
> inputs remain complex. General positive complex scores satisfy the
> proved positive-copy-root supremum bounds.

If the registration also states that the general complex-score root limit
has been identified with that supremum, an additional theorem is needed.
This review found no other blocker within its stated scope.

## Addendum: general complex-score limit, 2026-12-14

**Status:** focused AI internal semantic review of the subsequently added,
frozen `Extensions/RepetitionComplexRate.lean`. The original review above
is retained as the record of its earlier source snapshot. The new module
was not part of that snapshot. No Lean source or verification script was
changed for this addendum, and the supervisor's renewed combined
verification remains separate evidence.

### Updated verdict

The new module closes the exact coverage qualification identified above.
Its theorem

```lean
RepetitionComplexRate.tendsto_supportRoot_regularized Y hY :
  Tendsto (supportRoot Y) atTop (𝓝 (regularizedSupport Y))
```

requires only positivity of the actual complex score, in addition to the
finite-space typeclass assumptions. It has no transpose-symmetry,
invertibility, trace normalization, nonzero-score, optimizer, or assumed
limit-identification hypothesis.

I found no concrete semantic blocker in the Fekete argument, its physical
specialization, or the exact identification of the supremum. The combined
packet may now identify `regularizedSupport` with the manuscript's actual
root-limit definition for every positive complex score. The stronger
equality with `pairValue` still retains the appropriate real-score
hypothesis; the new module does not claim that equality in the general
complex case.

### Additional source snapshot

| Source | SHA-256 |
| --- | --- |
| `Extensions/RepetitionComplexRate.lean` | `097599ce7e291ab7f398621ea8f3cabbd412e16242078a155efbd26d4ab11464` |
| `Extensions/RepetitionRate.lean` (unchanged) | `4c5ff098e19be29a144e025b2a23794ae51f6a4cac442aea77128e34c440a2d6` |
| `Extensions/RepetitionOperationalProduct.lean` (unchanged) | `2345fb5fb4a09a13bb993bee7c37d65c30919e1392fd8c391d72987f8eb70b45` |

The new module has 150 source lines. The imported Fekete statements were
also read in the pinned local
`Mathlib/Analysis/Subadditive.lean`: `Subadditive.lim` is the infimum of
`u n / n` over `n ≥ 1`, `lim_le_div` applies to every nonzero index, and
`tendsto_lim` proves convergence of the complete sequence under the
displayed lower-boundedness condition.

### Scalar Fekete argument

`tendsto_roots_sup` starts with a strictly positive sequence, actual
supermultiplicativity, and a geometric upper bound. These are mathematical
premises of the generic scalar lemma, not assumptions of the final
physical endpoint. For `u n = -log (a n)`, positivity justifies the
logarithms and the logarithm-of-product identity. Supermultiplicativity
then gives the required subadditivity with the correct inequality
direction.

The lower bound needed by Fekete is derived from `a n ≤ g^n`. For a
positive index, it gives `u n / n ≥ -log g`. At index zero the totalized
quotient is zero, so `min 0 (-log g)` is a valid bound for the entire
range required by the imported theorem. The validity of the original
scalar premises also forces `g > 0` by considering index one, even though
the proof does not need to introduce that fact as a separate variable.
Thus a zero or negative geometric upper base does not introduce an
unhandled valid sequence.

The equality

```text
a n^(1/n) = exp (-u n/n)
```

is proved from the definition of the real power, including its harmless
index-zero value. Continuity of the exponential carries the complete
Fekete limit to the complete root limit. No even-subsequence argument or
monotonicity of the roots is assumed.

The resulting limit is then identified with exactly the previously
defined supremum, rather than merely with another unspecified constant.
Fekete's infimum inequality bounds every positive-copy root above by the
limit. Conversely, every sufficiently late root is a member of the
positive-copy-root set, using the explicit index `n - 1`; convergence
therefore bounds the limit above by that set's supremum. The proof also
establishes the required boundedness of the supremum set. These are two
separate inequalities, so the desired supremum identity is not assumed
by the limit step.

### Physical hypotheses, zero score, and complex inputs

`support_copies_zero` proves the literal zero-copy support equals one.
Each basis `Fin 0 → H l` has its unique empty function, including when
`H l` is empty, and the proof exhibits the normalized constant vector on
that singleton basis. This is a genuine empty-tensor boundary case, not
an extra convention imposed on a scalar surrogate.

`support_power_le_copies` uses actual independent product inputs to prove
`support Y ^ n ≤ support (copies Y)` by induction. Together with the
earlier positive-diagonal product-vector witness in `support_pos`, this
proves strict positivity of every repeated support for a nonzero positive
score. Consequently, the physical application of the logarithmic lemma
never takes the logarithm of a zero repeated support. Its geometric upper
bound is the previously proved all-copy `pairValue` bound.

The zero operator is separated before applying the logarithmic lemma.
The prior real-score limit theorem applies to that branch because the
zero matrix is symmetric. This use does not impose a reality condition
on the nonzero branch or on the new general theorem. The zero-copy root
remains excluded from the supremum and irrelevant to the eventual limit,
as established in the original review.

All optimized vectors remain `ℂ`-valued on complete laboratory registers.
The new module changes neither the physical support definition nor the
separable input class. Its `operational_control_chain` combines the
proved inequalities

```text
support Y ≤ regularizedSupport Y ≤ pairValue Y ≤ sqrt (support (Y*Y)),
```

and the new preceding theorem now identifies the middle regularized
quantity with the actual general complex root limit. The earlier
registration qualification is therefore resolved for this enlarged,
source-pinned packet, subject to the renewed combined verification.
