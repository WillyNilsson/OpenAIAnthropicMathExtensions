# Scientific claim map: label-count optimality and the actual four-frame threshold

## 1. Source, scope, and checking status

This packet completes the matching lower bound and attained-minimum statements in
Theorem `labelsize` of
[the manuscript](../observation-thresholds/observation.tex). It also formalizes the
physical sharpness clause of that theorem, through the necessity direction of
Proposition `powercriterion`: for the stated complementary assignment of the two
coded record types, actual four-frame blindness through `k >= 5` forces the
required signed moments to vanish. Its final construction theorem retains the
same quantum and operational certificate used for Theorem `allorders`, adds
explicit four-frame blindness, and joins the lower and upper dimension bounds on
one internally selected source pair.

The source comparison is recorded in
[verification/manuscript-source.json](verification/manuscript-source.json). The `labelsize`
theorem and its complete lower-bound proof are identical at all three compared
revisions:

| Source role | Exact commit |
| --- | --- |
| Original discovery revision | `0ea48977eb5831fd03b8fa08d5ce628e680fb21a` |
| Inherited evidence revision | `e0c9fee2894bab389770d179f208c4fb07064a35` |
| Research branch revision compared by the receipt | `ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3` |

The common theorem-and-lower-proof block has SHA-256
`0c55e77af2929dc7612fb2fea68ccd596491ef29041b165a12f0142e13d79ba2`.
The receipt also records the full manuscript hashes, which differ between the
original and later revisions. It establishes identity of the named block, not
identity of the entire manuscripts or verification of every manuscript claim.

**Completed checking status:** proof source
`c832b4ba6f676325a2af6d11d8016a1d9c134c1b` passed the clean 93-module strict
rebuild, declaration/type audit, full imported-proof fresh kernel replay, and
supplemental direct-body axiom audit locally and on the separate GitHub runner.
All 98 main inputs and three supplemental inputs match the frozen source.
The theorem JSON bytes and raw audit summaries match between the two runs.
The original receipts and logs are retained verbatim; see
[the source binding](verification/source-binding.json),
[the hosted binding](verification/hosted-check.json), and [HANDOFF.md](HANDOFF.md).
The earlier development records remain identified as development evidence.
The reviews are internal AI reviews; separate Lean execution is not an
independently implemented proof kernel or independent human peer review.

All Lean declaration names below are in the `Extensions` namespace. Paths refer
to this packet's `Extensions` directory unless an inherited packet is identified.

## 2. Exact finite-label problem and attained minima

Let `L` be an arbitrary finite label type, let `p : L → ℝ` be strictly positive,
and let `c : L → Bool` record the assignment. A true label belongs to the
manuscript's positive set `S`; a false label belongs to `B'`. Define

\[
b=\sum_{c_l=\mathrm{false}}p_l,
\qquad
s_j=\sum_{c_l=\mathrm{true}}p_l^j-
       \sum_{c_l=\mathrm{false}}p_l^j.
\]

These are the inherited literal definitions `ObservationRealLabelConditions.falseMass p c` and
`ObservationRealLabelConditions.signedMoment p c j`. `ObservationLabelAdmissible.MomentFamily k δ p c` consists
exactly of positivity, `∑ l, p l = 1`, `b <= δ`, and `s_j = 0` for
`2 <= j <= k`. It contains no label-count bound, no polynomial witness, no
next-moment condition, and no quantum conclusion. In particular, it does not
assume cancellation of the first signed moment.

`ObservationLabelAdmissible.FeasibleCount k δ ℓ` enumerates this problem on `Fin ℓ`.
`ObservationLabelAdmissible.ExactFeasibleCount k δ ℓ` adds `s_(k+1) != 0`. The declarations
`ObservationLabelAdmissible.MomentFamily.reindex` and the standard finite enumeration keep this a problem
over arbitrary finite families, including repeated weights and their actual
integer multiplicities.

For every natural `k >= 3` and real `0 < δ <= 1/4`, the packet proves both minima
are attained and, for each minimum separately,

\[
\frac{k^3}{2048\,\delta^2}\le \ell_{\min}
\le 131072\frac{k^3}{\delta^2}.
\]

The results establish the uniform `Theta(k^3/δ^2)` order in `labelsize`, with
absolute constants. They do not assert that the two minima are equal, or that
either displayed constant is optimal.

| Manuscript obligation | Formal declarations | What is discharged |
| --- | --- | --- |
| Finite admissible class with no size premise | `ObservationLabelAdmissible.MomentFamily`, `ObservationLabelAdmissible.FeasibleCount`, `ObservationLabelAdmissible.ExactFeasibleCount` | The hypotheses contain precisely the finite label constraints. |
| Polynomial moment identities | `ObservationLabelLowerAlgebra.polynomial_moment_eq`, `ObservationLabelLowerAlgebra.polynomial_mass_identity` | Required polynomial evaluations follow from the literal signed power sums and the first-mass imbalance. |
| Heavy negative weights and squared vanishing factor `Q` | `ObservationLabelLowerWitness.vanisher`, `ObservationLabelLowerWitness.heavy_card_le`, `ObservationLabelLowerWitness.vanisher_eval_heavy` | The roots, degree estimate, sign, and interval bound are proved for the actual negative labels. |
| The exact Chebyshev cutoff `V` | `ObservationChebyshevCutoff.cutoff`, `ObservationChebyshevCutoff.cutoff_eval_zero`, `ObservationChebyshevCutoff.cutoff_natDegree_le`, `ObservationChebyshevCutoff.cutoff_eval_bounds` | Polynomial division by `X` constructs the removable extension at zero; all interval estimates and degree bounds are proved. No existence or cutoff estimate is supplied to the final theorem. |
| Moment/Cauchy–Schwarz lower argument | `ObservationLabelLowerWitness.lower_bound_of_cutoff` | The finite signed-mass, truncation, moment transfer, and cutoff estimates give the full intermediate cardinality inequality. |
| Uniform constants and the `k=3` case | `ObservationLabelLowerArithmetic.cubic_lower_at_three`, `ObservationLabelLowerArithmetic.cubic_lower_of_floor_bound`; `ObservationLabelLowerBound.label_count_lower_bound` | The square-moment argument handles `k=3`; for `k>=4`, `h=floor(k/4)` and `k<=8h` give the constant `1/2048`. |
| Existing exact upper construction | Inherited `ObservationRealLabelExistence.exists_fin_real_labels`; `ObservationLabelAdmissible.exists_exact_count_upper` | Actual strictly positive normalized real labels, exact moment cancellations, a nonzero next moment, and count at most `131072*k^3/δ^2`. |
| Attained minima with both bounds | `ObservationLabelOptimality.exists_minimum_count_bounds`, `ObservationLabelOptimality.exists_exact_minimum_count_bounds` | The minimum is attained over all finite feasible counts; the lower and upper bounds are combined without a cardinality premise. |

The lower-bound proof explicitly restricts Cauchy–Schwarz to positive labels with
`p_l <= a`, where `a=b/h`. Positive labels above `a` contribute nonpositively to
`p_l J(p_l)`, and heavy negative labels vanish under `Q`. The inequality
`J(x)^2 <= Q(x)V(x)^2` is used only on its proved interval. The nonnegative sum is
enlarged only afterward. This makes the domain restriction in the written
argument explicit and preserves the square on `V`; it introduces no additional
assumption or change to the theorem.

## 3. Literal source matrices and the two Haar experiments

For finite terminal-bit indices `I` and record-coordinate indices `J`, the core
uses the actual binary matrix `H : Matrix I J (ZMod 2)` and

\[
R_{t,u}=\bigotimes_{j\in J}Y_t^{(H^{\mathsf T}u)_j},
\qquad
W_t=\frac{1}{d\,16^{|J|}}\sum_{a,b}
 |a,a\rangle\langle b,b|\otimes R_{t,a+b},
\quad d=2^{|I|}.
\]

These are `ObservationCodedOperators.codedMatrix` and
`ObservationCodedStates.codedCore`; the inherited `ObservationCodedStates.codedCore_apply` proves the
displayed entry formula. The two sources are exactly
`ObservationRealLabelQuantum.realHighSource H p c` and `ObservationRealLabelQuantum.realLowSource H p c`.
They place the orthogonal label inside C, use type zero for true labels in the
high source, and reverse that assignment in the low source. The weights, code,
labels, and matrices are unchanged between the moment, dimension, observation,
and operational statements.

The inherited `ObservationTensorHaar.jointTwirl`, applied to
`ObservationCodedLabels.helperView W`, is the experiment averaging a single
Haar unitary on the **whole C laboratory**, including its label and record. The
same unitary is reused across copies. `ObservationLocalFrames.fourTwirl W`
averages four independent local Haar unitaries, one for each laboratory, each
again persistent across all copies. The C average is not an average of separate
label and record frames.

`ObservationFourFrameReduction.fourTwirl_eq_of_helperView_jointTwirl_eq` proves
that equality of the actual C-only averages implies equality of the actual
four-frame averages at the same copy count. It explicitly reindexes the copy
bases, identifies the C action, and integrates the remaining local actions.
It does not replace either Haar average by an assumed observation criterion.

`ObservationMomentNecessity.FourFrameBlindThrough k H p c` means that these
literal four-frame matrices agree for every natural `m <= k`. It includes the
harmless zero-copy case as well as the manuscript's positive copy counts.

## 4. Necessity of all moments and the missing low-order tests

For every `m >= 4`, the inherited opposing-cycle witness detects a nonzero
`s_m` on the actual source matrices. Its contrapositive is
`ObservationMomentNecessity.signed_moment_eq_zero_of_fourTwirl_eq`.
It assumes full row rank of `H` and a nonempty terminal-bit type `I`.

The second and third moments need different observations. The new crossing
modules establish the actual finite matrix identities for these tests, using
the following permutations in the manuscript's one-based notation:

| Copies | A and B | C | D |
| --- | --- | --- | --- |
| Four | `(12)(34)` | `(12)(34)` | `(14)(23)` |
| Five | `(12)(34)`, fixing 5 | `(125)(34)` | `(14)(23)`, fixing 5 |

Let `P_j` and `Q_j` be the positive- and negative-label power sums. Let
`S_t = ∑ u, pairTrace (codedMatrix H t u)`, the actual open two-cycle matrix.
With `R=|Helper J|`, the formal normalization factors are

\[
\kappa=(dR^2)^{-1},\qquad s=\kappa^2d,
\qquad \mu=\kappa dR.
\]

All three factors are proved nonzero. The literal four-copy contrast is

\[
s^2(P_2^2-Q_2^2)\Delta,
\qquad
\Delta=\operatorname{tr}(S_0^2)-\operatorname{tr}(S_1^2),
\]

and the literal five-copy contrast is

\[
s^2\mu(P_2P_3-Q_2Q_3)\Delta.
\]

The fifth-copy insertion is calculated from the actual C marginal. That
marginal is diagonal in the label/record basis, with diagonal entry
`μ*p_l`, and its insertion replaces `p_l` by `μ*p_l^2`. This supplies the
third label power rather than assuming it from a cycle-count formula.

| Required connection | Formal declarations |
| --- | --- |
| Actual open two-cycle entries and raw local factors | `ObservationCrossingMomentOperators.pairTrace_localPower`; `ObservationCrossingMomentProducts.local_crossing_trace`, `ObservationCrossingMomentProducts.raw_crossing_trace` |
| Four-copy permutation equals the actual trace expression | `ObservationCrossingMomentTrace.fourContraction_crossing_eq` |
| Five-copy permutation inserts the actual C marginal | `ObservationCrossingMomentFive.fiveContraction_eq`, `ObservationCrossingMomentFive.insertC_cMarginal_eq_sum` |
| Actual coded-core normalization and orthogonal labels | `ObservationCrossingMomentStates.pairTrace_codedCore`, `ObservationCrossingMomentStates.pairTraceWith_labelledCore` |
| Actual labelled marginal and insertion | `ObservationCrossingMomentMarginal.cMarginal_labelledCore`, `ObservationCrossingMomentMarginal.insertC_labelledCore` |
| Full-rank code forces a nonzero contrast | `ObservationCrossingMomentCoefficient.crossingSum_trace_mul`, `ObservationCrossingMomentCoefficient.crossingWeight_sum_lt`, `ObservationCrossingMomentCoefficient.crossingSum_trace_ne` |
| Contrasts for the same real high/low sources | `ObservationCrossingMomentTests.real_sources_four_test_difference`, `ObservationCrossingMomentTests.real_sources_five_test_difference` |
| Actual four-/five-copy Haar equality forces `s_2=s_3=0` | `ObservationCrossingMomentNecessity.signedMoment_two_three_of_fourTwirl_eq` |

The contrast theorem derives `Δ != 0` from full row rank and nonempty `I`.
Code-word injectivity kills unequal code words, and a nonzero code word gives a
strict local coefficient difference. No crossing formula or contrast hypothesis
is present in the final necessity theorem. Actual Haar equality yields equality
of invariant-observable traces through the inherited
`ObservationLocalFrames.trace_copyObservable_fourTwirl`. The four-copy test gives `P_2=Q_2>0` by
nonnegative square masses and normalization; the five-copy test then gives
`P_3=Q_3`.

For sufficiency, `ObservationMomentSufficiency.label_card_ge_order` derives
`k <= |L|` from the moment family and `δ <= 1/4`. Its vanishing-polynomial
argument supplies the stable-dimension condition required by the inherited
C-only Haar theorem. `ObservationMomentSufficiency.helper_jointTwirl_eq_of_momentFamily` and
`ObservationMomentSufficiency.fourFrameBlindThrough_of_momentFamily` therefore have no supplied label-count
or stable-range premise.

The resulting `ObservationPhysicalLabelOptimality.fourFrameBlindThrough_iff_moments`
proves the exact physical equivalence for `k >= 5`, positive normalized weights,
`b <= δ <= 1/4`, nonempty `I`, and full row rank of `H`.
`ObservationPhysicalLabelOptimality.momentFamily_of_fourFrameBlindThrough` gives the reverse implication without
requiring the upper restriction on `δ`.

## 5. Physical minima use actual averaged matrices

For a fixed actual full-rank nontrivial coded core `H`,
`ObservationPhysicalLabelOptimality.PhysicalFeasibleCount H k δ ℓ` is defined by
the existence of positive normalized weights on `Fin ℓ`, false mass at most
`δ`, and `ObservationMomentNecessity.FourFrameBlindThrough k H p c`. **No signed-moment or label-cardinality
premise appears in this definition.**

`ObservationPhysicalLabelOptimality.ExactPhysicalFeasibleCount H k δ ℓ` adds inequality of the actual four-frame
averages at `k+1`. The first signal is an inequality between quantum matrices,
not an assumed nonzero moment.

For `k >= 5` and `δ <= 1/4`, `ObservationPhysicalLabelOptimality.physicalFeasibleCount_iff` and
`ObservationPhysicalLabelOptimality.exactPhysicalFeasibleCount_iff` identify these physical classes with their
respective finite moment classes. The exact equivalence also proves that
vanishing of the next moment would extend actual blindness to `k+1`; it does
not infer necessity from a one-way witness theorem alone.

For every fixed full-rank `H` with nonempty `I`, every `k >= 5`, and every
`0 < δ <= 1/4`, the theorems `ObservationPhysicalLabelOptimality.exists_physical_minimum_count_bounds` and
`ObservationPhysicalLabelOptimality.exists_exact_physical_minimum_count_bounds` give attained physical minima,
each satisfying

\[
\frac{k^3}{2048\,\delta^2}\le\ell_{\min}
\le131072\frac{k^3}{\delta^2}.
\]

`ObservationPhysicalLabelOptimality.physical_label_count_lower_bound` also applies directly to any finite positive
normalized complementary-label family with actual four-frame blindness in that
regime. The constants are independent of the chosen full-rank coded core.
This is the physical sharpness clause of `labelsize` within the stated
construction.

## 6. One constructed quantum family, matching dimensions, and operational scope

`ObservationPhysicalLabelOptimality.exists_fourLab_exact_threshold_with_matching_bounds`
takes only natural `n,k` with `n >= 1`, `k >= 3`. It selects the actual full-rank
binary `n` by `4n` code, the finite labels, and their real probabilities internally.
For the same selected sources, with `d=2^n` and `δ=d^-2`, it supplies the inherited
`ObservationFourLabPolynomial.OptimizedFourLabCertificate`, explicit four-frame blindness through `k`, a
four-frame signal at `k+1`, and the matching lower bounds. The certificate
supplies the corresponding upper bounds:

\[
\frac{k^3d^4}{2048}\le |L|\le131072\,k^3d^4,
\qquad
\dim D=d^8,
\qquad
\frac{k^3d^{12}}{2048}\le\dim C\le131072\,k^3d^{12}.
\]

The constructed labels are not asserted to attain either minimum. They satisfy
the same order bounds, and the separate minimum theorems prove optimal order
within the complementary-label class.

The inherited certificate concerns literal positive trace-one source matrices,
an explicit global unitary conjugation, equal characteristic polynomials, equal
reductions on every proper subset of the four laboratories, the stronger
C-only blindness through `k`, and an invariant Hermitian witness at `k+1`.
Its operational conclusions remain:

- An actual finite local high-source protocol has unconditional squared Bell
  fidelity at least `1-d^-2`.
- An actual product-reset protocol on the low source has Bell overlap exactly
  `1/d`.
- Every actual completely positive, trace-preserving, completely
  PPT-preserving channel across the `BD | A(label,C)` cut has low-source Bell
  overlap at most `(1+(81/128)^n)/d + d^-2`.

The inherited finite local protocol grammar and the proved recursive
`ObservationMeasuredLOCC.LocalIntegralClosure` are included in this PPT converse class. The explicit
high protocol also has its inherited four-local factorization; the argument
does not identify arbitrary grouped operations with four-local protocols.
These operational claims and their representation boundary are documented in
[the converse claim map](../four-lab-converse/CLAIM_MAP.md) and
[the measured-instrument repair record](../four-lab-converse/reviews/measured-instrument-repair.md).
The displayed numerical bounds guarantee a strict fidelity gap for `n >= 2`;
the low upper bound at `n=1` alone is too coarse to establish such a gap.

## 7. Completion boundary

| Claim | Precise range and status of the statements |
| --- | --- |
| Uniform algebraic label-count lower bound and both attained moment minima | `k >= 3`, `0 < δ <= 1/4`; completed Lean endpoints, clean local and hosted verification passed. |
| Construction with actual C-only/four-frame threshold and matching same-family dimensions | `n >= 1`, `k >= 3`; completed endpoint retaining the inherited operational certificate. |
| Actual four-frame blindness implies all moments; physical feasible classes and their attained minima | `k >= 5`, full row rank, nonempty terminal-bit type, positive normalized labels; the minimum bounds also require `0 < δ <= 1/4`. |
| Full clean replay and source-bound packet verification | Passed locally and on the separate hosted runner; exact inputs, theorem types, raw axioms and retained file hashes agree. |

The use of five copies in the third-moment reverse bridge is explicit. This
packet does not claim that blindness through only `k=3` or `k=4` already forces
the third signed moment to vanish. The construction and the algebraic lower
bound nevertheless hold in those regimes.

The physical optimum is over complementary labels on the stated coded record
family. It does not bound arbitrary quantum constructions, minimize over every
possible source architecture, or prove an unrestricted helper-dimension optimum.
A first nonzero invariant at `k+1` does not give a decision procedure with a
prescribed fixed error using `k+1` copies, or a quantitative lower bound on its
signal strength.

The universal finite-dimensional PPT-channel converse and concrete finite
protocols remain the certified operational statements. A representation theorem
for all jointly measurable continuous adaptive LOCC policies is outside this
packet; nodewise integral closure is not such a theorem. Exact type-one erasure
attainment, its posterior/rank decoder calculation, and the exact optimized
`codefidelity`/`weightedf` equalities also remain outside the certificate. No
full-rank perturbation consequence or later estimation/sample-complexity
corollary is certified by this label-count completion.
