# Claim map: exact Bell fidelities of the actual four-laboratory sources

## Checking status

**This is a draft source-to-statement map; full packet verification is pending.**
All seven current mathematical modules and the combined declaration audit
passed targeted strict development compilation. The audit reports 1,176 public
theorem statements, including 52 new statements, with only the three standard
axioms. The complete clean source rebuild, fresh kernel replay and raw-body
audit still require completed checking of this exact source. Targeted passes
using the previously verified inherited objects do not substitute for those
full gates.

The final composition received a serialized 45-second development attempt
without compiler output and was stopped at the timeout. The source hash was
unchanged. That attempt is a failure to obtain checking evidence, not a proof
failure or a successful verification. Its local receipt is retained under
`verification/local-import-diagnostics/exact-fourlab-bounded-45s.json`. The local environment also stalled
on import-only checks. No full clean replay, raw proof-body audit or hosted
success is asserted here. Those remain acceptance requirements, together with
source-bound evidence and the independent reviews in [reviews/](reviews/).

The statement descriptions below say what the current candidate declarations
claim. They must be read with this checking boundary.

## Manuscript, source identity and conventions

The mathematical source is
[observation.tex](../observation-thresholds/observation.tex), specifically
`codedomega`, `codefidelity`, `weightprofile`, `weightedf` and `allorders`.
The worktree begins at the completed PR28 head
`7798edf53cd771b2f7e9a16eedace03331efe3b0`. The inherited mathematical source
pins, including the previous round's frozen proof source
`c832b4ba6f676325a2af6d11d8016a1d9c134c1b`, are recorded individually in
[UPSTREAM.json](UPSTREAM.json). The inherited modules are inputs to the new
full rebuild; their previous successful verification does not certify new
composition proofs.

Let `I`, `J` and `L` be finite index types, let
`H : Matrix I J (ZMod 2)`, and write

\[
d=2^{|I|},\qquad
w_H(u)=2^{-\operatorname{wt}(H^{\mathsf T}u)},\qquad
f_H=\frac1d\sum_u w_H(u),\qquad
b=\sum_{\{i:c_i=\mathrm{false}\}}p_i.
\]

These quantities are the existing `Fintype.card (Bits I)`, `wordWeight H u`,
`totalWeight H / (Fintype.card (Bits I) : ℝ)` and `falseMass p c`.
The source `codedCore H false` is manuscript \(W_0\), and
`codedCore H true` is \(W_1\). In the high labelled source, a true value of
`c i` selects type zero and a false value selects type one. Thus `falseMass`
is exactly the manuscript's \(b_*\); the low source complements every type.

The statements concern the literal matrices `codedCore`, `realHighSource`
and `realLowSource`. The existing equality with `preparedState` connects the
Fourier form to the actual uniform phase-record preparation. The maps
`coreCut` and `labelCut` reindex those same matrices into the grouped
\(BD\mid AC\) input space, with the orthogonal label included at \(C\).
The output order is \(BA\), and the actual Bell-overlap equality handles that
swap. The standalone unlabelled theorem uses `coreCut` directly: it does not
depend on an unproved identification with an additional singleton label.

## Exact manuscript mapping

All declaration names in this table are fully qualified. Their checking
status is as stated above.

| Manuscript claim or proof step | Exact candidate declaration | Hypotheses and scope |
| --- | --- | --- |
| `codefidelity`: the actual complete decoder attains \(1\) on \(W_0\) and \(f_H\) on \(W_1\) | `Extensions.ObservationExactDecoder.bellOverlap_decode_codedCore` | Arbitrary finite `I`, `J` and arbitrary binary `H`; no rank or nonempty-index premise. |
| `codedomega` preparation interpretation for the same evaluation | `Extensions.ObservationExactDecoder.bellOverlap_decode_preparedState` | The existing preparation equality is used on the actual source, with the same arbitrary finite code. |
| `codefidelity`: matching upper bound on the literal unlabelled input | `Extensions.ObservationExactCoreOptimum.codedCore_ppt_bound` | Every actual channel satisfying `IsPPTChannel`; no assumed decoder value, trace norm or supplied source normalization. |
| `codefidelity`: an attained optimum, rather than only a decoder value | `Extensions.ObservationExactCoreOptimum.codedCore_finiteLOCC_maximum`, `Extensions.ObservationExactCoreOptimum.codedCore_localIntegralClosure_maximum`, `Extensions.ObservationExactCoreOptimum.codedCore_ppt_maximum` | Actual `IsGreatest` statements for attainable values in each explicitly defined class; arbitrary finite `H`. |
| Erasure argument: the best conditional phase guess has success \(2^{-\operatorname{rank}H_S}\) | `Extensions.ObservationErasureProfile.erasureSuccess_eq_rank`, `Extensions.ObservationErasureProfile.erasureGuessProbability_le`, `Extensions.ObservationErasureProfile.randomized_erasure_guess_le` | A literal finite uniform erased-bit experiment. Randomized guesses have nonnegative weights summing to one. No full-rank premise. |
| Erasure character count and `weightprofile` | `Extensions.ObservationErasureProfile.erasureSuccess_eq_character_count`, `Extensions.ObservationErasureProfile.halfErasureSuccess_eq_rank_average`, `Extensions.ObservationErasureProfile.halfErasureSuccess_eq_totalWeight` | Finite sums over erased sets and actual phase fibers; the rank and annihilator-cardinality identities are derived. |
| Equality of the actual quantum value and the independently defined half-erasure value | `Extensions.ObservationErasureProfile.bellOverlap_decode_type_one_eq_halfErasure` | Equality of scalar operational values; it does not identify all physical measurement records or their conditional laws. |
| `weightedf`: exact weighted attainment and universal upper bound | `Extensions.ObservationExactLabelFidelity.labelled_exact_optimum` | Arbitrary finite nonnegative real weights; normalization is unnecessary for this homogeneous matrix statement. |
| `weightedf`: \(F_+=1-b(1-f_H)\), \(F_-=f_H+b(1-f_H)\) | `Extensions.ObservationExactLabelFidelity.real_sources_exact_optima` | Nonnegative real weights summing to one. No rank, moment-cancellation or observation-blindness premise. |
| `allorders`: the same internally selected quantum family, now with exact optima | `Extensions.ObservationExactFourLab.exists_fourLab_exact_fidelity` | Only integers \(n\ge1\), \(k\ge3\). Code, positive normalized labels, code bound, decoder values and operational upper bounds are obtained internally. |
| Additional quantitative separation, including \(n=1\) | `Extensions.ObservationExactFourLab.optimized_exact_gap_bounds` | An existing `OptimizedFourLabCertificate` for the same code and labels, and \(n\ge1\). The final existence theorem discharges that certificate premise internally. |

## What makes the optimum an actual operational assertion

The type-one decoder proof evaluates the complete output matrix. Its
maximally correlated entries are

\[
\langle a,a|\operatorname{decode}(W_1)|b,b\rangle
  =\frac1d w_H(a+b),
\]

and entries outside that support vanish. The proof sums all helper
computational-basis outcomes and uses the actual flag-controlled phase
correction. Taking overlap with the full maximally entangled target gives
\(f_H\). This is an unconditional output; there is no success branch,
postselection or product-of-marginals fidelity in the statement.

For the unlabelled core, `coreMap` is the actual complete local map on
`coreCut`. The declaration
`Extensions.ObservationExactCoreOptimum.coreMap_coreCut` identifies its
entire output with the previously defined decoder, up to the explicit
terminal swap. The matching upper bound uses the existing type-dependent
partial-transpose cover of the same matrix. It quantifies over channels
that are completely positive, trace preserving and completely positive
after the specified input/output partial-transpose conjugation. No
characterization of all LOCC guessing effects is assumed.

For the labelled sources, the complete `highMap` measures the label and
helper registers and applies the same phase correction. Its value is

\[
\sum_i p_i\begin{cases}1&c_i=\mathrm{true},\\f_H&c_i=\mathrm{false}.
\end{cases}
\]

The linear identities
`Extensions.ObservationExactLabelFidelity.labelDecode_exact` and
`Extensions.ObservationExactLabelFidelity.highMap_exact` hold even for signed
real weights. Nonnegativity enters the matching cover argument in
`labelled_exact_optimum`; a total weight of one is needed to interpret the
mixture as a density matrix and simplify the values to `weightedf`.
Zero-weight labels are allowed in these general exact-optimum results.
The final construction retains the earlier strictly positive labels.

The definitions `coreBellValues` and `bellValues` contain precisely values
attained by actual channels in a specified class. They do not contain a
bound, an optimality premise or a presumed decoder identity.
`Extensions.ObservationExactLabelFidelity.ExactBellOptimum` records both
actual decoder membership and a universal matching PPT upper bound. Its
consequences
`Extensions.ObservationExactLabelFidelity.ExactBellOptimum.finiteLOCC_maximum`,
`Extensions.ObservationExactLabelFidelity.ExactBellOptimum.localIntegralClosure_maximum`
and
`Extensions.ObservationExactLabelFidelity.ExactBellOptimum.ppt_maximum`
are therefore attained `IsGreatest` statements, not supremum notation
standing in for an unproved optimization.

### Channel classes and the four physical laboratories

The formal `FiniteLOCC` grammar is adaptive across the grouped cut
\(BD\mid AC\). It allows more joint local operations than the four separated
physical laboratories. The concrete decoder, however, has the inherited
four-laboratory factorization: \(C\) and \(D\) perform their local complete
measurements, classical outcomes are announced, and \(B\) makes the local
phase correction while \(A\) is untouched. Thus the attaining operation
uses the original four laboratories, whereas the upper bound applies to
the larger explicit PPT relaxation.

The exact finite decoder also belongs to `LocalIntegralClosure 2`.
`Extensions.ObservationExactIntegralDecoder.highMap_localIntegralClosure`
and `Extensions.ObservationExactCoreOptimum.coreMap_localIntegralClosure`
embed its two finite common-output instruments as actual counting-measure
integral steps, including the integrability obligations. The maximum over
the integral class is over channels satisfying
`∃ rounds, LocalIntegralClosure rounds F`.

These assertions use the existing precise recursive class. They do not
prove that every jointly measurable, history-dependent policy in an
unrestricted operational language has such a representation. There is
also no generic conversion of every outcome-dependent-dimension finite
protocol into this common-output integral grammar.

## Erasure interpretation and its boundary

For a fixed erased set \(S\), `erasureGuessProbability` is the literal number
of uniform erased strings mapped to a proposed phase, divided by the
number of such strings. The algebra shows that the phase is uniform on the
image of the restricted matrix; translating by a known contribution gives
a coset. Guessing zero attains the largest fiber probability, and an
arbitrary independent randomized guess cannot exceed it.

`halfErasureSuccess` is a separately defined average over every subset of
`J`, each with weight \(2^{-|J|}\). The module derives

\[
\frac1{2^{|J|}}\sum_{S\subseteq J}2^{-\operatorname{rank}H_S}
 =\frac1d\sum_u2^{-\operatorname{wt}(H^{\mathsf T}u)}
 =\operatorname{bellOverlap}(\operatorname{decode}(W_1)).
\]

This establishes the rank-average formula and its equality to the actual
quantum decoder value. It does not claim that a complete probability
space of all quantum measurement outcomes has been constructed and
identified, outcome by outcome, with this classical erasure experiment.
In particular, the manuscript's conditional-record explanation is not
silently treated as a proved measure-theoretic representation theorem.
The direct quantum matrix calculation establishes attainment without that
additional representation claim.

## Same-family completion and the new positive gap

`Extensions.ObservationExactFourLab.ExactFourLabCertificate` extends the
existing optimized certificate for exactly the same `H`, `p` and `c`.
Its proposed existence theorem retains positive trace-one sources,
identical global spectra, all proper marginal equalities, and the
internally selected full-row-rank code with \(|J|=4n\).
It also retains the actual persistent-frame statements: averaging only
\(C\) hides the source through \(k\) copies; averaging all four independent
local frames hides it through \(k\) and gives an inequality at \(k+1\).
Each unknown frame is held fixed across the copies. The C-only to
four-frame bridge and the literal next-order witness are inherited from
the previous packet, not replaced with a label-level surrogate.

The same certificate carries \(d=2^n\), \(\dim D=d^8\), and

\[
\frac{k^3d^4}{2048}\le |L|\le131072\,k^3d^4,
\qquad
\frac{k^3d^{12}}{2048}\le\dim C\le131072\,k^3d^{12}.
\]

These are the inherited matching bounds for this constructed family.
The previous universal physical label lower bound is scoped to the
complementary coded construction and \(k\ge5\). This new theorem does not
extend physical moment necessity to \(k=3\) or \(k=4\), and none of these
dimension statements is a lower bound for unrestricted quantum sources.

The exact values supply the additional same-source separation

\[
\begin{aligned}
F_+-F_-&=(1-2b)(1-f_H)\\
&\ge\left(1-\frac2{d^2}\right)
      \left(1-\frac{1+(81/128)^n}{d}\right)>0
      \qquad(n\ge1).
\end{aligned}
\]

Here \(b\le d^{-2}\) and the good-code estimate are inherited, proved
properties of the internally selected family. Both displayed factors
are positive already at \(n=1\). This is stronger than comparing the
old separate coarse high and low bounds, which alone did not establish
strict separation in that smallest case. The earlier bounds and their
documented limitation remain unchanged.

The new packet targets exact known-source conversion values and their
composition with the completed observation theorem. It does not turn a
nonzero \((k+1)\)-copy signal into a fixed-error discrimination guarantee,
establish later estimation claims, or complete the unrestricted measurable
adaptive-policy representation problem. Integration, scientific assessment
and publication readiness remain with the research supervisor.
