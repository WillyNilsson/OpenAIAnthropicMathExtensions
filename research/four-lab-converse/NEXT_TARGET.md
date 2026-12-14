# Next target: close the optimized helper-C dimension

Date: 2026-12-14. Read-only mathematical/API audit by `coded_core_design`.

This is a proposed proof plan, not a new verification claim. No Lean
implementation of the real-label construction was made during this audit.
The reference is `allorders`, the upper-bound proof of `labelsize`, and
`movelabels` in `research/observation-thresholds/observation.tex`, source
SHA-256 `ced37caaa697c3668fd0102afe3f9f89e934874f296e6e305b7d3f1e82e638cc`.

## The remaining scientific objective

Prioritize the real-label **upper bound** needed for the helper-C size in
Theorem `allorders` (Theorem 67 in the current manuscript). The rational
family already supplies the observation and operational separation, but
its label cardinality

\[
 \prod_{j=2}^{k}(1+R^j),\qquad R=d^2+1,
\]

does not give the claimed polynomial dependence on `k` and `d`.

The minimum new mathematical endpoint is an absolute constant `C > 0`
such that, for every integer `k >= 3` and real `0 < delta <= 1/4`, there
are a finite label set `L`, strictly positive real probabilities `p_l`,
and a Boolean assignment `c_l`, satisfying

\[
\begin{aligned}
 &\sum_l p_l=1,\qquad
 b:=\sum_{c_l=\mathrm{false}}p_l\le\delta,\\
 &s_j:=\sum_l (\mathbf1_{c_l=\mathrm{true}}
                  -\mathbf1_{c_l=\mathrm{false}})p_l^j=0
                 &&(2\le j\le k),\\
 &s_{k+1}\ne0,\qquad
 k\le |L|\le C k^3\delta^{-2}.
\end{aligned}
\]

The lower bound `k <= |L|` is a convenient derived property of this
construction, needed to discharge the current Haar library's stable
dimension hypothesis. It must not be silently supplied at the final
physical endpoint. No rationality of the probabilities is required.

Use the already proved actual code existence with `n >= 1`, `d = 2^n`,
and `4*n` coordinates, and set `delta = d^(-2)`. Then the **same states**
formed using these labels have

\[
 \dim A=\dim B=d,\qquad
 \dim D=4^{4n}=d^8,\qquad
 \dim C=|L|d^8\le C k^3d^{12}.
\]

Thus only the upper bound in `labelsize` is needed for this part of
Theorem 67. Its matching lower bound, necessity of the missing lower
moments, exact type-one erasure attainment, and exact weighted optimum
identities can follow afterward. They should not delay this dimension
closure. The separate scope issue for arbitrary abstract continuous LOCC
policies remains explicit; the universal PPT upper bound and concrete
finite high/reset protocols are already the operational interfaces.

## Reuse the quantum proof through arbitrary real labels

Define the new sources by the existing
`labelledCore H (fun l => (p l : Complex)) c` and its Boolean reversal.
Here `c = true` selects core type zero. No new coded matrices, transpose
conventions, local decoders, or Haar measures are required.

| Required conclusion | Existing interface | New obligation |
|---|---|---|
| Positive, trace-one actual sources | `ObservationLabelDensity.labelState_posSemidef`, `labelState_trace`; `ObservationCodedStates.codedState_posSemidef`, `codedState_trace` | Supply positive `p` and its sum, then transport through `labelCorePack`. Existing convenience endpoints are rational-specific. |
| Equal global spectra | `ObservationLabelEquivalence.labelledUnitary`, `labelState_unitary_conjugation`, `charpoly_eq_of_unitary_conjugation`; `codedState_unitary_conjugation` | Generalize the short rational-label wrapper to the arbitrary `c`; use the literal label-controlled global unitary. |
| Every proper reduced state agrees | `ObservationCodedLabels.labelledCore_all_proper_reductions` | Already accepts arbitrary labels, weights, and assignments. |
| C-only persistent-Haar equality through `k` | `ObservationFourLabBlindness.jointTwirl_labelled_eq_of_signed_moments` | Supply the exact signed moments and `m <= card (L x Helper J)`. Derive the latter from `m <= k <= card L` and nonempty helper. |
| First difference at `k+1` after all four persistent frames | `ObservationLabelWitness.fourContraction_labelled_ne`, `finRotate_sameCycle_of_two_le`; `ObservationCodedObservation.coreWitness_ne`; `ObservationLocalFrames.fourTwirl_ne_of_contraction_ne` | Cast the real nonzero `s_(k+1)` to Complex; instantiate `W b = codedCore H (!b)`, with terminal pair swaps and the genuine full C cycle/opposite D cycle. The selected full-rank code derives the core gap. |
| Physical Hermitian distinguishing observable | `ObservationHermitianWitness.hermitian_witness_of_contraction_ne` | Reuse the same contraction gap and source positivity. |
| Achievable high overlap at least `1 - delta` | `ObservationCodedFidelity.labelDecode_overlap_lower`; `ObservationOperationalDecoder.highMap_finiteLOCC`, `highMap_overlap` | True-label mass is `1-b`. All these interfaces already allow an arbitrary finite label type. |
| Universal low overlap at most `f_H + delta` | `ObservationLabeledCover.labelledCore_ppt_bound`, `label_mixture_le`, `codeFraction_nonneg` | Apply to `!c`, whose type-zero mass is `b`; use `b <= delta`. |
| Actual lower baseline `1/d` | `ObservationResetProtocol.resetMap_finiteLOCC`, `resetMap_bellOverlap` | Use the new source's trace-one theorem. |
| Good code and D dimension | `ObservationCodeExistence.exists_good_fourfold_code`; `ObservationFourLabConverse.helper_dimension_of_card` | Reuse unchanged; the label construction is independent of the chosen code. |

The current `RationalFourLabCertificate` and rational convenience endpoints
must be supplemented by a general-label wrapper and then an existential
optimized-label endpoint. A generic theorem with assumed moments/count
is useful composition infrastructure, but is not completion of the
scientific target until the real-label existence theorem supplies every
such premise.

## Minimal analytic construction from the manuscript

Write `m = k-1`, index nodes by `i = 1,...,m`, and set

\[
 h=\frac{\delta}{4k^3},\quad
 x_i=h(i-\tfrac12)^2,\quad
 L_i=\left\lceil\frac{k^3}{i^{7/2}}\right\rceil,\quad
 N=\left\lceil\frac{2^{16}k^3}{\delta^2}\right\rceil,\quad
 T=\frac1N,\quad\rho=\frac1{64}.
\]

For Lean, `i^3 * sqrt i` can replace `i^(7/2)` in the denominator after
proving the positive-real identity. This avoids unnecessary real-power
normalization in the central estimates. The multiplicities must be
natural numbers obtained from actual ceilings, with their lower and upper
bounds proved.

Keep `L_i` copies of each `x_i` on the negative side. On the positive side,
take `N` copies of `t` and `L_i` copies of moving nodes `y_i(t)`. The initial
conditions are `y_i(0)=x_i`; solve

\[
 L_i y_i(t)y_i'(t)=-Nt\,\ell_i(t;y(t)),\qquad
 \ell_i(t;y)=\prod_{j\ne i}\frac{t-y_j}{y_i-y_j}.
\]

Four connected proof components suffice.

### 1. Quantitative node-box estimates

On the literal box

\[
 |y_i-x_i|\le\rho h\sqrt i,\qquad 0\le t\le T,
\]

prove that every node is positive, nodes are pairwise distinct, and
`t < y_i`. In particular the manuscript's bounds
`y_i >= h*i^2/8` and `T <= h/128` are sufficient. All divisions in the
vector field then have proved nonzero denominators.

The central uniform estimate is

\[
 |\ell_i(t;y)|\le\frac8i.
\]

Its written proof decomposes into the explicit starting-node formula

\[
 |\ell_i(0;x)|=
 \frac{2\prod_{j=1}^m(j-\tfrac12)^2}
 {(i-\tfrac12)(m-i)!(m+i-1)!}\le\frac4i,
\]

and controlled numerator/denominator perturbations. The relevant finite
estimates are `sum j^(-3/2) <= 3` and
`sum_(a=1)^(i-1) 1/a <= 2*sqrt i`. Numerators grow by at most
`exp(12*rho)`; reciprocal denominators by at most `exp(20*rho)`.
Since `exp(1/2) < 2`, their product gives the displayed factor two.

This is the highest-value missing estimate. A finite list of numerical
instances or approximate products will not establish its uniform `k`
quantifier. The audit found the manuscript's constants mutually
consistent, but none of these bounds is claimed machine-checked here.

### 2. A bounded solution on the whole required interval

There is a shorter proposed route than implementing a general maximal-ODE
continuation theorem. Use weighted coordinates

\[
 z_i=\frac{y_i-x_i}{h\sqrt i}.
\]

The box becomes the ordinary sup-norm closed ball `norm z <= rho` in
`Fin (k-1) -> Real`. From component 1 and
`L_i >= k^3/i^(7/2)`, the rescaled vector field obeys

\[
 |z_i'|\le\frac{64Nt}{h^2k^3}
       \le\frac{64}{h^2k^3}=:M.
\]

The literal parameter choice gives

\[
 MT=\frac{64}{Nh^2k^3}\le\frac1{64}=\rho.
\]

This is exactly the growth/time condition of the pinned mathlib
`IsPicardLindelof` structure, with center zero, initial deviation zero,
ball radius `rho`, and time interval `[0,T]`. Its theorem does **not**
require the Lipschitz constant times `T` to be small. An arbitrary finite
uniform Lipschitz constant suffices; smoothness on a neighborhood of the
compact time-box, with separated nonzero denominators, can supply it.

Available pinned sources are
`Mathlib/Analysis/ODE/PicardLindelof.lean` and
`Mathlib/Analysis/ODE/ExistUnique.lean`. Relevant declarations include
`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`,
`ODE.FunSpace.exists_isFixedPt_next`, and
`ODE.FunSpace.compProj_mem_closedBall`.

Keep the solution's box membership in the exported theorem. The convenient
differential-form existence endpoint omits that fact from its conclusion;
its bounded `FunSpace` proof retains it. A small wrapper extracting both
the differential equation and this proved membership is sufficient.
Merely obtaining a formal solution to the totalized rational expression,
without retaining noncollision/positivity, would not justify component 3.

The sharper integrated displacement estimate from the manuscript is
`|y_i(T)-x_i| <= 32*sqrt i/(N*h*k^3) <= rho*h*sqrt i/2`. It is useful if
desired, but the full-interval bounded Picard route already provides the
box needed for the moment proof. This route is an unimplemented inference
from the inspected library APIs and the displayed inequalities.

### 3. Exact moments and a strict next moment

Define the unnormalized signed moments

\[
 D_j(t)=Nt^j+\sum_i L_i\bigl(y_i(t)^j-x_i^j\bigr).
\]

Lagrange interpolation at the distinct nodes gives

\[
 D_j'(t)=jNt\left(t^{j-2}-\sum_i\ell_i(t;y)y_i^{j-2}\right)=0
 \quad(2\le j\le k).
\]

Since `D_j(0)=0`, these moments vanish **exactly** at `T`.
For the next degree, the monic interpolation remainder gives

\[
 D_{k+1}'(t)=(k+1)Nt\prod_i(t-y_i(t)).
\]

Its sign is the fixed sign `(-1)^(k-1)` and its magnitude is strictly
positive for `0<t<=T`. Hence `D_(k+1)(T) != 0`. Keep nonzero as the
interface; requiring one fixed positive orientation for every parity of
`k` would be incorrect.

Reuse `Mathlib/LinearAlgebra/Lagrange.lean`, especially `Lagrange.basis`,
`Lagrange.eq_interpolate`, `Lagrange.nodal_monic`, and
`Lagrange.eval_nodal`. Connect the displayed product to those definitions
once. This avoids building an independent interpolation library. Use a
derivative/strict-monotonicity or integral argument with its endpoint
continuity hypotheses explicitly proved.

### 4. Expand the finite labels, normalize, and count them

An explicit index type is

```text
Fin N + ((Sigma i : Fin (k-1), Fin (L_i)) x Bool).
```

The first summand has positive unnormalized weight `T`; in the second,
`true` has weight `y_i(T)` and `false` has weight `x_i`. The normalizer is

\[
 Z=NT+\sum_iL_i\bigl(y_i(T)+x_i\bigr)
   =1+\sum_iL_i\bigl(y_i(T)+x_i\bigr)>1.
\]

Every normalized weight is positive. The negative mass is at most
`sum L_i*x_i <= delta`, since division by `Z>1` can only decrease it.
Moment cancellation and the strict next moment survive division by
`Z^j`; establish this literal finite-sum identity, not just an informal
normalization argument.

The cardinality is `N + 2*sum L_i`, and it is at least `N >= k`.
The ceiling bound and the same finite sum estimates give

\[
 N+2\sum_iL_i
 \le 2^{16}k^3\delta^{-2}+1+6k^3+2k
 \le 2^{17}k^3\delta^{-2}.
\]

The deliberately loose final absolute constant avoids any need to
optimize ceilings. It is a proposed explicit bound to prove, not a
checked declaration. With `delta=d^(-2)` it gives
`dim C <= 2^17 * k^3 * d^12` and discharges the existing Haar dimension
gate without padding or a new commutant theorem.

## Existing root-certificate machinery: reuse with care

`ObservationComparison.certified_root` and `matched_unmatched` already
prove actual root existence/uniqueness and a strict extra-power inequality
from explicit inverse, residual, row-variation, and box hypotheses. The
manuscript also has a specific 31-node integer certificate for `k=32`.
These are useful independent checks and possible alternative foundations.

They do not currently prove the needed uniform `for every k,delta`
existence theorem. A Newton-certificate route would still have to derive
all inverse/residual/variation hypotheses uniformly, with the polynomial
label count. Verifying one certificate or assuming those bounds would
leave the central dimension claim open. The bounded ODE route above
tracks the supplied general proof more directly.

## Completion and handoff conditions

The next work packet should end with a theorem quantifying over every
`n>=1` and `k>=3` that selects both the actual code and the real labels and
uses the same two source matrices for spectra, all proper reductions,
C-only blindness, the first four-frame difference, high/reset protocol
bounds, the universal PPT low bound, and both helper dimensions.

The final theorem must supply the label moments, first nonzero moment,
normalization, cardinality, and Haar size condition internally. Record
any mathematical changes to the manuscript constants or construction;
do not replace exact moments by an approximation. Compile and replay the
new proof closure and audit the operational and label interpretations
before registering completion. No such completion is asserted by this
planning note.
