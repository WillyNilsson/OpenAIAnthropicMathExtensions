# Rational realization of the sharp positive floor

## Combined integration

The four realization declarations and five analytic interfaces are registered
in the 666-declaration root union and passed strict combined compilation,
recursive axiom/type auditing and fresh Lean replay. The companion attainment
module also passed that replay. See the
[combined receipt](../../supervision/2026-12-14/formalization-continuation/FORMALIZATION_EVIDENCE.json)
for exact source mapping and separate release-gate status. The following
isolated handoff describes the earlier checkpoint and remains useful for
reproducing its construction; it does not override the combined result.

## Isolated handoff history

The rational-channel epsilon theorem in
`Extensions/PositiveFloorRealization.lean` has **passed strict emitted-object
compilation and a compiled axiom/type audit**. The continuation now has four
authored public realization statements; together with the five analytic
interfaces, the compiled audit inspected nine public statements and every
local private declaration. Exact types and source/object hashes are in
[PositiveFloorApproximationEvidence.json](PositiveFloorApproximationEvidence.json).
This is a separate follow-on package, excluded from the supervisor's successful
combined replay of 650 declarations and its frozen PR head
`a5f301f7207c103d8a4a829f4367bae795c90aec`. The analytic checkpoint at
`7a1d5c7f7e9c60431c54029bdfd932c5ee945e04` remains preserved as its exact
original version. Earlier constructor and API evidence snapshots remain in
[PositiveFloorRealizationEvidence.json](PositiveFloorRealizationEvidence.json)
and
[PositiveFloorApiEvidence.json](PositiveFloorApiEvidence.json).

The refreshed preflight observed main at
`c1cc4ed2175f0a132aceaeaaf729dcab3da87dc0`. The new main collaboration
instructions and the shared research overview were read before extending
the existing owned reservation. The source branch remains
`formalize/2026-12-14-positive-floor`; no shared registry, umbrella or
manuscript is edited here.

## Exact compiled construction

Let `B > 1` and `r > 1` be rational, let `k > 0` and `m ≥ 0` be integers,
and put `δ = log r`. The centered two-point law of `X` on
`{-kδ,mδ}` has masses

\[
\frac{m}{k+m},\qquad \frac{k}{k+m}.
\]

Its likelihood ratios are `B/r^k` and `B r^m`, its mean log likelihood is
`log B`, and its exponential moment is the rational number

\[
M_m=\frac{m r^k+k/r^m}{k+m}.
\]

Assume the explicit bracketing inequalities `M_m ≤ B ≤ M_(m+1)` and
`M_m < M_(m+1)`. With

\[
\theta=\frac{M_{m+1}-B}{M_{m+1}-M_m},
\]

mix the two adjacent laws using weights `θ` and `1−θ`. Every mass and ratio
is rational. The implementation uses four atom indices to retain both
copies of the shared lower node, so there are at most three distinct
likelihood-ratio values. The `m = 0` case is included without an exceptional
division by zero because `k > 0`.

The two original constructor statements are:

| Declaration | Exact compiled conclusion |
|---|---|
| `Extensions.PositiveFloorRealization.grid_law` | Construct a finite rational likelihood law with mean `log B`, reciprocal moment exactly one, lower centered-log bound `−k log r`, and variance between `km(log r)²` and `k(m+1)(log r)²`. |
| `Extensions.PositiveFloorRealization.grid_channel` | Carry this law to an actual strictly positive finite rational channel at capacity `log B`, with an actual capacity-achieving prior, actual output equal to the rational uniform law, actual information variance between the same bounds, and the same likelihood-loss bound on every active input row. |

The exposed `realize_full_law` interface carries any finite rational
likelihood law with reciprocal moment exactly one to such a channel and
preserves the law against every real test function. It is the already-checked
transfer used by `grid_channel`, now available for the separate attainment
construction.

The source proves the base two-point normalization and log moments, exact
rational interpolation, and the variance bounds. The channel transfer uses
the previously proved `Law.realization`, `Law.mixture` and
`Prescribe.full_row`. A separate finite support argument transfers the
law's endpoint bound to actual channel ratios using equality against the
indicator of the forbidden region. This avoids inferring support from only
the first two moments.

Both statements have compiled with warnings treated as errors. The audit
checked every private and public declaration in the new module. The only
axioms are `Classical.choice`, `Quot.sound` and `propext`. This follow-on
package still requires its own combined fresh replay and integration.

## Compiled epsilon approximation and the infimum

`Extensions.PositiveFloorRealization.sharp_rational_approximation` states:
for rational `B > 1`, `L > log B`, a positive root `F_L(v) = B`, and every
`ε > 0`, construct an actual strictly positive finite rational channel
whose capacity is `log B`, an actual capacity-achieving prior, and rational
uniform optimal output, such that its actual information variance obeys

\[
Lv\le V<Lv+\varepsilon.
\]

Every active channel cell satisfies the original cutoff
`log B − log(W(x,y)/(pW)(y)) ≤ L`. No rationality of `exp L`, `exp v` or
`v/L` is assumed for approximation.

The positive-root hypothesis is discharged by the checked
`PositiveFloor.root_exists_unique` API. Indeed `B > 1` implies
`0 < log B < L`, and `log B < L` implies `B < exp L`. Those are precisely
the API's three hypotheses, so a unique `v > 0` with `F_L(v)=B` exists.
Applying the epsilon theorem to that root gives witnesses for every
positive tolerance. The analytic `channel_floor` supplies the universal
lower bound for every admissible actual channel. Together, these checked
interfaces identify `Lv` as the rational-channel variance infimum under
the specified cutoff. This is a composition of the exported theorems,
not a separately exported infimum declaration or an attainment assertion.

The compiled proof chooses `η = ε/(4L)`. Strict monotonicity gives
`B < F_L(v+η)`. Continuity in the endpoint gives `κ > 0` such that
`L−κ < u < L` preserves `B < F_u(v+η)` and `u > log B`. Choose `k` large
enough that `L/k < η`, and choose rational `r` strictly between
`exp((L−κ)/k)` and `exp(L/k)`. Then `δ = log r` is positive and small,
`u = kδ` has the required bounds, and root existence plus monotonicity
gives `0 < v_u < v+η`. The identity `exp(n log r) = r^n` connects the
rational `gridMoment` with `F_u`. Taking `m = floor(v_u/δ)` then supplies
the exact rational bracketing hypotheses of the checked constructor,
including `m = 0`.

For its actual variance, the needed upper estimate is

\[
V\le u(m+1)\delta\le u(v_u+\delta)
 <u(v+\eta+\delta)\le L(v+\eta+\delta)<Lv+\varepsilon.
\]

The middle grid comparison is non-strict: an exact grid root is allowed.
The proof applies the analytic channel theorem under the original cutoff
`L`, identifies its root with `v` by strict monotonicity, and converts its
centered joint second moment into `Prescribe.joint`. This supplies the
matching lower bound for the constructed channel. No continuity of an
implicitly defined root or asymptotic sequence is assumed.

## Remaining arithmetic attainment obligation

The exact arithmetic attainment criterion remains a separate obligation.
Necessity must cover real optimal priors, using support-preserving
rationalization and the complete channel certificate or the full rational
likelihood-law converse. Sufficiency requires a rational two-node law and
the same actual positive-channel transfer. No field-prescription theorem
or asymptotic coding statement is implied by these constructions.

A direct necessity route avoids asserting that the chosen rational
generators are vertices. Apply `Endpoints.rational_input` to the given
real optimal prior and its explicitly rational output. The general channel
certificate preserves optimality; exact support preservation keeps the
same two equality nodes. Under this rational prior the mass `α` at the
upper negative-information node `L` is rational. Centering fixes
`α = v/(L+v)`, hence `v/L = α/(1−α)` is rational. Both nodes have positive
mass because `L,v > 0`. Their actual channel ratios are rational and equal
to `B/exp L` and `B exp v`, forcing rationality of both exponentials.

For sufficiency, write the three supplied rational numbers as
`a = exp L`, `b = exp v`, and `t = v/L`. The two rational likelihood ratios
are `B/a` and `Bb`, with masses `t/(1+t)` and `1/(1+t)`. Their mean is
`log B`, and the root equation gives reciprocal moment exactly one.
Their centered variance is `Lv` and their lower centered-log bound is
`−L`. The checked actual-channel transfer can then provide strict
positivity, actual capacity and rational uniform output. These are proof
plans; neither direction of arithmetic attainment is a compiled declaration
in this continuation. The dedicated
`formalize/2026-12-14-positive-floor-attainment` workstream now owns that
next step. A shorter necessity route uses an active row's exact KL equality:
the row itself has centered mean zero, so its rational mass at the upper
node already fixes `v/L`, without assuming the optimizing prior is rational.

## Evidence and credit

The analytic checkpoint `7a1d5c7` is preserved, while the separate API
continuation is tied to its own source hashes. No new Lean process was started while the
supervisor, Ports and physical workers held the serialized compiler slot.
The constructor stage was compiled and audited only after root released
that slot. Its source SHA256 is
`9e15357c8bd4f49f46108eba40b20ad1e7ba8378b4203e3114001235fc1b1756`.
That hash identifies the two-constructor checkpoint before exposing the
already-checked full-law helper as public. The approximation source hash is
`fefa803f67f2e1e0c62603a5e6c104b4fea7eac1ed53127441970434fc367766`.
Its strict emitted-object compile and nine-export audit each exited zero;
the only axioms were `Classical.choice`, `Quot.sound` and `propext`.
The local compiler slot was then handed to the waiting Ports worker.

Mathematical and technical work: ChatGPT. Research direction and
orchestration: Willy Nilsson. Another ChatGPT agent has now reviewed this
exact construction: the endpoint moments, rational interpolation, variance
formula including `m = 0` and zero mixture weights, positive-channel
realization, and indicator-test support transfer. It found no conceptual
defect in that explicit scope. The supervisor also reviewed the exact
epsilon grid selection, root bracket and channel support/variance transfer
and found no conceptual gap. These AI source reviews are separate from the
successful compilation and axiom audits. No independent human expert review
is recorded here. A combined fresh replay and separate integration PR are
still required before this continuation is promoted into the shared release.
