# Sharp positive-floor formalization

## Status and source boundary

This is the active continuation of the `positive-floor` obligation in
`notes/laws.tex`. The three analytic declarations on
`formalize/2026-12-14-positive-floor` have **passed strict compilation and a
compiled axiom/type audit**. Their exact types, source hash and audit results
are recorded in [PositiveFloorEvidence.json](PositiveFloorEvidence.json).
The module is now included in the public combined source checkpoint
[`32e93bcae72fdab084ef06f350fa7a2df32af3c2`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/32e93bcae72fdab084ef06f350fa7a2df32af3c2).
That root project passed strict compilation, the compiled type/axiom audit
covering 650 registered public theorem statements, and the fresh combined
replay; all three exited 0. The full rational-channel sharpness claim remains
open. The actual local base is `cec1c046dedc46282c6683ab47b5e2929bfcbe64`; the six completed
channel results are also preserved in the public supervisor foundation
[`f3f8cf89ef31518e7fd1097fd69a02aa77ffb97a`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/f3f8cf89ef31518e7fd1097fd69a02aa77ffb97a).

The source is `Extensions/PositiveFloor.lean`. Shared registry, manuscript,
umbrella and generated evidence changes remain with the supervisor. No new
paper is proposed.

## Exact compiled statements

For a finite real probability law with weights `w`, let `Y` have mean zero,
second moment `V`, and upper bound `L` on every positive-weight atom. Define

\[
F_L(t)=\frac{t e^L+L e^{-t}}{L+t}.
\]

The module has three authored public theorems:

| Declaration | Exact scope |
|---|---|
| `Extensions.PositiveFloor.moment_envelope` | For `L > 0`, `t ≥ 0`, and `V = Lt`, prove `E exp(Y) ≤ F_L(t)`, with equality exactly when every positive-weight atom lies in `{-t,L}`. Zero-weight atoms have no endpoint requirement. |
| `Extensions.PositiveFloor.sharp_floor` | For `B = E exp(Y) > 1`, derive `log B < L`, the unique positive root `F_L(v)=B`, `V ≥ Lv`, and `Lv > (B−1)L²/(exp L−1−L)`. Equality is stated both by its support and by equality with the centered two-point distribution against every real test function. |
| `Extensions.PositiveFloor.channel_floor` | Derive the preceding hypotheses for the actual joint mass `p(x)W(x,y)` and negative centered information density `C − log(W(x,y)/(pW)(y))` at a capacity-achieving prior. Require positivity only for active rows and `C > 0`; conclude the same sharp floor and full equality law. |

These are real finite-channel statements. They do not assume rationality of
the input prior or of the optimal output. The actual channel bridge proves
the output positivity and both moment identities rather than accepting
those identities as separate hypotheses.

## Proof and exact reuse

The scalar exponential-moment envelope and its two-point equality law are classical. Seneta and Weber, [Attainable bounds for expectations](https://doi.org/10.1017/S144678870001884X), 1982, Corollary 1(i), equation (5), p. 415, give exactly `(V exp(L) + L² exp(-V/L))/(V + L²) = F_L(V/L)` and attribute the result to Bennett (1962). This package formalizes that bound and its actual-channel transfer; it does not claim a new scalar inequality. The rational-channel sharpness and arithmetic attainment claims require their own proofs and originality assessment.

The scalar integral kernel is reused from
[`SharpScalar.lean` at `ab3509bccf6494ba9f5da2e7687f85bdf7db9542`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ab3509bccf6494ba9f5da2e7687f85bdf7db9542/research/entropy-fluctuation-rigidity/formal/EntropyFluctuation/SharpScalar.lean)
and the first scalar theorem of
[`SharpnessStrictness.lean` at the same commit](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ab3509bccf6494ba9f5da2e7687f85bdf7db9542/research/entropy-fluctuation-rigidity/formal/EntropyFluctuation/SharpnessStrictness.lean).
The former credits the original `InformationUnification/SharpScalar.lean`
at `9c85e817994522f61e912f7466e802c373ce39f5`. The reused facts are the exact
integral remainder and strict monotonicity of its coefficient. This is
cross-project proof reuse, not a claim that the scalar fact is original here.

The needed scalar proofs are adapted as private declarations. The direct
imports are `Extensions.Laws`,
`Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`,
`Mathlib.Analysis.SpecialFunctions.ExpDeriv`, and `Mathlib.Tactic.FunProp`.
The quantum `MatrixSpectrum` dependency of the source strictness file is
not needed for the scalar argument.

Write

\[
g(x)=\int_0^1(1-s)e^{sx}\,ds.
\]

Then `exp(x) = 1 + x + x²g(x)` for every real `x`, including zero, and `g`
is strictly increasing. The two-node quadratic is

\[
Q_{L,t}(y)=e^{-t}\bigl(1+(y+t)+g(L+t)(y+t)^2\bigr).
\]

Its exact gap is

\[
Q_{L,t}(y)-e^y=
e^{-t}\bigl(g(L+t)-g(y+t)\bigr)(y+t)^2.
\]

This proves the majorant and its precise equality set without a separately
assumed Hermite remainder theorem. Centering and the second moment then
give `E Q = F_L(t)` by algebra. Nonnegative weighted gaps give the equality
condition without imposing positivity on zero-weight atoms.

Strict monotonicity of `F_L` on `[0,∞)` follows by cross multiplication and
the strict tangent inequality for the exponential; the proof does not
differentiate a quotient. The root is bracketed explicitly between zero and
`T = (BL+1)/(exp L−B)`, then obtained by the intermediate value theorem.
The strict simpler estimate uses strict kernel comparison at the negative
atom of the two-point equality law.

For the actual channel, positivity of active rows implies positivity of
the actual output. The proof computes the centered mean and the exact
exponential moment under `p(x)W(x,y)`. Inactive rows contribute zero and
may contain zero transitions. The finite-law theorem is applied only after
those properties have been proved.

## Distinct remaining obligations

The manuscript also asserts a rational-channel infimum and an exact
arithmetic attainment criterion. Neither follows merely from the three
analytic theorem targets above.

### Rational-grid approximation

An exact construction, reviewed as a written argument by another ChatGPT
agent, is available. For integer `k > 0` and rational `r > 1`, put
`δ = log r` and `u = kδ ≤ L`. At `w = mδ`, the centered law of `X` on
`{-u,w}` has rational masses `m/(k+m)` and `k/(k+m)`. Its exponential
moment is

\[
F_u(w)=\frac{m r^k+k r^{-m}}{k+m},
\]

which is rational. Let `m` be the integer immediately below the positive
root in units of `δ`. Mixing the two laws at `mδ` and `(m+1)δ` with the
exact rational weight `(high−B)/(high−low)` makes `E exp(−X)=B` exactly.
The three likelihood ratios are `B/r^k`, `B r^m`, and `B r^(m+1)`.
Their masses are rational, their mean log is `log B`, and their reciprocal
moment is one. The variance differs from `u v_u` by at most `uδ`.
The `m=0` case is the zero lower law and must be included explicitly.

A one-shot epsilon proof can avoid introducing an entire sequence: bracket
the nearby root by `v−η` and `v+η`, choose `u` close to `L`, then use a large
`k` and rational density between `exp((L−κ)/k)` and `exp(L/k)`. The remaining
formal obligations are exact grid selection, rational arithmetic, the
moment identities and support bound, and the quantitative approximation.
Only after these are proved can full likelihood-law realization transfer
the construction to positive rational channels.

### Arithmetic attainment

Necessity must handle arbitrary real capacity-achieving priors. One route
uses the support-preserving rational prior from `Endpoints.rational_input`
and the completed general channel certificate: this gives a rational
optimal prior with exactly the same active support and output. At sharp
equality both nodes have positive mass and their centered probabilities
are fixed, giving rational `v/L`. Rational channel ratios and rational `B`
then force `exp L` and `exp v` rational.

For sufficiency, construct the exact two-atom rational likelihood law from
those three arithmetic conditions, verify its reciprocal moment is one,
and invoke the positive realization theorem. This must preserve the exact
capacity, output, lower likelihood bound and equality variance.

## Validation and credit

Strict compilation ran with warnings treated as errors and one Lean thread;
it emitted the actual `Extensions.PositiveFloor` object. The compiled audit
checked every private and public declaration in the new module. It exported
three authored theorem types, each depending only on `Classical.choice`,
`Quot.sound` and `propext`. The source SHA256 is
`6af384cf1856c1d67bb06836eded2fc783597d6d891c4b4529c4b757a7f05fff`.

The subsequent combined strict compilation, 650-statement compiled audit
and fresh replay all passed with exit 0 at the source checkpoint above.
These results cover the registered analytic component. The full
`positive-floor` claim remains open until the rational-grid and arithmetic
obligations are discharged; their status remains separate from the verified
analytic component.

Another ChatGPT agent has reviewed the exact cross-multiplied monotonicity
identity, the explicit IVT bracket, the actual-channel moment transfer and
the written rational-grid plan. It found no conceptual defect in those
arguments. This is AI source review; it is separate from the compilation and
axiom audit and is not independent human expert review.

Mathematical and technical work: ChatGPT. Research direction and
orchestration: Willy Nilsson.
