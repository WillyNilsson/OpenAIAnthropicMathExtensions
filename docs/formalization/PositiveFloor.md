# Sharp positive-floor formalization

## Status and source boundary

The analytic floor, root-existence interfaces, rational epsilon construction
and exact arithmetic attainment criterion are now included in the successful
combined strict compilation, recursive axiom/type audit and fresh Lean replay
of **666 declarations in 81 root modules**. The checked local proof-source
checkpoint is `5370849b2e20f1df5c3e2800f7ec1ef370223f1b`; the continuation
receipt records exact source hashes and the public source mapping. Hosted
clean-checkout release verification is a separate gate.

The earlier three-theorem analytic checkpoint remains preserved in the
650-declaration release. The isolated historical evidence is retained in
[PositiveFloorEvidence.json](PositiveFloorEvidence.json),
[PositiveFloorApiEvidence.json](PositiveFloorApiEvidence.json),
[PositiveFloorApproximationEvidence.json](PositiveFloorApproximationEvidence.json)
and [PositiveFloorAttainmentEvidence.json](PositiveFloorAttainmentEvidence.json).
Those receipts describe their own exact source checkpoints. The combined
result is recorded in
[FORMALIZATION_EVIDENCE.json](../../supervision/2026-12-14/formalization-continuation/FORMALIZATION_EVIDENCE.json).

No new paper is proposed. This completes the specified rational realization
queue target, with the actual output rationality, active-row cutoff and
variable finite alphabet size retained in the theorem statements.

## Literature boundary

The scalar envelope and its equality case are classical: see Seneta and
Weber, *Attainable bounds for expectations* (1982), Corollary 1(ii), equation
(6), p. 415, [DOI 10.1017/S144678870001884X](https://doi.org/10.1017/S144678870001884X).
The scalar result is Bennett's classical moment bound; Seneta and Weber give exactly `(V exp(L) + L² exp(-V/L))/(V + L²) = F_L(V/L)` and its equality law. Rational-channel realization and arithmetic attainment are separate statements, and their originality requires a separate literature assessment.

## Exact compiled statements

For a finite real probability law with weights `w`, let `Y` have mean zero,
second moment `V`, and upper bound `L` on every positive-weight atom. Define

\[
F_L(t)=\frac{t e^L+L e^{-t}}{L+t}.
\]

The original analytic package has three main public theorems:

| Declaration | Exact scope |
|---|---|
| `Extensions.PositiveFloor.moment_envelope` | For `L > 0`, `t ≥ 0`, and `V = Lt`, prove `E exp(Y) ≤ F_L(t)`, with equality exactly when every positive-weight atom lies in `{-t,L}`. Zero-weight atoms have no endpoint requirement. |
| `Extensions.PositiveFloor.sharp_floor` | For `B = E exp(Y) > 1`, derive `log B < L`, the unique positive root `F_L(v)=B`, `V ≥ Lv`, and `Lv > (B−1)L²/(exp L−1−L)`. Equality is stated both by its support and by equality with the centered two-point distribution against every real test function. |
| `Extensions.PositiveFloor.channel_floor` | Derive the preceding hypotheses for the actual joint mass `p(x)W(x,y)` and negative centered information density `C − log(W(x,y)/(pW)(y))` at a capacity-achieving prior. Require positivity only for active rows and `C > 0`; conclude the same sharp floor and full equality law. |

The follow-on exports `envelope_strictMono` and `root_exists_unique` for
the rational-grid selection proof. These expose existing checked helpers;
they do not independently establish a new sharpness or attainment result.

These are real finite-channel statements. They do not assume rationality of
the input prior or of the optimal output. The actual channel bridge proves
the output positivity and both moment identities rather than accepting
those identities as separate hypotheses.

## Proof and exact reuse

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

## Rational sharpness and the remaining attainment obligation

The manuscript also asserts a rational-channel infimum and an exact
arithmetic attainment criterion. These require separate constructions
beyond the three analytic theorem targets above.

### Compiled rational-grid approximation

The exact construction and its epsilon selection now strictly compile in
`Extensions.PositiveFloorRealization`. For integer `k > 0` and rational
`r > 1`, put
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

The checked one-shot epsilon proof chooses `η = ε/(4L)`, preserves the
upper bracket `B < F_u(v+η)` for `u < L` near `L`, then uses a large `k`
and rational density between `exp((L−κ)/k)` and `exp(L/k)`. The natural
floor selects the adjacent grid index, including its zero case. Exact
rational interpolation and full likelihood-law realization give an actual
strictly positive finite rational channel at capacity `log B`, with actual
optimizing prior, rational uniform optimal output, cutoff `L`, and actual
variance in `[Lv,Lv+ε)`.

For every rational `B > 1` and `L > log B`, the separately checked
`root_exists_unique` theorem supplies the unique positive root used in the
epsilon theorem: `L > 0` and `B < exp L` follow from these hypotheses.
Composing the two checked interfaces gives witnesses for every tolerance;
the analytic channel theorem supplies the universal lower bound. Thus the
rational-channel infimum is `Lv`, while exact attainment is still separate.
See [PositiveFloorRealization.md](PositiveFloorRealization.md) for the full
theorem correspondence and retained evidence snapshots.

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

The preceding hash identifies the original three-theorem checkpoint.
The follow-on API source hash and its audit are recorded separately.
The full `positive-floor` claim remains open until the arithmetic attainment
obligation is discharged or the registry explicitly separates its status.
The rational sharpness continuation has local strict/audit evidence and
still requires its own combined replay and public integration. The original
analytic evidence is preserved unchanged.

Another ChatGPT agent has reviewed the exact cross-multiplied monotonicity
identity, the explicit IVT bracket, the actual-channel moment transfer and
the written rational-grid plan. It found no conceptual defect in those
arguments. This is AI source review; it is separate from the compilation and
axiom audit and is not independent human expert review.

Mathematical and technical work: ChatGPT. Research direction and
orchestration: Willy Nilsson.

## Potential matrix-spectral transfer

This is a written composition inference, not a compiled cross-project
theorem or a novelty claim. The actual
[`MatrixSpectrum.lean` source at `ab3509bccf6494ba9f5da2e7687f85bdf7db9542`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ab3509bccf6494ba9f5da2e7687f85bdf7db9542/research/entropy-fluctuation-rigidity/formal/EntropyFluctuation/MatrixSpectrum.lean)
already provides the needed Nussbaum–Szkoła reduction for Hermitian
logarithms `H,K`.

With `trace(exp H) = trace(exp K) = 1`, let `D = Quantum.mean H K`,
`w = spectralWeight` and `Y = D − spectralValue`. Its exact declarations
provide the following interfaces:

| Scalar hypothesis | Existing matrix interface |
|---|---|
| Nonnegative unit mass | `spectralWeight_nonneg`, `spectralWeight_sum` and the trace of `exp H` |
| Centered mean zero | `spectral_first_moment` |
| `E exp Y = exp D` | `spectral_likelihood_normalization` and the trace of `exp K` |
| Centered second moment is ordinary quantum information variance | `spectral_second_moment`, `spectral_first_moment` and the finite centering identity |

Consequently, `D > 0` and a bound `Y ≤ L` on positive spectral weights
should allow the checked finite-law floor to transfer directly. The cutoff
is on differences of eigenvalues in the two spectral bases, with the
overlap weights. It is not a cutoff on the eigenvalues or norm of `H−K`.
Independent Loewner bounds on `H` from below and on `K` from above suffice
for the required spectral cutoff even without commutation. The reference
trace must equal one for this version; replacing it by a subnormalization
inequality changes the exponential moment and must be treated separately.

Any implementation belongs with the active conditional-information owner
and must preserve that project's independent pinned build and audit scope.
It does not establish a quantum protocol, coding limit or transfer between
ordinary and canonical variance.
