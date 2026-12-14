# Independent semantic review of the logarithmic-tail module

**Date:** 14 December 2026. **Reviewer:** ChatGPT, in a separate review of the Tail author's work, under Willy Nilsson's direction. The reviewer authored the imported Kernel module; this review evaluates the Tail source and its use of that interface, not the reviewer's own Kernel proofs. This is AI cross-review, not independent human expert review.

**Current exact source:** `Extensions/LogPotentialTail.lean`, namespace `Extensions.LogPotentialTail`, SHA-256 `a6fcdaa35c455b51df397de8b6b77c409d006a7dc48fcfbd7083db7365489f4e`. The initial mathematical review examined SHA-256 `f2ff90fe27f7c0a8f410a278dd64aa49fe47dece181f6bd91fc8e62926eda90c` in the former common namespace. The namespace-only follow-up below authenticates the unchanged mathematics at the current source. No Lean source was edited by this review.

## Verdict

**No substantive mathematical or semantic defect found.** The seven exported theorems use actual metric-ball masses and actual probability integrals. They derive the exact exponential error and establish finite extended-real anchor values before using `toReal`. They do not assume the intended logarithmic convergence conclusion.

The statements are slightly stronger than the original proposed cutoff interface: their real cutoff levels need not be nonnegative, and no diameter-at-most-one assumption is needed for these tail bounds. Both strengthenings are valid. Compactness supplies integrability of each finite continuous kernel; the tail argument concerns their nonnegative difference.

## Checked mathematical steps

### Actual local mass and weak-limit hypotheses

`SmallBall μ a C α r0` means precisely

\[
\mu(B(a,t))\le\operatorname{ofReal}(C t^\alpha)
\quad(0<t<r_0).
\]

The analytic theorems separately require `0 <= C` and `0 < alpha`; they never treat the bare structure as silently including those signs. The finite-anchor theorem also requires `0 < r0`. In the error theorem, `exp(-M) < r0` already supplies that positivity.

`SmallBall.of_tendsto` transfers the same constants under actual weak convergence of probability measures. Its nontrivial-filter premise is explicit. Open-ball Portmanteau gives the correct inequality `mu(ball) <= liminf mu_i(ball)`; the eventual uniform upper bound then bounds this liminf from above. No zero-boundary-mass premise or closed-ball reversal is used. I inspected the pinned Portmanteau declaration as well as its invocation.

### Positive superlevels, including the singular point

For `M <= N` and `t > 0`, a positive superlevel of `k_M-k_N` first forces `dist(a,z) < exp(-M)`: otherwise both cutoffs equal `log(dist(a,z))` and their difference is zero. Hence `k_M=-M` on that superlevel. Strict monotonicity of the logarithm on its strictly positive argument then gives

\[
\{z:t<k_M(a,z)-k_N(a,z)\}
\subset B(a,e^{-(M+t)}).
\]

At `z=a`, both logarithms are applied to positive exponential cutoffs, and their difference is exactly `N-M`. Thus the inclusion covers an atom at the anchor correctly; it never substitutes `Real.log 0 = 0`. If `t >= N-M` the superlevel is empty, although the proof only needs the valid inclusion. The equal-level case `N=M` is also covered.

### Layer cake and the constant

The integrand is the literal nonnegative, integrable difference of two cutoff kernels. The proof correctly invokes the pinned layer-cake identity with strict positive superlevels and integrates in `t` against Lebesgue measure on `(0,infinity)`.

For every positive `t`, `exp(-(M+t)) < exp(-M) < r0`, so the small-ball condition is applicable. The positive-base real-power identity gives the exact integrable majorant

\[
C(e^{-(M+t)})^\alpha
 =C e^{-\alpha M}e^{-\alpha t}.
\]

The actual improper-integral theorem evaluates its integral as

\[
\frac C\alpha e^{-\alpha M}.
\]

Positivity is checked before converting between real and nonnegative extended integrals. There is no missing factor, change of logarithm base, omitted measure normalization, or unsupported exchange of an unbounded integral and limit. `C=0` is permitted and handled consistently; `alpha=0` is excluded as required.

### Extended-real finiteness precedes `toReal`

The potential is the infimum of the actual natural-cutoff integrals. For any admissible real `M`, every natural cutoff `n >= M` has the finite tail lower bound. If `n < M`, antitonicity and nonnegativity of the error bound supply the same lower estimate. Therefore the finite lower bound holds for the whole infimum, not merely a subsequence.

To prove finiteness, the code explicitly chooses `M = -log(r0/2)`, giving cutoff radius `r0/2`. This choice remains valid when `M` is negative. The resulting finite lower bound excludes `bottom`; the potential's upper bound by the finite zeroth integral excludes `top`. Only then is `EReal.coe_toReal` used.

For the final two-sided error, a natural `n > M` gives `potential <= truncated n <= truncated M`; the established lower estimate gives the other side. Thus the theorem proves

\[
0\le A_\mu(M,a)-\operatorname{potential}(\mu,a).\mathrm{toReal}
\le (C/\alpha)e^{-\alpha M}
\]

without hiding an infinite value behind the totalized `toReal`. The existential finite-anchor endpoint is a legitimate packaging of these proved facts.

## Namespace-only follow-up

The integration owner changed the module namespace from `Extensions.LogPotential` to `Extensions.LogPotentialTail` and added `open Extensions.LogPotentialKernel` to follow the repository's module naming convention. I independently checked these changes by reversing only the two namespace delimiters and removing that explicit `open` line in memory. The reconstructed bytes hash exactly to the initial reviewed Tail source `f2ff90fe27f7c0a8f410a278dd64aa49fe47dece181f6bd91fc8e62926eda90c`. Thus every mathematical statement and proof body is byte-identical apart from namespace resolution.

I also authenticated the imported Kernel's corresponding rename: current hash `cd1b0969bb2fa7070265aa9da0bda0e095a4e2d4a3082fc6928650c6dd56d029` reconstructs the earlier `9fb968aa58d4f4c113410d8b88a4eb2d949fe57092330fb50516c10732b2ff98` by reversing its namespace delimiters alone. This is a byte-identity check of the dependency adjustment, not a new semantic review of my own Kernel proofs.

The current Tail declarations therefore have the prefix `Extensions.LogPotentialTail`, including `Extensions.LogPotentialTail.SmallBall.truncated_sub_le` and `Extensions.LogPotentialTail.SmallBall.potential_eq_coe_toReal`; their imported kernel, integral and potential definitions have the prefix `Extensions.LogPotentialKernel`. The integration owner reports both modules strictly recompiled after this change. This follow-up started no Lean process while the combined clean gate was being prepared. The mathematical verdict above applies unchanged to the current source hash.

## Compiled statements and verification boundary

At the initial reviewed source, I independently imported the compiled Tail module and printed all seven theorem types and their recursive axiom dependencies using `LEAN_NUM_THREADS=1 lake env lean --stdin -DwarningAsError=true`. The command exited zero. The actual types match the source and assumptions reviewed above. Only `propext`, `Classical.choice`, and `Quot.sound` appeared. The actual stdout was saved as `/tmp/tail-semantic-audit.txt`, SHA-256 `0b99e50a1db09cd281c9b41ae4820509fd5f9c5ae53ab13fb77dddfe67ec4338`. That historical output uses the former common namespace and is not relabelled as a new compiled audit of the renamed module.

This focused read-only audit is not a new clean source rebuild or a fresh imported-environment kernel replay. The Tail author separately confirmed that the initial reviewed source produced the strictly compiled object used for that audit. Post-rename compilation is reported separately above. The root's combined evidence gate remains the release verification boundary.

The object called `potential` here is the explicit extended-real infimum of cutoff integrals. This module does not claim an additional representation theorem equating it to an untruncated extended-logarithm Lebesgue integral. It also does not construct chordal geometry, actual polynomial zero measures, Obrechkoff's estimate, positive-coefficient approximants, or the Bell obstacle function. Those are separate obligations; none is silently discharged by these quantitative tail results.
