# Semantic review of the Bell strong converse

Date: 2026-12-14. Reviewer: the `bell_tensor` AI specialist, coordinated by the root research agent. This reviewer authored `BellMeanRegularity`; the five other new proof modules received a separate source and theorem-type review here. This is AI cross-review, not independent human expert review.

## Conclusion and scope

No unresolved semantic defect was found in the frozen strong-converse packet. Its exported result is an exponential strong converse below the **actual CP/TP/PPT formation cost**, for the independently defined tensor states and arbitrary admissible output channels. Both global trace distance and squared fidelity are connected to the quantum objects in the theorem types. The proof does not assume that the attempted channels approximate the target, that their outputs are Bell diagonal, that the measured law has full mass, or that a potential-theoretic formula evaluates the cost.

The compiled parameter interval is `1/2 ≤ p ≤ 1`, where `p` is the plus-Bell probability. This is exactly the manuscript interval `0 ≤ c ≤ 1` under `p = (1+c)/2`. No formal extension by sign-flip symmetry to `p < 1/2` is claimed in this packet. The squared-fidelity convention is the supremum of squared overlaps of all finite common-ancilla purifications. A separate equivalence with the square-root trace-norm formula is not exported here and is not required for the stated purification-fidelity theorem.

The potential-theoretic evaluation of the threshold, the strict comparisons with other asymptotic rates, and the sharper quantitative filtering schedules are outside this review. A passing review of these modules does not establish those separate manuscript claims or scientific novelty.

## Exact reviewed inputs and verification

The reviewed base is `5e3d3870e17c5ede1f4ab29a64a677d5d8cf2d0f`, with public task reservation `00d46c528ad2d6e9f7ef441a19d1f791540be220`. The [freeze manifest](proof-freeze.json) gives all 98 public theorem names. The source hashes below were independently checked against that manifest immediately before the compiled audit.

| Module | Public theorems | SHA-256 |
| --- | ---: | --- |
| [BellMeanRegularity](../../Extensions/BellMeanRegularity.lean) | 19 | `89dc1252ca4b78a9129168ede01f96a0668c04246a34a7ce3182b90d886656df` |
| [BellExponentialTilt](../../Extensions/BellExponentialTilt.lean) | 20 | `f0a06d835028b8e96ee107d91177278a25d96ff69a662eb4056400c93d62079c` |
| [BellBinomialTail](../../Extensions/BellBinomialTail.lean) | 7 | `5e3fddd4d86896a235490dc88ba817d8a9166dcd4d2ec7739c8d9a5b8c22e7cc` |
| [BellConverseEndpoints](../../Extensions/BellConverseEndpoints.lean) | 19 | `f4212d2ccdb9294393e0c255a7ba4c5dd8baea32010bc11942584f5b00ab5dd8` |
| [BellFidelity](../../Extensions/BellFidelity.lean) | 13 | `71e69b904a33bf0135c7f87095e510264e20e179f2400a35a9dc801323a0e868` |
| [BellStrongConverse](../../Extensions/BellStrongConverse.lean) | 20 | `35ac1c92f8103db821b0019534e26e0ef94a9ee440a98e88b5436df952b458d7` |

The pinned environment is Lean `v4.33.1` with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The root agent reported strict source compilation and supplied the built modules. This reviewer then ran a read-only `lake env lean --stdin -DwarningAsError=true` audit importing `Extensions.BellStrongConverse`, with `#check @name` and `#print axioms name` for every theorem in the freeze manifest. It exited with code zero, produced all 98 type checks and all 98 axiom reports, and found no transitive axiom outside `{propext, Classical.choice, Quot.sound}`. The final operational statements printed by Lean matched the source statements reviewed below.

The audit input was generated in manifest order, beginning with `import Extensions.BellStrongConverse` and `set_option pp.universes false`, followed for each name by a `TYPE` marker, `#check @name`, and `#print axioms name`. The input SHA-256 was `6cbdf142f1c99c77fcb67930f5240e223dfb454d854bc00eefa3ddd14c2fcec1`; complete stdout SHA-256 was `7886c3bfb0b1cb11c4bf380943a4c7eb911fa33bf7ad1ea5d206b9a0d5f385a9`. This review records that observed run; it does not represent it as a clean rebuild. The separate [fidelity audit log](bell-fidelity-audit.txt) records its author's focused checks. The root agent owns the combined clean replay and its durable receipt; that gate was pending when this review was written.

## What the final theorem actually says

Let `k = n+1`, let `rho_k = groupedTensor p k`, and let `sigma_k = F n bell`, where `M n ≥ 1` is an integer resource rank and each `F n` satisfies `IsPPTMap`. The latter definition requires complete positivity, trace preservation on all matrices, and complete positivity after conjugation by the input and output partial transposes. The resource `bell` is the normalized maximally entangled rank-`M n` projector. The output system has the full Alice/Bob word matrix space.

`Extensions.BellStrongConverse.operational_strong_converse` assumes only these channel/rank conditions, `1/2 ≤ p ≤ 1`, and

\[
\limsup_{n\to\infty}\frac{\log M_n}{n+1}
  < C_{\mathrm{PPT}}(p).
\]

The limsup is the literal extended-real `BellAsymptotic.upperRate`. The right side is `BellAsymptotic.quantumCost` of the actual tensor target sequence, defined as the infimum of rates of actual vanishing-error CP/TP/PPT preparations. The conclusion supplies a real constant `gamma > 0` such that, eventually at every integer length,

\[
T(\rho_{n+1},\sigma_{n+1})
  \ge 1-2e^{-\gamma(n+1)},
\qquad
F_{\rm sq}(\rho_{n+1},\sigma_{n+1})
  \le 4e^{-\gamma(n+1)}.
\]

The separate exported limit theorems prove `T → 1` and `F_sq → 0`. The rate-cap versions quantify one `gamma` before every length, rank, and admissible map: for fixed `R < C_PPT(p)`, their estimates hold at **all positive copy lengths** whenever `log M/(n+1) ≤ R`. Thus the limsup theorem is not a subsequence statement and does not hide a protocol-dependent choice of exponent at each length.

The target is not defined as the desired Fourier mixture. [BellTensorPower](../../Extensions/BellTensorPower.lean) defines the one-copy Bell mixture, forms products of its matrix entries, and reindexes those entries by the explicit Alice/Bob coordinate equivalence. `groupedTensor_eq_mixture` is a proved identity used by the converse. The earlier [mean-cost endpoint theorem](../../Extensions/BellMeanEndpoints.lean) identifies this operational cost with the exact-mean block infimum. The [finite-attainment module](../../Extensions/BellMeanAttainment.lean) identifies that infimum with the infimum of logarithms of actual attained finite budget minima. Consequently the converse threshold is tied to both the physical cost and the literal finite optimization, without assuming the proposed analytic evaluation of either.

## Normalization and the finite tilted bound

The measured law `q(s) = born sigma s` of an arbitrary allowed output is a **subprobability**. The previously proved `BellAsymptotic.operational_born_feasible` supplies exactly `q ≥ 0`, `sum q ≤ 1`, and `fourierBudget q ≤ M`. The new argument preserves this distinction throughout.

For fixed `x > 0`, `BellExponentialTilt` defines the actual functions

\[
Q=\sum_s q(s)e^{xJ(s)},\qquad
\mu(s)=\frac{q(s)e^{xJ(s)}}{Q}.
\]

When `Q = 0`, positivity of the exponential and nonnegativity of `q` imply `q = 0`; this case is handled before normalized-law arguments. When `Q > 0`, the proof establishes that `mu` is a probability law. Its Fourier budget obeys

\[
B(\mu)\le e^{nx}B(q)/Q.
\]

This estimate comes from the actual per-bit affine Walsh expansion, whose two coefficients are `(exp x + 1)/2` and `(exp x - 1)/2`. They are nonnegative for `x ≥ 0`, and their sum is `exp x`. No assumed Fourier estimate is inserted in the theorem statement.

The proof then divides according to the actual tilted mean. If `E_mu J ≥ n u`, with `u ≥ 1/2`, an explicit mixture with the uniform sign law lowers the mean exactly to `n u` without increasing Fourier budget. Hence `(c : EReal) ≤ meanCost u` implies `exp(n c) ≤ B(mu)`. In the opposite case, a finite Jensen inequality applied under `mu`, together with the original hypothesis `sum q ≤ 1`, gives `Q ≤ exp(n x u)`. In particular, the low-mean branch does not silently replace `sum q` by one.

The compiled `upperTail_le_max_of_budget` is the resulting finite inequality

\[
q\{J\ge nt\}\le
\max\!\left\{e^{-nx(t-u)},
e^{-n(c-R-x(1-t))}\right\}
\]

under `B(q) ≤ exp(n R)`. Its assumptions expose every needed condition: `n > 0`, `q ≥ 0`, `sum q ≤ 1`, `x > 0`, `u ≥ 1/2`, and `(c : EReal) ≤ meanCost u`. Positivity of the two decay exponents is established separately in the final composition, rather than asserted for arbitrary thresholds.

## Choosing a fixed test and checking the target tail

The needed interior regularity is proved from actual finite laws. `BellMeanRegularity.meanCost_le_block_with_mean` repeats a finite block, applies the proved mean correction, and removes the integer rounding overhead in the limit. It yields the quantitative interior bound

\[
L(p)\le L(u)+
\frac{|p-u|\log 2}{\min(p,1-p)}
\quad(0<p<1, 0\le u\le1).
\]

This supplies `exists_lower_mean_threshold`: if `1/2 < p < 1` and `R < L(p)`, there is `1/2 < u < p` with `R < L(u)`. The real representative `meanCostReal` is justified by finite upper and lower bounds on the extended-real cost.

The root composition takes `c = L(u)`, `t = (u+p)/2`, and `x = (c-R)/2`. Thus `u < t < p`, `x > 0`, and

\[
c-R-x(1-t)=x(1+t)\ge x>0.
\]

The output exponent can therefore be chosen below both `x(t-u)` and `x`, uniformly over all output laws.

On the target, `BellBinomialTail` proves the literal product-law exponential moment and the finite Chernoff estimate

\[
P_{p,n}\{J<nt\}
\le \bigl[(1-p+p e^{-x})e^{xt}\bigr]^n.
\]

The base equals one at zero and has derivative `t-p < 0`, so one fixed positive `x` makes it strictly below one. Positivity of the base is proved for `0 ≤ p ≤ 1`. Taking its negative logarithm gives a positive exponent valid for every natural `n`, including the empty scalar law. The tail uses a strict `<`; the output event uses `≥`. They are exact complements even when `nt` is an integer, so there is no rounding or boundary atom omitted from the argument. The final `gamma` is the minimum of the fixed positive input and output exponents.

## Global output support and the quantum test

`BellConverseEndpoints.countTest n t` is the actual sum of the Bell-sign projectors satisfying `J ≥ nt`. Its positivity, Hermitian property, idempotence, and upper bound by the identity are proved. The Bell-sign support is a proper subspace of the full bipartite output space; the proof uses its support projection only to show `countTest ≤ support ≤ 1`. It never identifies that support projection with the full identity.

The test identities are literal trace identities on arbitrary output matrices:

\[
\operatorname{Tr}(E\sigma)=q\{J\ge nt\},\qquad
\operatorname{Tr}((I-E)\rho_{p,n})=P_{p,n}\{J<nt\}.
\]

The rejection outcome is `I-E`, so all output outside the Bell-sign subspace remains part of the full binary measurement. There is no assumption that the channel's output is supported on that subspace or diagonal in its Bell basis.

For trace distance, `event_difference_le_error` feeds the count probability difference into the existing exact error expression

\[
\frac12\left(\sum_s|P(s)-q(s)|+1-\sum_s q(s)\right).
\]

The final mass-defect term is retained. The existing operational bridge bounds this expression by the literal global matrix trace distance. This establishes that missing measured mass is charged to failure and that the conclusion concerns the entire output block.

## Fidelity semantics

`BellFidelity.purificationValues rho sigma` consists of all squared overlaps of amplitude matrices `A,B : Matrix I (Fin k) complex`, over **every** `k`, satisfying `A A* = rho` and `B B* = sigma`. These equations are the reduced-state conditions. For trace-one states they also enforce that the encoded vectors have unit norm. The trace of `A B*` is the overlap up to conjugation convention, which has no effect after taking its squared norm.

Three proved facts rule out a restricted or vacuous fidelity surrogate:

1. `purificationOverlap_mem` reindexes any finite ancillary type to `Fin(card K)` while preserving both reduced states and the overlap.
2. `purificationValues_nonempty` supplies common ancillary purifications using the positive square roots of the two states, including singular states.
3. `purificationValues_bddAbove` bounds all these overlaps, uniformly in ancillary dimension, by `Tr(rho) Tr(sigma)`.

The supremum defining `squaredFidelity` is therefore nonempty and bounded on the physical states used in the theorem. Its nonnegativity and upper bound by one are proved. There is no fixed ancillary-dimension restriction or additional unproved fidelity monotonicity premise.

The binary-test inequality is proved directly for every permitted purification by splitting the amplitudes using `sqrt(E)` and `sqrt(I-E)` and applying the matrix Cauchy-Schwarz theorem. Taking the supremum and using trace-one normalization gives

\[
F_{\rm sq}(\rho,\sigma)
\le 2\bigl(\operatorname{Tr}(E\sigma)
             +\operatorname{Tr}((I-E)\rho)\bigr).
\]

The root theorem instantiates this inequality with the actual tensor state, actual channel output, and actual count effect. Each of the two test errors is at most `exp(-gamma n)`, yielding the stated factor four. Equality of this purification definition with a separately defined trace-norm fidelity formula is a possible additional API theorem, not a missing premise of this result.

## Endpoints, integer lengths, and asymptotic quantifiers

At `p = 1`, the target is the all-plus Bell word. Fourier inversion gives `q(s) ≤ B(q)/2^n`, and the channel budget gives `q(s) ≤ M/2^n`. The exported endpoint estimate yields `T ≥ 1-M/2^n`; its fidelity estimate is at most `2M/2^n`. With `R < log 2`, both give exponential decay with exponent `log 2-R`. This avoids requiring continuity of the interior threshold at the pure endpoint.

At `p = 1/2`, `meanCost_half` and the operational identity give cost zero. Since integer resource ranks satisfy `M ≥ 1`, their finite natural-log rates are nonnegative. The finite theorem's premise of a rate below zero is therefore impossible, as expected. The theorem does not claim failure of a zero-rate preparation of the separable state.

The operational indexing `n+1` covers every positive copy length; it is not a restriction to a selected subsequence. Resource rank one is included by the actual channel and normalized-input APIs. No resource of rank zero is admitted. The scalar count test also has the correct empty-length behavior, although no zero-copy rate division is used operationally.

For a sequence of attempted channels, the strict extended-real limsup gap supplies an intermediate finite real `R`; the finite rates are eventually below `R`. Applying the uniform rate-cap theorem then proves the exponential bounds at every sufficiently large integer length. The attempted channel sequence has no vanishing-error or convergence hypothesis. The final combined theorem takes the minimum of the two positive exponents, which weakens both inequalities in the correct direction.

Finally, actual output positivity and trace-one normalization are derived from complete positivity and trace preservation. The global trace distance is bounded above by one using its PSD-decomposition theorem, and squared fidelity is nonnegative by the purification results. The exported convergence statements follow by squeezing against the explicit decaying exponentials. No abstract vanishing-error schedule or unproved asymptotic tail hypothesis is assumed.

## Handoff

The source and compiled-type audit is complete at the hashes above. No Lean source was changed during this cross-review, and the reviewer has stopped all Lean/Lake commands so the root agent can perform the combined clean replay. Manuscript coverage statements should now distinguish the formally proved strong converse relative to the actual operational/finite-mean cost from the still separate potential-theoretic evaluation of that cost. Literature comparison, final registry integration, clean replay evidence, and publication decisions remain with their designated owners.

## Manuscript correspondence check

The revised [manuscript](../../notes/bell-formation.tex) was checked at final SHA-256 `86e67a664d577da22824c31e972fbfa38759945b0d8d9d75375c81d04e29134f`: the mathematical draft was first read at `74bd87971523f407ab8c6b85732472ff5a239b364fff5b6d9829b99057d928f8`, followed by inspection of the sole intervening addition, the Fang26 LOCC prior-work sentence and bibliography entry. This follow-up was read-only for the manuscript and proof sources; no Lean/Lake command was run during the root agent's clean gate. **No missing hypothesis, incorrect constant, or substantive correspondence defect was found in the revised strong-converse statements and proof.**

The abstract and proof-scope section now correctly identify the formal result as a converse at the actual operational cost, independent of the potential-theoretic formula. The theorem's `0 ≤ c ≤ 1` is exactly Lean's `1/2 ≤ p ≤ 1` under `p=(1+c)/2`. Its arbitrary positive integer length is the same domain as Lean's `n+1` indexing. The uniform finite rate-cap assertion and the eventual assertion for a strict limsup gap match the frozen theorem quantifiers; neither assumes output convergence.

The regularity estimate has the correct interior target restriction `0<p<1`, source range `0≤u≤1`, and denominator `min(p,1-p)`. Repetition removes the reserve rounding overhead, including Lean's extra reserve sign. The one-sided mean constraint is discharged by the actual uniform mixture. The tilted-law lemma keeps `q≥0`, `sum q≤1`, `n≥1`, `x>0`, and the lower threshold `ell≤L(u)` explicit. Its zero-normalizer case, low-mean Jensen calculation, and high-mean budget calculation agree with the source. The chosen `t=(u+p)/2` and `x=(ell-R)/2` give the displayed positive exponents exactly.

The target event `J<nt` strictly complements the output event `J≥nt`; the Chernoff argument therefore loses no boundary atom. The quantum effect is the full-space projection onto the selected Bell words, with rejection `I-E`. Consequently the manuscript correctly retains output outside the Bell-sign subspace. The fidelity setup uses all finite common ancillas and normalized purifications. Its `k≥1` convention agrees on density matrices with Lean's natural-number ancillary parameter: dimension zero cannot witness a trace-one reduced state. The direct binary-effect proof gives the stated factors two and four. The pure endpoint bounds `T≥1-M/2^n` and `F_sq≤2M/2^n`, and the vacuous below-zero rate premise at the separable endpoint, match Lean.

The sharpened analytic tilt estimate is also algebraically consistent with its stated weighted-bound premises: imaginary-axis dilation contributes at most `x`, while normalization subtracts `x/2+h_b(x)`. Including the vanishing coefficient-extraction overhead gives `e_b+x/2-h_b(x)+o_m(1)`. The fixed-`x`, then large-`m`, then small-`x` order is explicit. This check does not formalize or independently validate the preceding potential-theoretic premises; the manuscript correctly keeps that evaluation outside Lean coverage.

The new prior-work paragraph distinguishes established exponential formation converses from the present family-specific full-cost threshold, consistently with the formal theorem's scope. Its bibliographic accuracy and priority assessment remain the separate literature review's responsibility. Correspondence is accepted for the exact manuscript hash above, with these evidence boundaries retained.
