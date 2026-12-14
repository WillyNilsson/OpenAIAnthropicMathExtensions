# Semantic and primary-literature review of the Bell mean bridge

Review date: **14 December 2026**.

## Conclusion and review independence

The inspected development proves the qualitative mean-cost identity for every `0 ≤ p ≤ 1`, including both deterministic endpoints, and connects it to actual completely PPT-preserving preparation channels for independently defined tensor powers of the two-qubit Bell mixture. I found no mathematical mismatch in the forward/reverse inequalities, the count convention, the all-length quantifiers, or the endpoint arguments.

The review found two reporting distinctions that matter. First, the forward Lean proof uses an alternative fixed-accuracy construction followed by an accuracy limit. It does not prove either of the manuscript's two displayed, length-dependent quantitative schedules. Second, the initial Lean definition flattened the infimum over lengths and feasible laws, while the manuscript places a finite minimum inside the logarithm. The new attainment module supplies the literal bridge between those expressions; its inspection is recorded below. Neither distinction affects the qualitative mathematical argument.

This review is not an independent review of all components. I authored `BellAsymptotic.lean` and `BellFilteringProtocol.lean`; my discussion of those files is a self-review of their interfaces and integration. I separately read the source of the other agents' `BellMeanSufficiency.lean`, `BellMeanCorrection.lean`, `BellMeanEndpoints.lean`, `BellMeanConstraint.lean`, the relevant `BellBlockConcentration.lean` and `BellTensorPower.lean` interfaces, and the newly added `BellMeanAttainment.lean`. I also read the manuscript's mean theorem, schedules, operational definition, prior-work discussion, and the surrounding analytic argument. This is an AI semantic review, not independent human specialist review or a novelty certification.

## 1. Exact statement and operational meaning

Write

\[
L(p)=\inf_{m\ge1,\ \mu\text{ a probability law on }\{\pm1\}^m,\ \mathbb E_\mu J=mp}
\frac{\log B(\mu)}m.
\]

`BellMeanCorrection.MeanBlock p` packages an actual positive integer size, a nonnegative normalized word law, and its exact plus-count mean. `MeanBlock.rate` is the natural logarithm of the actual Walsh Fourier one-norm divided by that size. `meanCost` is the extended-real infimum of all such rates. It does not supply a law's Fourier rate or a cost inequality as an assumption.

The principal inspected endpoint-complete theorem is:

```lean
BellMeanEndpoints.iid_quantumCost_eq_meanCost
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
  quantumCost (fun n => BellTensorPower.groupedTensor p (n+1)) = meanCost p
```

Its companion `BellMeanEndpoints.meanCost_eq_fourierCost` identifies `meanCost` with the infimum of actual limsup Fourier rates of normalized laws converging to the product target in full total variation.

The operational left side quantifies over actual complex-linear matrix maps. The fields require complete positivity for every finite ancillary space, trace preservation on every input matrix, and complete positivity of the actual input/output partial-transpose conjugate. `Third.pt` transposes the first tensor factor, agreeing with the manuscript's Alice convention. Partial transpose preserves trace, so the omitted separate trace-preservation field for the conjugated map follows from the actual formula and trace preservation of the original map. The error is `BellTraceNorm.traceDistance`, explicitly half the ordinary trace of the positive square root of the difference's adjoint times itself.

The target is not defined by the desired sign-mixture identity. `BellTensorPower.oneCopy` is the literal mixture of the projectors onto `(00±11)/sqrt 2`; `tensorPower` independently multiplies one-copy matrix entries; `regroup` explicitly changes from per-copy indices to Alice/Bob word indices. `tensorPower_succ` proves the usual Kronecker recursion, and `groupedTensor_eq_mixture` proves the sign-mixture identification used in the operational bridge.

All lengths use `n+1`, which enumerates every positive copy number. This is a harmless reindexing, not a subsequence restriction. Rates use `EReal` limsup, allowing unbounded resource sequences without a conditional real-limsup convention. Fourier approximation rates are nevertheless finite: each normalized law has `1 ≤ B ≤ 2^N`. The operational cost is consequently finite too.

**Quantifier boundary:** the result identifies infima of rates. It does not assert that a single finite block attains the infimum over all block lengths, nor that an optimal asymptotic sequence is selected at the exact infimum. Such attainment is not needed for the equality of costs. The general Fourier/quantum bridge separately proves equality of achievable upper-rate sets, rather than only equality of their infima.

## 2. Forward direction: all lengths and correct order of limits

The independently inspected `BellMeanSufficiency.mean_block_sufficient` has only the required finite premises: a positive block length, an actual probability law, its exact count mean, and `0<p<1`. It does not assume concentration, a vanishing-error sequence, a Fourier-cost limit, or the operational conclusion.

For fixed integer accuracy `a ≥ 2`, fixed block size `m`, and total length `N`, the construction uses

\[
q=\lfloor N/a\rfloor+1,\quad
k=\lfloor(N-q)/m\rfloor,\quad
n=km,\quad l=N-n.
\]

The source proves `n+l=N`, `q≤l`, and `l<q+m` for positive `N,m`. The unused remainder is absorbed into the reserve. Thus there is no restriction to multiples of the block length. Zero initial block counts cause no problem: the independent empty product is a normalized law, and the asymptotic theorem uses an eventual condition with an explicit target-law fallback at earlier lengths.

The actual repeated law has variance at most `k*m²/4`. `centerVariance_eventually` derives the needed concentration inequality from increasing length. `exists_repeatLaw_center_atom` then finds a count center within

\[
\frac{\min(p,1-p)}{4a}N
\]

of the repeated-source mean, with mass at least `1/(2(n+1))`. The actual filter normalizer is at least that mass, hence at least `1/(2(N+1))`. This step is essential: a bound for one individual word would be exponentially weak, whereas the proof correctly uses a count atom.

The finite protocol is instantiated with exponent `2r=8`, window `W=N^(1/4)`, and clipping margin `d=min(p,1-p)N/(2a)`. The three error terms are bounded by `errorEnvelope`. For each fixed `a,p`, this envelope tends to zero: its terms have orders `1/N`, `a^8/N`, and `N^(-1/4)`. Their constants need not be uniform as `p` approaches an endpoint or as `a` increases; no theorem incorrectly claims such uniformity.

The logarithmic rate bound is

\[
\frac{\log B(\nu_N)}N
\le \frac{\log B(\mu)}m
 +\frac{\log2+2\pi}{a}
 +\frac{(m+1)\log2+2\pi+\log(2(N+1))}{N}.
\]

Every factor has a proved source: exact Fourier-budget multiplication on independent blocks, the actual Dirichlet modulation bound, the reserve bound `2^l`, and the polynomial normalizer lower bound. The proof uses `B(μ)≥1` when replacing the number of repeated blocks by the upper bound `N/m`; the sign of the logarithm is therefore handled correctly.

`fourierCost_le_of_eventual_approximation` chooses an actual normalized law at every length and fills any initial exceptions with the normalized target. It proves full total-variation convergence and the limsup rate bound. `fixed_accuracy_cost` first lets `N` tend to infinity at fixed `a,m,p`; `mean_block_sufficient` then lets `a` tend to infinity. This is sufficient to bound the infimum cost by each feasible block rate. There is no illicit exchange of a nonuniform error limit with the accuracy limit.

## 3. Reverse direction: exact correction with vanishing overhead

The independently inspected converse uses the bounded count observable. For any two laws at length `m`, it proves

\[
|\mathbb E_\mu J-\mathbb E_\nu J|\le 2m\,\operatorname{TV}(\mu,\nu).
\]

The factor two is conservative but adequate. No variance or independence assumption is imposed on the approximating source law.

For fixed interior `p`, the actual reserve length is

\[
r=\left\lceil\frac{|mp-\mathbb E_\mu J|}{\min(p,1-p)}\right\rceil+1,
\]

and its independent Bernoulli parameter is `p+(mp−EJ)/r`. The source proves this parameter lies in `[0,1]`, proves the concatenated law is normalized, and proves its mean is exactly `(m+r)p`. The extra `+1` handles zero defect without division by zero. It changes no asymptotic rate.

The reserve's budget is at most `2^r`. `correctedBlock_rate_bound` first divides by the true corrected size, then bounds this by division by the original positive size. That second step uses nonnegativity of the numerator, so increasing the length cannot reverse the intended inequality.

`meanCost_le_approx_block` gives the explicit overhead

\[
\left(\frac{2\operatorname{TV}(P_p^{\otimes m},\mu)}{\min(p,1-p)}+\frac2m\right)\log2.
\]

For any actual `FourierApproximation`, this tends to zero. `meanCost_le_approximation_rate` compares genuine extended-real limsups; `meanCost_le_fourierCost` then takes the infimum over all approximations. The interior equality is obtained by combining this with the forward block theorem. I found no unsupported continuity assumption in this argument.

## 4. Endpoints and sign/count conventions

The code consistently uses Boolean `false` for a plus Bell sign and `true` for a minus sign. `plusCount` counts false coordinates; `hammingWeight` counts true coordinates; their sum is the word length. `plusLevel` is the reverse of the shell level, and the code proves that bridge explicitly. `plusMass_productLaw` therefore yields the intended binomial law with parameter `p`, not `1-p`.

`BellMeanEndpoints` independently proves that a normalized nonnegative law of mean zero is supported on the all-true word, while mean equal to the full length forces the all-false word. Both are deterministic Bell-sign targets. Every Fourier coefficient of a law within total variation `δ` of a deterministic target has absolute value at least `1−2δ`. Eventually `δ<1/4`, giving `2^N≤2B`. The already proved factor-two rate lemma then gives exact rate `log 2`; no logarithm of a potentially nonpositive bound is taken.

The endpoint-complete equality explicitly splits `p=0`, `p=1`, and the strict interior. Both deterministic endpoint costs equal `log 2`.

**Parameter reminder for manuscript prose:** these are endpoints in plus probability `p`. In the coherence parameter `c=2p−1`, the manuscript's `c=0` is `p=1/2`, the uniform sign law and zero-cost separable target. It must not be identified with the deterministic endpoint `p=0`. The nontrivial claimed half-pair point `c=2/π` is different again; it depends on the remaining analytic curve evaluation.

## 5. Literal finite minima

`BellMeanAttainment` defines the fixed-size fiber as actual probability laws with exact mean. It proves closedness, boundedness in the finite cube, compactness, and nonemptiness via the actual product law. Continuity of the Fourier budget gives an attained minimum, including endpoint probabilities.

`minimumBudget` is the infimum of budgets on that fiber, and `exists_minimumBudget` identifies it with a realized law. Its lower bound `1` justifies the logarithm. `exists_rate_minimizer` and `minimumRate_le` use monotonicity of the logarithm. Finally, `meanCost_eq_iInf_minimumRate` identifies the flattened cost with the infimum over positive sizes of the normalized logarithm of that attained minimum. The successor-indexed version matches the `n+1` asymptotic interface.

This is the right way to close the literal `min` in the manuscript. It proves finite-size attainment only; no optimal block length is asserted.

## 6. Manuscript coverage corrections

The inspected manuscript snapshot still said that filtering estimates, the asymptotic Fourier reduction, and the tensor-power/sign-mixture identification remained written specializations. Those statements have become stale with this development and should be updated in the root integration.

Coverage should be stated theorem by theorem:

| Manuscript content | Inspected formal scope |
|---|---|
| Finite operational optimum and exact plus-count reduction | Existing completed finite development |
| Asymptotic Fourier formulation | Actual channels, normalized approximations, rate-set equivalence and cost equality |
| Qualitative mean-cost identity on `0≤p≤1` | Full forward/reverse argument and deterministic endpoints |
| Inner minimum over fixed-size exact-mean laws | Attainment and equivalence to flattened infimum in the new attainment module |
| Generic finite filtering/reserve error and budget | Actual normalized output law and actual physical preparation channel |
| Displayed `N^(3/4)` schedule and `O_p(N^(-1/8))` error | Written proof; not the schedule instantiated by `BellMeanSufficiency` |
| Square-root/logarithmic schedule | Written proof |
| Explicit parametric curve and half-pair value | Written potential-theory argument |
| Exponential strong converse and squared-fidelity decay | Written analytic argument |

The qualitative theorem does not establish a computable rate for how large a finite block must be to approximate the infimum `L(p)`. The manuscript already acknowledges this limitation; retain it.

## 7. Primary-literature findings and novelty boundary

The following sources were opened directly on arXiv or the original publisher during this review. Their operational conventions, rather than title similarity, determine the comparison.

**[R1] Audenaert, Plenio and Eisert (2003).** [Primary preprint](https://arxiv.org/abs/quant-ph/0207146), [DOI](https://doi.org/10.1103/PhysRevLett.90.027901). Page 2 explicitly distinguishes vanishing-error PPT cost from exact preparation at finite lengths. Its theorem links the latter to logarithmic negativity under the relevant positivity condition. The general measure-and-prepare dilution strategy predates this manuscript. This source supports the manuscript's exact-versus-approximate distinction; it does not supply the proposed vanishing-error curve.

**[R2] Wang and Wilde (2020).** [Primary preprint](https://arxiv.org/abs/2007.14270), [DOI](https://doi.org/10.1103/PhysRevLett.125.040502). Proposition 1, equations (5)–(6), gives the exact one-shot criterion using a normalized auxiliary state and two partial-transpose inequalities, together with a measure-and-prepare channel. These are prior results. The family's explicit elimination of the auxiliary state and treatment of outside-support mass should be described as the manuscript's specialization, not as invention of that general channel criterion.

**[R3] Lami, Mele and Regula (2025).** [Primary preprint, version 2](https://arxiv.org/abs/2405.09613v2), [DOI](https://doi.org/10.1103/PhysRevLett.134.090202). The main theorem computes the zero-error PPT cost through a convergent semidefinite hierarchy. The discussion preceding Theorem 1 and Lemma 4 identify the incorrect general additivity claim for `Eκ`; the regularized characterization remains useful. The present bridge does not depend on the incorrect additivity claim and must not cite the older single-letter claim as established general input.

**[R4] Mele, Sen and Lami (2026).** [Primary preprint](https://arxiv.org/abs/2611.41528), submitted 30 November 2026. The first page expressly requires zero error for all sufficiently large copy numbers and distinguishes that task from usual vanishing error. Its finite-level hierarchy result concerns exact PPT cost. It is current relevant context, not a replacement for the theorem inspected here. It remains a preprint in the verified record.

**[R5] Horodecki, Oppenheim and Horodecki (2002).** [Primary preprint](https://arxiv.org/abs/quant-ph/0207177), [DOI](https://doi.org/10.1103/PhysRevLett.89.240403). Proposition 1 makes operational identification of regularized PPT entanglement of formation conditional on monotonicity under PPT maps and asymptotic continuity. The subsequent discussion includes this same two-Bell family. It must be acknowledged, but its conditional operational premise is not an unconditional solution of the present cost problem.

**[R6] Vidal, Dür and Cirac (2002).** [Primary preprint](https://arxiv.org/abs/quant-ph/0112131), [DOI](https://doi.org/10.1103/PhysRevLett.89.027901). The paper computes LOCC entanglement cost for arbitrary mixtures of two Bell states. The family itself and its LOCC benchmark are therefore established prior work; the current question concerns a different operation class and should remain labeled accordingly.

**[R7] Rains (2001).** [Primary preprint](https://arxiv.org/abs/quant-ph/0008047), [DOI](https://doi.org/10.1109/18.959270). The paper establishes the PPT distillation semidefinite program, symmetry reductions to linear programs, polynomial methods, and maximally correlated distillation rates. These methods and benchmarks are antecedents. They should not be presented as discoveries of the present formation manuscript.

**[R8] Barber and Pirandola (2026).** [Primary preprint](https://arxiv.org/abs/2611.33317), submitted 24 November 2026. The paper concerns vanishing-error distillation of Bell-diagonal states and Rains-bound attainment. Its polynomial and harmonic methods are close methodological context, while its operational direction differs. Appendix D attributes the test-polynomial representation to Rains. The manuscript's comparison is substantively appropriate; no priority conclusion follows merely from that difference.

**[R9] Baillon, Cominetti and Vaisman (2016; online 2015).** [Primary preprint](https://arxiv.org/abs/0806.2350), [publisher DOI](https://doi.org/10.1017/S0963548315000127). Theorem 1 gives a uniform maximal-atom bound for sums of independent Bernoulli trials, with the optimal universal constant approximately `0.4688` after multiplication by the standard deviation. This is broader classical background for inverse-square-root binomial smoothing. The current adjacent-shift estimate follows directly from a finite binomial difference identity and Cauchy–Schwarz. Treat its Lean implementation as a verified elementary dependency, not as new probability theory. This review does not claim that [R9] states the identical `(N+1)` constant used by the code.

**[R10] Bergweiler and Eremenko (2015).** [Primary preprint](https://arxiv.org/abs/1409.4640), [publisher DOI](https://doi.org/10.5186/aasfm.2015.4022). Theorem 1 characterizes limiting zero measures of positive-coefficient polynomials using conjugation symmetry, mass at most one, and radial maximality of the specified logarithmic potential. Equation (1.3) records Obrechkoff's sector inequality. These are the manuscript's external analytic inputs. The theorem does not itself prove the particular obstacle, normalization control, tilt argument, or formation curve in this manuscript.

Targeted searches included combinations of PPT cost, dephased/two-Bell states, Fourier norms, exact means, filtering, and the named papers. No directly matching earlier theorem for the exact mean-to-product Fourier construction or the claimed parametric formation curve was located in this bounded search. That is a search result, not evidence of priority or an exhaustive novelty verdict. The honest contribution description is a family-specific operational reduction and constructive mean-to-product bridge, with a separately proposed analytic evaluation. The new Lean coverage is a verification contribution; it is not itself proof that the underlying mathematical statements were previously unknown.

## 8. Analytic work that remains separate

I inspected the manuscript's use of the positive-polynomial theorem, its normalization step, and its stated order of tilt/block/output limits. Those steps are outside the completed Lean bridge. I have not independently reconstructed the full potential-theory proof, so this review does not certify the explicit curve or the strong converse.

The remaining analytic obligations include the complex square-root and arctangent branch choices, boundary regularity and normal derivative jumps, the globally subharmonic reflected obstacle, maximum-principle comparison on truncated cylinders, the Riesz measure and logarithmic-moment estimates, uniform integrability at the positive normalization point, the moving-point upper bound on the compactified imaginary axis, convex derivative convergence under tilting, and the strong-converse overlap/fidelity estimates. The finite and mean-cost identities now isolate these obligations more cleanly, but do not discharge them.

The mathematical endpoint `c=2/π` yielding half a Bell pair still rests on the explicit curve evaluation. Avoid any statement that the full main formation formula or its exponential strong converse has been checked by Lean.

## 9. Verification and source snapshot

A separate read-only Lean invocation imported `Extensions.BellMeanEndpoints`, printed the `meanCost` definition, checked the exact main forward, reverse and closed-interval operational theorem types, and printed their axioms. It exited zero. The checked declarations depend only on `propext`, `Classical.choice` and `Quot.sound`:

- `BellMeanSufficiency.mean_block_sufficient`
- `BellMeanCorrection.meanCost_le_approximation_rate`
- `BellMeanEndpoints.meanCost_eq_fourierCost`
- `BellMeanEndpoints.iid_quantumCost_eq_meanCost`

This is an independent imported-artifact spot check in addition to the authors' reported strict builds. It is not a fresh rebuild of every dependency and does not replace root's combined source audit, imported-environment replay, or exact public commit binding.

Inspected hashes before the integration's manuscript updates:

| Source | SHA-256 |
|---|---|
| `Extensions/BellMeanSufficiency.lean` | `ae9ae5f9ab48326d520c8c342d4a52430c6ce3b8641832fa0f207140e4d91749` |
| `Extensions/BellMeanCorrection.lean` | `1018c8929fb766fb439465dc05f561c73b6ef9385914d12102c53e9df993d93c` |
| `Extensions/BellMeanEndpoints.lean` | `7e3c9a48956ab276aa70dde60f16153521ff0a073b9576864dcb981ae86f2a59` |
| `Extensions/BellMeanConstraint.lean` | `edf3265652c234e4ae401de5927d1194f08ab2c5708a46ded44f93fd4633a9ea` |
| `Extensions/BellBlockConcentration.lean` | `90a4dc5be1e1bee1b921dc754cd9ebf036b906e1be099c17a04d771e6609f737` |
| `Extensions/BellTensorPower.lean` | `1830667eff8918be9966e8b343be95146e023244c18e349392f0a2869fa1e944` |
| `Extensions/BellAsymptotic.lean` — self-review | `63ff93f4ef1d4ef20e8faa42f45435ec8e31d00d9d251287e8f5a9b9928485b9` |
| `Extensions/BellFilteringProtocol.lean` — self-review | `4fae524ead45d9d4158dae9972571b8a7eabdd3e242159c8e21d18ad6d52f325` |
| `papers/bell-formation.tex` | `2e5d37717f3217c82f3b8edc693480876eec707a62c02129bf053c97a71ca75e` |
| `notes/bell-formation.tex` | `74827191183c493161d2fb1b65d56f12d0bc4c468238ffd3d53ee4c0817be185` |

The attainment source was added during review; its final hash/import check is recorded in the completion addendum below. No proof source, registry, manuscript, Git state, or publication was modified by this review.

### Completion addendum

The final inspected attainment source has SHA-256 `3daec1adef6e402d11f8c221bd99dd7fd23a5a816c3152d4065fae159fe9b7da`. I also read its final direct export, `BellMeanAttainment.iid_quantumCost_eq_iInf_finite_minimum`. It equates the actual grouped-tensor operational cost to the infimum over `n+1` of `log (minimumBudget p (n+1))/(n+1)`, for the full closed probability interval. Its proof composes the endpoint-complete operational identity with the attained-minimum identity. This closes the manuscript's notation at the source level without an additional semantic assumption.

The attempted separate import check for this last module occurred after root had deliberately removed this worktree's project build products to start a clean replay. Lean therefore reported that the project module prefix was unavailable. I did not rebuild or interfere with the clean replay. This was an unavailable compiled-artifact check, not a proof failure. Root's final source build and audit remain the verification evidence for the attainment source; the earlier successful independent import check of the final endpoint theorem remains separately recorded above.

I then read the updated `notes/bell-formation.tex`, SHA-256 `143b37e3f9b4a71d77e9e4870730412486ebe11dc27bb300957d5d3f1b1a0ec7`. Its new fixed-accuracy proposition has exactly the error and rate envelopes proved in `BellMeanSufficiency`. The abstract and proof-scope section now correctly distinguish the full qualitative cost identity from the two unformalized quantitative refinements and the remaining potential-theory/strong-converse argument. The replacement binomial derivative identity has the correct sign, `N+1` index and factor of one half in total variation. The earlier stale-coverage finding is resolved in this source update. The generated `papers/` version was still awaiting regeneration at that read; root owns that integration step.

Review frozen after resolving these concrete concerns. No additional blocking semantic issue was found in the inspected mean-cost bridge. This conclusion does not extend to an independent verification of the full analytic formation curve or a claim of research priority.
