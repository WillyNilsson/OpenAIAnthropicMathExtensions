# Observation-thresholds flagship: source-pinned scientific audit

**Source:** [ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3)  
**Review:** 14 December 2026, bounded adversarial AI source review; no independent human review is claimed.

## Finding

**No mathematical counterexample or established proof defect was found in the central claims examined.** The paper contains substantive arguments for the new copy law, including a dimension-independent permutation comparison, a treatment of missing representation blocks, an operator trace norm comparison, and explicit channels in both directions. Its Gaussian result does not rest solely on convergence of a statistic.

This is a bounded review, not an exhaustive verification. The highest remaining review priorities are the operator insertion argument in Lemma 80, its use to construct a common positive reference and two simulation channels, and the path bound in Lemma 83 used for uniformity in the weak bit strength. They are **residual proof-review obligations, not demonstrated defects**. Neither the finite tests nor the supporting Lean modules certify these universal analytic arguments.

The source review covered the new sections at TeX lines 12112–13566 (PDF pages 159–176), with the relevant one-bit core, moment criterion and label-count dependencies at lines 11028–11438. It did not audit the entire manuscript, establish priority, or review the later formalization branch.

## Precise claims and limits

| Result | What the source actually claims | Essential scope |
|---|---|---|
| [Theorem 76, lines 12123–12140](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds/observation.tex#L12123-L12140), PDF p.159 | Fixed-error copy count \(\Theta(L^{2-2/r})\), where \(r\) is the first unequal open cyclic moment. | Fixed base pair; calibrated side; an independent maximally mixed \(L\)-level register; one Haar frame on the **whole enlarged laboratory**, persisting across copies. The lower constant is absolute for \(2\le r\le L\); the upper constant may depend on the pair, \(r\), and error. |
| [Theorem 78, lines 12567–12616](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds/observation.tex#L12567-L12616), PDF p.165 | Two-way asymptotic equivalence to \(Y=aT_i+Z\), uniformly over the stated family. | Fixed \(r\), fixed finite spaces, compact family with common lower moments; \([M_r,\eta^{\otimes r}]=0\). Distinct \(M_r\)'s need not commute. Total variation controls the forward channel and trace distance controls preparation. |
| [Theorem 82, lines 13060–13089](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds/observation.tex#L13060-L13089), PDF p.171 | \(\Theta(\min\{L/\epsilon,L^{2-2/r}\})\), uniformly in \(0\le\epsilon\le1/4\). | The specified fixed labeled Bell family and a specified readout **on every preparation**. The report is marginally fair under both candidates. For \(\epsilon=0\), \(L/\epsilon=\infty\). |
| [Theorem 84, lines 13241–13278](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds/observation.tex#L13241-L13278), PDF p.173 | Two independent Gaussian scores at the crossover, giving the quoted success curve. | The other laboratories and the classical report are calibrated; \(\epsilon\to0\), \(m/L^{2-2/r}\to c<\infty\), \(m\epsilon/L\to t<\infty\). The example gives a limiting probability, not a finite-\(L\) confidence bound. |

If the side also has an unknown persistent frame, [Corollary 77](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds/observation.tex#L12173-L12233) uses the first order at which **one common frame cannot align the complete lower-moment lists**. That is not generally the first nonzero scalar invariant of the fully averaged experiment. The paper's separate-frame example has first visibility four but copy exponent one. [Corollary 81](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds/observation.tex#L12995-L13058) gives Gaussian **mixtures** over the residual stabilizer; replacing them by a closest-orbit distance is not justified.

## Proof checks and remaining obligations

### 1. General copy law: substantive support; no defect identified

The lower proof does not assume a path between equal-moment states. The lift and purification channel reduce the comparison to a scalar central element \(W_m\), independently of the size of the quantum side. The short-cycle comparison is allowed to be signed.

I checked the scaling in the three main estimates at [lines 12312–12424](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds/observation.tex#L12312-L12424). The zero-free disk argument bounds the complex alphabet by \(16/L\). Centering makes the first \(r-1\) powers vanish. The Schur/Hilbert–Schmidt comparison then gives an exponential bound with
\[
 b=289em/L^2,\qquad x=L^2b^r.
\]
At sufficiently small fixed \(m/L^{2-2/r}\), \(x\) is uniformly small. The separate power-tail estimate retains coefficients on representation blocks missing from the \(L\)-dimensional physical tensor space; it does not discard them without justification. Since \(r\le L\), its tail is bounded by \(2b^{L+1}\le2b^r\). These steps explain the claimed uniformity of the **lower** bound.

The upper argument's connected-word estimate gives variance \(O_j(m^j)\) for \(m\le L^2\), against mean of order \(m^j/L^{j-1}\). At the asserted scale this supplies the required signal-to-noise ratio. Its constants depend on the fixed pair and finite side-matrix basis, as the theorem states.

The [growing-order paragraph, lines 12543–12557](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds/observation.tex#L12543-L12557) uses only this absolute lower bound. It does not claim uniform upper constants or a growing-\(r\) Gaussian limit. The \(N^2/(\log N)^6\) consequence also depends on the earlier \(O(k^3/\delta^2)\) label construction, which merits its own specialist check if that consequence is promoted to the lead result.

### 2. Gaussian equivalence: highest review priority

**High residual priority — Lemma 80, [lines 12711–12839](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds/observation.tex#L12711-L12839), PDF pp.166–168.**

The proof uses a finite Jucys–Murphy inverse expansion, so it avoids an inverse on the kernel of \(W_m\). Its remainder is
\[
 O\!\left(m^{hr/2}(\sqrt m/L)^H\right),
\]
which vanishes at fixed \(r\) for the stated \(H>hr(r-1)\). The connected-pattern inequality eliminates components with at least three marked cycles; inverse pairs survive. The proof then cancels isolated insertions through a finite formal inverse identity and identifies the resulting weighted second moments with Hermite polynomials.

These are credible, substantive proof steps. The remaining obligation is to check the **general operator-valued** cancellation and mixed \(P_h,P_h^*\) weighted second-moment argument independently. The 94 finite scalar insertion checks do not establish that lemma for arbitrary side operators or all orders.

**High residual priority — two channels, [lines 12842–12991](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds/observation.tex#L12842-L12991), PDF pp.168–169.**

I checked the main bounded-likelihood algebra. From \(gB=(1-g)B_i+o_1(1)\), taking adjoints gives approximate commutation with \(B+B_i\); expressing \(B\) as \((1-g)(B+B_i)+o_1(1)\) then gives the needed approximate commutation with the individual comparisons. Positive sandwiches yield a common positive reference. The source subsequently specifies interval measurements and preparation from cell states, rather than inferring equivalence from marginal CLTs alone.

The next proof obligation is a specialist check of the full order of the truncation, clipping, spectral-window and partition limits, including uniformity over the compact family. The noncommutative bounded-function approximation and reconstruction bounds remain analytic written steps.

### 3. Weak bit: scaling consistent; path estimate remains central

**High residual priority — Lemma 83 and the crossover derivative, [lines 13138–13233](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds/observation.tex#L13138-L13233) and [13309–13409](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds/observation.tex#L13309-L13409), PDF pp.171–174.**

The desired lower bound needs \(O(\epsilon m/L)\), not a bound that loses \(\epsilon\) when \(m\gg L\). The paper supplies a path lemma precisely for that purpose. In the proposed purification, \(|z_i|\le2\) and \(1+bsz_i\ge1/2\) for \(s\le1/4\), so the diagonal derivative generator has norm at most two. Integrating the order-two path estimate therefore retains the required \(\epsilon m/L\) factor.

For the crossover, higher-cycle derivatives cost \(O(\sqrt m/L)=o(1)\); the remaining centered second-order insertion gives the displayed likelihood derivative. Mixed-cycle power counting pairs only equal cycle lengths, supporting independence of the order-two and order-\(r\) Gaussian scores.

The outstanding check is the weighted Cauchy–Schwarz/covariance argument of the general path lemma and its centered insertion extension. No contrary example was found. Uniformity here is for the specified fixed Bell family and fixed \(r\), not arbitrary weak readouts.

## Independent numerical example

I constructed the actual one-bit \(32\times32\) density matrices from the coded core and directly contracted the open two- and four-cycles. This calculation did not import the manuscript's check.py or its transfer-matrix code. The entries are dyadic; the computed squared results were checked against exact rational values. Labels and report derivatives were evaluated with rational arithmetic.

| Quantity | Independently reproduced value |
|---|---:|
| Side reduction on its support | \(I_8/8\) |
| \(D_2^2\) | \(3/64\) |
| \(D_4^2\) | \(45/32768\) |
| Signed powers \(s_1,s_2,s_3,s_4\) | \(1/5,0,0,1/135000\) |
| \(\|S_1-S_0\|^2\) | \(1/15000\) |
| Squared high-order signal at the example scale | \(3125/2048\) |
| Additional squared weak-bit signal | \(4/3\) |
| Limiting success without bit | \(0.7315911443371592\) |
| Limiting success with bit | \(0.8010730455621367\) |

Thus the quoted **73.16% → 80.11%** arithmetic is consistent with the actual core and Theorem 84. It remains conditional on that theorem's asymptotic equivalence. The bit is supplied **on each preparation** by the same label-readout channel under both candidates. It is not a one-off hint about the unknown hypothesis.

Reproduction: independent_example_check.py and independent-example-check.json.

## CI evidence and source identity

[Actions run 49310201112](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49310201112) completed successfully at **16:09:37 Stockholm on 14 December 2026** (15:09:37 UTC). The three successful jobs ran:

- Exact deep Python checks, the independent JavaScript label verifier, and the rank-list check.
- A pinned Tectonic rebuild, log checks, and byte comparison with the committed PDF.
- Strict compilation, 102 named axiom reports in eight isolated Lean modules, and fresh kernel replay. Reported axioms were propext, Classical.choice and Quot.sound.

The run's head is ac6d56b, but the job logs show the actual PR-merge checkout **0336d14a5ea9230b7b04133ab4bb6fa9e94f844d**, merging it into 7bc27e742e62c45e8a0203ad800958cc683464c0. I fetched the pinned ac6d source and PDF through the GitHub connector, and both hashes match the successful job:

| File | Git blob | SHA-256 |
|---|---|---|
| observation.tex | 7f574b7bc029a8eaae2742aad2f785c68b42875a | ced37caaa697c3668fd0102afe3f9f89e934874f296e6e305b7d3f1e82e638cc |
| observation.pdf | 82ba0b8dfe369b60c4a76655a2fd59a0de5ffbf4 | bf228b013d69e13b65a8ae07b9d2a3773ccad763b15ffe1bf3b882988b73b8a1 |

Workflow blob: ebc5350e1188e4fe7362cae3b4cb56e946df8940. Full receipt: ci-scope.json; raw fetched logs are retained alongside it.

These are evidence of successful finite checks, selected formal proofs and reproducible typesetting. [The manuscript itself states that the new observation-law, Gaussian and weak-bit arguments are outside the supporting Lean modules](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds/observation.tex#L13752-L13758). Later formalization activity is separate from this source pin and was not reviewed here.

## Supervisor handoff

Preserve the hypotheses in the claim table, distinguish per-copy readout from a one-off bit, retain the asymptotic qualifier on the numerical example, and retain written-proof/finite-check/Lean distinctions. Pass the operator insertion, common-reference/channel and weak-bias path arguments to targeted specialist review. This bounded audit gives no established mathematical defect as a basis for rejection, and no basis to claim full formal verification, independent human validation, priority, or venue acceptance.

The source checkout is separate and clean at the requested commit. No owner branch, remote source, permission, publication record or external message was changed.
