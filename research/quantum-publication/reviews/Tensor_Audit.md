# Review of the positive tensor theorem and the two-test manuscript

**14 December 2026. Internal mathematical audit by ChatGPT under Willy Nilsson's direction.**

## Assessment

The central tensor argument survived a fresh line-by-line audit. I did not identify a counterexample or an invalid inference in the positivity reduction, common-subset selection, universal covariance, disjoint-block contraction, or final sequence argument. The statistical two-copy reduction and the Werner calculation also survived the checks described below. This is a written-proof assessment by another AI pass, not independent human review and not a certificate of the full theorem.

The result has a credible publication target in its present mathematical scope: an exact multiplicativity theorem for positive operator tensors under local Hilbert–Schmidt tests, with a universal half-exponent bound for unmodified separable-input repetition. It is substantially stronger than the finite antisymmetric example. A focused paper should make this theorem the main result and put its applications in a clear dependency order. The entire research kit contains additional projects whose claims require separate review.

The revised core proof is in `tensor/tensor_core_body.tex`; `tensor/tensor_core.tex` supplies a standalone wrapper. Its compiled eight-page PDF is `tensor/tensor_core.pdf`. The revision adds explicit finite error bounds and fully quantified limiting arguments; it does not merely reformat the original note.

## What changed in the proof

The original common-subset lemma used an unspecified error tending to zero. The revision fixes an informationally complete POVM with q outcomes and dual reconstruction operators of trace norm at most κ. On a Ramsey-selected set, for r blocks of length ℓ whose ordered two-site marginals differ by at most δ, the selected r-site marginal has distance at most

\[
\delta+2r\kappa^r\sqrt q\sqrt{2/\ell+4\delta}
\]

from a mixture of identical one-site tensor powers. The proof makes clear why ordering causes no symmetry assumption: only same-outcome pair probabilities enter the empirical-frequency variance. The conditional vector W is shown to be the measurement probability vector of a genuine quantum state, rather than an arbitrary point in a classical simplex.

The covariance is now written explicitly as

\[
D_{d,k}=\frac{1}{k!\binom{k+d^2-1}{d^2-1}}
\sum_{\pi\in S_k}d^{\#\operatorname{cycles}(\pi)}U_\pi.
\]

This exhibits the exact real-symmetry and commutation properties required in the vectorized contraction. The proof also gives the strictly positive lower bound D ≥ I/(C d^k), and explains why complex positive test matrices are essential in the square-root averaging step.

For a_n=b(Ω^⊗n), the revision keeps all finite errors until the end. With k-site blocks, L selected blocks, a common marginal error η, C_i=binom(k+d_i²−1,d_i²−1), J_i=D_i^(−1/2), and a purifying space R, it obtains

\[
\frac{a_n}{a_{n-k}}
\le b(\Omega)^k\prod_i\sqrt{C_i}
\left[
\left(1-\frac1L\right)\prod_i\sqrt{C_i^2+\eta\|J_i\|_2^2}
+\frac{(\dim R)^k}{L}\prod_i\|J_i\|_2
\right].
\]

This is the principal audit improvement. It displays why an approximation error is multiplied by a_(n−k), instead of being compared with the exponentially small target a_n. It also exposes the order of quantifiers: n tends to infinity at fixed k,L; L tends to infinity at fixed k; and only then k tends to infinity. Each residue class modulo k is handled explicitly in the logarithmic telescoping step. Supermultiplicativity then forces the equality at every finite length. A separate Lean agent has formalized the final asymptotic-to-finite logical bridge; consult its actual compiled theorem statement and audit for the precise hypotheses.

## Detailed audit findings

| Step | Finding | Why the distinction matters |
|---|---|---|
| Positive local optimizers | The polar-decomposition inequality is valid for arbitrary complex local matrices. Absolute values factor and preserve Hilbert–Schmidt norm. | The residual cross-block matrix need not be Hermitian; using positivity only for that residual would leave a gap. |
| Ramsey selection | The proof is valid at fixed local dimensions and fixed selected size. Uniform thresholds follow from finite nets and finite Ramsey numbers. | There is no useful efficiency bound here, and no global permutation symmetry can be assumed. |
| Universal covariance | The partial trace of the symmetric projector dominates every density power with polynomial C. Its permutation expansion commutes with every σ^⊗k. | Commutation is indispensable to the reverse square-root comparison; operator monotonicity alone would not prove it. |
| Cross-block formula | I independently derived the index order from actual insertion maps. It contains Ω_(a′b), and the contracted matrix is tested against Ω^⊗(n−k). | An unnoticed partial transpose or conjugation would break the reduction. |
| Local contraction norm | It is a rank-one test on row coordinates of one block and column coordinates of a disjoint block. | They are not the two members of the same selected paired site. Product marginals arise only after retaining members from different iid paired sites. |
| Diagonal terms | The ancillary factor is (dim R)^k, and the local norm cost is ∥J_i∥₂. | This factor may grow exponentially in k, but is suppressed by 1/L before k changes. |
| Distinct positive tensors | The Schmidt Cauchy–Schwarz inequality has unit local doubled tests because their squared Schmidt coefficients sum to one. Hermitian local operator bases make the coefficient tensors real. | The extension from identical powers is valid without assuming Ω and Ψ are real in the computational basis. |
| Purification bridge | The extra purifying space is another laboratory for the vector norm. A real positive matrix admits a real purification. | General complex tests receive a conjugate-pair upper bound, while exact even-copy reduction requires the stated reality condition. |
| Concentration | The observable square is bounded by the spectral chord, and scalar Chernoff optimization gives D_bin/2. | There is no independence assumption on the laboratory registers. |
| Type comparison | The maximizing two-copy law can be made PSD as a matrix of probabilities. Its tilted law has μ_ii ≥ r_i². | This provides diagonal atoms and removes the parity/lattice obstruction in the bounded-overhead construction. |
| Werner formula | The two marginal swap expectations are each at least the global overlap divided by d, giving the affine maximum at r=0 or r=1. The switch and tangencies agree with the manuscript. | It is a relative entropy to separable states. The older PPT-relative answer has a different last branch. |

For the type construction, I checked the existence of the optimizing score after restricting to the target support, convex duality of the two-copy formula, the PSD optimizer argument, diagonal splitting of the tilted law, parity correction with a bounded number of singleton columns, and the O(1) total relative-entropy remainder. I found no gap in those steps. The second-order statement depends on a classical central limit argument and remains outside the new finite Lean coverage.

## New reproducible checks

`tensor/tensor_audit_checks.py` is independent of the original `repeatcheck.py` implementation. It constructs actual two-site insertion maps, including nonadjacent selected sites, rather than only testing the one-site specialization in the original check. It also builds the universal covariance directly from permutation matrices.

The completed run contains:

- 168 complex covariance tests, for d=2 and k=1,…,4 and d=3 and k=1,…,3. Each verifies positivity of C D−σ^⊗k, the pointwise square-root inequality, commutation, and the crossed vectorization contraction. The smallest sampled eigenvalue slack was 0.0000651597044219; the largest commutator norm was 3.11×10^−17.
- 36 two-site Gram contraction tests with physical dimensions 2 and 3, ancillary dimensions 1 and 2, and block positions {0,1}, {0,2}, and {0,3} in four sites. The maximum absolute residual was 4.49×10^−16. The vectorized marginal identity for the local contraction norm also passed.

The machine-readable result is `tensor/tensor_audit_checks.json`. These are floating-point diagnostics of identities and matrix inequalities on finite inputs, not global optimization certificates and not a proof of the selection lemma or limits. The root agent's separate random PSD search also found no candidate one-versus-two-copy violation; both sides of that search are numerical lower bounds and must be described as such.

## Literature and novelty map

The following primary sources were opened and checked on 14 December 2026. Search coverage included positive operator tensor norms, injective Hilbert–Schmidt norms, weak multiplicativity, QMA(2) repetition, geometric entanglement regularization, and Werner relative entropy. No source found states the full positive-operator theorem proved in the candidate manuscript. That is a search result, not a proof of priority.

| Source | Established or claimed result | Relation to this manuscript |
|---|---|---|
| [Werner and Holevo, *Counterexample to an additivity conjecture for output purity of quantum channels*, J. Math. Phys. 43, 4353–4357 (2002), arXiv:quant-ph/0203003](https://arxiv.org/abs/quant-ph/0203003) | Failure of ordinary maximum-output norm multiplicativity and general injective tensor norm multiplicativity. | Essential background. Does not refute positivity-restricted b or the half-exponent upper bound. |
| [Montanaro, *Weak multiplicativity for random quantum channels*, CMP 319, 535–555 (2013), arXiv:1112.5271v2](https://arxiv.org/abs/1112.5271) | Page 3 explicitly discusses universal exponent n/2 as a possible bound. Theorem 3 on page 4 proves exponent 1/2−o(1) with high probability for random channels under rank/dimension hypotheses. | This is a particularly close missing reference. The proposed universal all-input result should be compared to it prominently. |
| [Harrow and Montanaro, *Testing product states, quantum Merlin-Arthur games and tensor optimisation*, J. ACM 60(1) (2013), arXiv:1001.0017](https://arxiv.org/abs/1001.0017) | Efficient product test and QMA(k) amplification through a separable accepting operator. | The new claim repeats the original possibly entangled accepting effect without inserting a product test. |
| [Lancien and Winter, *Flexible constrained de Finetti reductions and applications*, arXiv:1605.09013](https://arxiv.org/abs/1605.09013) | Dimension-dependent repetition/concentration. Remark 4.7 asks for dimension-independent trace-norm CEMI faithfulness; Remark 4.9 derives the concentration implication. | Direct motivation for the dimension-independent consequence. Its symmetric-projector identity also supports the universal covariance construction. |
| [Zhu, Chen and Hayashi, *Additivity and non-additivity of multipartite entanglement measures*, NJP 12, 083002 (2010), arXiv:1002.2511v5](https://arxiv.org/abs/1002.2511) | Proposition 21 gives one/two-copy antisymmetric quantities, including E_R(α_d^⊗2)=log(2d/(d−1)); the paper asks for their regularizations. Entrywise nonnegative states have their own additivity theorem. | The finite antisymmetric example is prior work. The claimed all-copy regularization and general tensor theorem go beyond that calculation. |
| [Audenaert, Eisert, Jané, Plenio, Virmani and De Moor, *The asymptotic relative entropy of entanglement*, PRL 87, 217902 (2001), arXiv:quant-ph/0103096v2](https://arxiv.org/abs/quant-ph/0103096) | Theorem on PDF page 2 gives the asymptotic answer **with respect to PPT states**, explicitly defined on page 1. | The published abstract's shorter wording can mislead. The new separable-state candidate agrees through the linear regime and differs on its last curved branch. |
| [Christandl, Schuch and Winter, *Entanglement of the Antisymmetric State*, CMP 311, 397–422 (2012), arXiv:0910.4151](https://arxiv.org/abs/0910.4151) | Antisymmetric entanglement bounds, including the squashed-entanglement upper bound used in the other half of the paper. | Retain attribution. The present core is not an LOCC cost or distillability formula. |
| [Ximing Wang, *Exact tensor powers of the qutrit determinant and the Werner–Holevo output operator norm*, GitHub release v1.0.0, 7 December 2026](https://github.com/vexpaer/justsomepaper/tree/qutrit-werner-holevo-all-tensor-powers-v1.0.0/papers/qutrit-werner-holevo-all-tensor-powers) | AI-assisted manuscript claims exact all-copy qutrit values, including odd lengths. I fetched and read its complete TeX source through GitHub. | Direct precursor acknowledged in the original kit. Its common-reference near-separability selection is different from the multi-site Ramsey lemma but informed the investigation. It neither states the full positive operator theorem nor treats arbitrary local dimensions. |
| [Bhattacharyya, Mančinska and Zhao, *Quantum interaction can superactivate cheating under parallel repetition*, arXiv:2609.31223](https://arxiv.org/abs/2609.31223) | Claims failure of parallel repetition for certain interactive quantum games due to extra quantum resources in the questions. | Model distinction worth a sentence. It is not a counterexample to a fixed measurement on initially separable submitted states. |

Wang's exact source inspected was `papers/qutrit-werner-holevo-all-tensor-powers/paper.tex` at the named release tag, Git blob `3b05699c7c1e669170e39f49ad093f1e156c964d`. It is cited as an unreviewed mathematical claim, not external verification of our manuscript.

## Publication recommendations

Use the expanded core proof in the focused two-test paper. Put the finite error bound before the asymptotic argument, and keep the distinction between real effects and complex laboratory inputs in the theorem statement. State the weaker conjugate-pair conclusion separately for general complex effects. Add Montanaro's random-channel result and the exact older antisymmetric result to the related-work section. Retain the acknowledgement of Wang's manuscript and describe it as a precursor with narrower scope.

Keep the formalization ledger explicit: the new sequence bridge is formal mathematics under its visible hypotheses; the original Lean files concern specified different parts of the kit; the Ramsey lemma, universal covariance, full tensor theorem, information-theoretic memory argument, and asymptotic statistical consequences do not acquire an end-to-end certificate from those files. Reproducibility checks and formal verification should remain separate evidence categories.

No contacting of researchers, external publication, or submission was performed in this audit.


## Completed manuscript integration

The full revised paper is now complete in work/repetition/Two_tests_at_a_time.pdf, with main source work/repetition/Two_tests_at_a_time.tex and a self-contained relative-source archive work/repetition/Two_tests_at_a_time_source.zip. It is 30 pages, with 12 primary references. It incorporates the expanded tensor proof; all operational purification, repetition, moment, and sharpness arguments; the independent memory theorem with an explicit finite pinching defect; both CEMI consequences; the complete constructive type proof with a bounded total relative-entropy remainder; the full separable Werner curve; and separate appendices for real inputs, second-order testing, and conjugate pairs. The human byline is Willy Nilsson, with the AI contribution statement on the first page.

The final build has no TeX warnings, unresolved references, overfull boxes, missing relative inputs, or empty pages. All pages were rendered and visually inspected; the byline, final citation changes, figure, and bibliography were checked again after the last edit. The source archive passes its integrity check. These are document and reproducibility checks, separate from mathematical validation.

The final bibliography also restores and verifies the original notes' Lami connection using the downloaded primary PDF: Ludovico Lami, *On PPT entanglement distillation*, arXiv:2610.12454v2, 3 December 2026. Its Theorem 3 and Section VII identify the same qutrit point p=25/27 where half the mutual information equals the regularized Rains expression, in a PPT-distillation analysis. The manuscript explicitly acknowledges this predecessor. The new separable-relative curve concerns a different comparison set and is not presented as the discovery of the number 25/27.

The remaining review boundary is unchanged: no theorem-breaking defect was found in the internal written-proof audit, but the main tensor theorem, memory theorem, and statistical construction have not been independently reviewed by a human or fully checked in Lean. The appended second-order argument is labeled as an extension and its dependence on the constructive likelihood bound is proved explicitly.
