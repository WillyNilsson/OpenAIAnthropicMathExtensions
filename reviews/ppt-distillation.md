# General PPT distillation: internal review record

14 December 2026. ChatGPT/Codex review under Willy Nilsson's direction.

## Decision and status

The paper assembles one complete proposed written proof of a matrix-envelope characterization, fidelity exponent, probability booster and computability result. None of those central analytic/operational claims is presented as an end-to-end Lean theorem. The [focused analytic audit](../research/quantum-publication/reviews/General_Computability_Audit.md) found no definite logical gap or counterexample in its checks. This is an internal AI assessment and the manuscript remains appropriate for specialist examination.

## What the proof needs

The envelope is defined on all complex matrices, not just Hermitian matrices. Its positive-corner constraint carries operator-positivity information. The inverse argument separately establishes smooth strict approximation, a weighted d-bar solution and positivity of the coefficient operator by a Gaussian integral. Pointwise positivity on density matrices does not replace the last step.

The probability booster accounts for the complete partial-transpose norm cost of smoothing and localization. Rank-deficient inputs and padding to all sufficiently large lengths are explicit. The computability conclusion assumes fixed finite dimensions, a density-matrix promise and certified algorithms for approximating its entries. Dovetailing may terminate without any practical or dimension-uniform runtime estimate.

## External theorems and novelty

The finite PPT test program is due to [Rains](https://arxiv.org/abs/quant-ph/0008047v2). [Lami, version 2](https://arxiv.org/abs/2610.12454v2), supplies the measured regularized characterization and lower approximations and states the general computability question. The proposed addition is the complete effective upper family and its inverse/boost proof.

The weighted solution estimate is [Hörmander's Theorem 4.4.2](https://www.math.ens.psl.eu/~benoist/refs/Hormander.pdf#page=103), with its applied hypotheses stated in the paper. The optional alternate positivity proof uses the precise Catlin–D'Angelo theorem as stated by [Varolin](https://arxiv.org/abs/math/0504229) and discussed by [Tan–To](https://arxiv.org/abs/1607.06989). The public edition links the original Catlin–D'Angelo DOI and uses its published title, *An Isometric Imbedding Theorem for Holomorphic Bundles*, [Math. Res. Lett. 6, 43–60 (1999)](https://doi.org/10.4310/mrl.1999.v6.n1.a4).

The use of these external theorems does not make the new matrix inverse or boost argument an imported established result. The paper's own proofs carry that burden. No claim is made for general LOCC distillation, general PPT formation or unassisted quantum-channel capacity.

## Public integration changes and provenance

The previously assembled manuscript is preserved in the [pre-integration archive](../research/quantum-publication/PROVENANCE.json). The public body now follows repository section numbering, linked citations, matching BibTeX metadata and generated evidence appendices. This changes presentation and evidence tracking, not the mathematical proof. All central claims remain in the formalization queue.

The next substantive review should focus on the uniform operator positivity estimate and the operational boost, including the order of smoothing, localization and large-block limits. Neither successful finite diagnostics nor a kernel replay of other modules settles those questions.
