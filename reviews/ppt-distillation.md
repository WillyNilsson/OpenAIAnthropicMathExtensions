# General PPT distillation: internal review record

14 December 2026. ChatGPT/Codex review under Willy Nilsson's direction.

## Decision and status

The paper assembles one complete proposed written proof of a matrix-envelope characterization, fidelity exponent, probability booster and computability result. None of those central asymptotic claims is presented as an end-to-end Lean theorem. The finite Rains foundation is now fully formalized as an attained optimum over actual completely PPT-preserving CPTP channels. The earlier [focused analytic audit](../research/quantum-publication/reviews/General_Computability_Audit.md) and the [new adversarial analytic audit](../research/quantum-completion/analytic-audit.md) found no definite logical gap or counterexample in their checks. These are internal AI assessments; the manuscript still needs specialist assessment at its full analytic scope.

## Finite operational theorem

The formal statement covers arbitrary independent finite input laboratories A,B, every positive trace-one input, and the rank-M Bell target on M×M. Complete positivity means the actual map amplified on every finite ancillary space; trace preservation holds on all matrices, and the actual partial-transpose conjugate is completely positive. The constructive channel has overlap Tr(T rho), while the converse derives the signed test constraints through the actual trace-dual map. Compactness proves both optima are attained.

For M≥2, all attainable test values agree with all attainable channel overlaps. At M=1 only the equality of maxima, both one, is asserted. Extending the value-by-value equivalence to M=1 would be false because the zero test is feasible. The objective is squared pure-target fidelity. The [finite handoff](../research/quantum-completion/ppt-distillation-finite-handoff.md), [Rains semantic review](../research/quantum-completion/rains-semantic-review.md) and [complementary semantic review](../research/quantum-completion/ppt-semantic-review.md) identify these boundaries and exact source hashes. This formalizes an established result of Rains; it is not a new asymptotic theorem.

## What the proof needs

The envelope is defined on all complex matrices, not just Hermitian matrices. Its positive-corner constraint carries operator-positivity information. The inverse argument separately establishes smooth strict approximation, a weighted d-bar solution and positivity of the coefficient operator by a Gaussian integral. Pointwise positivity on density matrices does not replace the last step.

The probability booster accounts for the complete partial-transpose norm cost of smoothing and localization. Rank-deficient inputs and padding to all sufficiently large lengths are explicit. The computability conclusion assumes fixed finite dimensions, a density-matrix promise and certified algorithms for approximating its entries. Dovetailing may terminate without any practical or dimension-uniform runtime estimate.

## External theorems and novelty

The finite PPT test program is due to [Rains](https://arxiv.org/abs/quant-ph/0008047v2). [Lami, version 2](https://arxiv.org/abs/2610.12454v2), supplies the measured regularized characterization and lower approximations and states the general computability question. The proposed addition is the complete effective upper family and its inverse/boost proof.

The weighted solution estimate is [Hörmander's Theorem 4.4.2](https://www.math.ens.psl.eu/~benoist/refs/Hormander.pdf#page=103), with its applied hypotheses stated in the paper. The optional alternate positivity proof uses the precise Catlin–D'Angelo theorem as stated by [Varolin](https://arxiv.org/abs/math/0504229) and discussed by [Tan–To](https://arxiv.org/abs/1607.06989). The public edition links the original Catlin–D'Angelo DOI and uses its published title, *An Isometric Imbedding Theorem for Holomorphic Bundles*, [Math. Res. Lett. 6, 43–60 (1999)](https://doi.org/10.4310/mrl.1999.v6.n1.a4).

The use of these external theorems does not make the new matrix inverse or boost argument an imported established result. The paper's own proofs carry that burden. No claim is made for general LOCC distillation, general PPT formation or unassisted quantum-channel capacity.

## Public integration changes and provenance

The previously assembled manuscript is preserved in the [pre-integration archive](../research/quantum-publication/PROVENANCE.json). The present update adds the finite operational proof and its generated evidence appendix, precise input/target dimensions, and explicit finite-versus-asymptotic verification status. All central analytic claims remain in the formalization queue.

The new analytic audit includes exact full Schur-sector spectra for positive qubit operators whose scalar maximum is one while the physical norm grows polynomially. Its negative control Tr(Z²) has a negative physical sector at every positive power, demonstrating why strictness and the order of limits cannot be omitted. Perturbed examples have exact eventual-positivity certificates, and the smoothing tests retain all physical sectors. These diagnostics challenge specific failure modes; they do not prove the arbitrary matrix-envelope theorem.

The next substantive review should focus on the uniform operator positivity estimate and the operational boost, including the order of smoothing, localization and large-block limits. Neither successful finite diagnostics nor a kernel replay of other modules settles those questions.
