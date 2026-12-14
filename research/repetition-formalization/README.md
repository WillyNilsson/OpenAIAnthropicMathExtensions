# OAME-014: positive tensor norm formalization

Research Formalization Specialist II is working on the central theorem of *Two Tests at a Time*. This packet supplies actual finite complex-matrix foundations. **The general tensor multiplicativity theorem and its parallel-repetition consequence are not yet formalized.** The manuscript and the central claim registry retain their existing status.

The work starts from main commit `aa8d588612f2f24338605ac7244ff4e3065bc9f3`, particularly Section 2 of `notes/repetition.tex`. It has its own branch and PR20. The four-laboratory theorem remains with specialist I in PR14/PR19; the supervisor controls integration and external publication.

## What the proof statements establish

| Source module | Actual result | Manuscript connection |
| --- | --- | --- |
| `Extensions/RepetitionPolar.lean` | The complex polar trace inequality for arbitrary finite matrices, including singular matrices; arbitrary-laboratory product identities; equality of the genuine positive and complex local suprema; unnormalized complex contraction bound using that norm. | Definition of b and equation `tn:polar`. |
| `Extensions/RepetitionGram.lean` | The weighted Hilbert–Schmidt estimate for an actual positive-definite weight and its inverse; actual finite-family averaging; exact diagonal/off-diagonal coefficients. | Equation `tn:gram` and finite averaging. |
| `Extensions/RepetitionContraction.lean` | Explicit left/right purification insertions, the common vector, disjoint-block contraction with the correct complex indices, weighted diagonal partial trace, and factorization over laboratories. | Equations `tn:cross` and the diagonal contraction. |
| `Extensions/RepetitionCovariance.lean` | Kronecker and finite-mixture domination; actual inverse-square-root whitening; exact vector normalization for a real symmetric positive-definite trace-one covariance. | The algebra supplying the squared covariance cost. |
| `Extensions/RepetitionMarginal.lean` | Actual selected-coordinate partial traces; squared contraction norms; trace-norm perturbation bound; inverse-square-root/finite-mixture specialization; diagonal Hilbert–Schmidt bound. | The local estimate underlying `tn:offdiagbound`. |
| `Extensions/RepetitionFinite.lean` | Composes the norm, contraction, covariance and error results for arbitrarily many laboratories with different local dimensions. | Residual off-diagonal and diagonal bounds used in the finite tensor estimate. |

Every local test matrix is a concrete finite complex matrix. Positivity, dimensions, vectorization conventions, trace norm, inverse weights, mixture coefficients and error assumptions appear in the theorem types. In the nonzero-dimensional manuscript setting, `positiveLocalNorm` is the supremum of exactly the stated positive Hilbert–Schmidt unit tests. The inserted-zero convention handles degenerate dimensions separately. The imported deprecated `injectiveSeminorm` is not used.

The composed off-diagonal theorem bounds the residual trace by

\[
 b(\Omega_{\mathrm{res}})\prod_i\sqrt{C_i^2+\eta\lVert D_i^{-1/2}\rVert_2^2}.
\]

Its hypotheses are actual one-block covariance domination and actual trace-norm closeness of the selected marginal to a finite mixture. The squared covariance cost, inverse-square-root normalization and local contraction norm bound are proved internally. In particular, the approximation error is propagated through the local contractions before multiplication by the remaining-score norm.

## What remains

The common selection and the universal covariance must still be constructed. A checked inequality conditional on those explicit objects does not establish that they exist uniformly for the tensor powers in the paper.

The principal remaining work is the uniform finite-Ramsey/tomographic selection lemma, the universal real symmetric covariance and its polynomial cost plus square-root comparison, their application to arbitrary selected blocks of every tensor power, and the final finite-power and mixed-input deductions. The physical purification/separable-support bridge and the parallel-repetition law remain separate. The memory, type/entropy and Werner-relative-entropy claims are unchanged.

[NEXT_TARGET.md](NEXT_TARGET.md) gives the concrete continuation contract and two independently checked written proof simplifications. [DEPENDENCY_AUDIT.md](DEPENDENCY_AUDIT.md) records the source-specific mathematical audit. [SEMANTIC_REVIEW.md](SEMANTIC_REVIEW.md) compares the new interfaces with the manuscript and their actual hypotheses. These are AI reviews, not human expert review.

## Reproduction and trust boundary

The pinned environment is Lean `4.33.1` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, with all transitive package revisions taken from `lake-manifest.json`.

From the repository root, after obtaining the locked dependency cache:

```sh
python3 research/repetition-formalization/verify.py --output build/repetition-verified
python3 research/repetition-formalization/seal.py --verification build/repetition-verified
```

The verifier copies all local root modules and these modules into a fresh source directory, builds the combined root from source, audits every local declaration including private/generated declarations and recursive axiom dependencies, and runs `leanchecker --fresh` on their combined import. It accepts only `propext`, `Classical.choice` and `Quot.sound` as recursive axioms.

Locked compiled external dependencies are reused. The fresh replay checks proof declarations in the combined import closure through the Lean kernel, starting from an empty environment. LeanChecker intentionally skips unsafe and partial implementation constants. This is a separate kernel process, not an independently implemented verifier; external dependency sources are not all recompiled, and cached external objects are not authenticated against those source revisions. The six scientific modules are imported by `Extensions.lean`, so the default build and theorem census include them. The executable auditor is `tools/RepetitionAudit.lean`; it imports the complete root and runs separately from the proof modules. The verifier builds and freshly replays `Extensions` and hashes the auditor as an additional input.

The original checkpoint below used a separate `Extensions/RepetitionAudit.lean` union, before default-root integration. Its source, logs and receipts remain historical evidence for that exact checkpoint. The integrated tree needs a new complete root gate and regenerated claim, theorem and working-release metadata; the old successful component gate alone does not establish that this integration passes.

The supplemental seal rechecks the original and compiled source copies, all dependency revisions and tracked-source cleanliness, verification log hashes, and exact theorem names, statements and axioms against `claims.json`. It writes a separate `seal.json` without changing the original verification receipt. Source binding to the public commit is recorded separately using the observed GitHub tree and all input blob identifiers.

## Verified checkpoint

The exact proof sources at commit `74e818eebaff252e0b3a43f116f5782aa0da1e73` passed the clean build, recursive axiom audit and fresh kernel replay on 14 December 2026. The post-run seal passed as well. The combined audit inspected 4,125 local declarations and reported 1,070 public theorems, including **106 new theorem statements** in this packet. All 108 proof/configuration inputs match the published source tree. The existing repository suite passed all 153 tests; those tests are tooling checks, separate from the proof checks.

[verification/](verification/README.md) contains the original receipt, source binding, seal, exact compiled theorem statements and complete logs. The fresh replay took 845.793 seconds, after a 222.870-second clean build and an 11.139-second declaration audit. The original source commit also passed both dedicated hosted runs: [pull-request run](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49336617593) and [branch run](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49336603354). The workflow now includes the supplemental seal as an additional step; those original hosted runs predate that addition.

These are verification results for the recorded component theorem types. They do not establish the full tensor theorem, novelty, human expert review or external publication readiness. [HANDOFF.md](HANDOFF.md) records the exact continuation state and ownership.

## Credit

Willy Nilsson directed and orchestrated the research. ChatGPT performed the mathematical analysis, proof development, Lean implementation, technical verification and independent AI review described in this packet. External scientific publication remains the supervisor's responsibility.
