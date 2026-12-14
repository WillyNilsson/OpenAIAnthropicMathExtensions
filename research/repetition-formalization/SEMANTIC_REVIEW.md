# Finite repetition interfaces: semantic review

## Evidence category and scope

This is an internal AI source and theorem-type review for Lean specialist II, carried out under Willy Nilsson's direction. The reviewer implemented `RepetitionPolar` and independently inspected the other modules listed below. The polar module therefore receives an implementation self-review here; the contraction, Gram, covariance, marginal and composed finite statements receive a separate AI semantic review. Compilation and axiom auditing are separate evidence and should be read with the exact source version recorded by the integration owner.

The review checks whether the formal statements describe the matrices, complex conjugations, dimensions, normalizations and error scales used in the written argument. It does not certify the full positive-operator tensor theorem or establish scientific priority.

## Findings

| Module | Actual content checked | Remaining mathematical input |
|---|---|---|
| `RepetitionPolar` | Arbitrary complex finite matrices; actual absolute values; arbitrary finite dependent local alphabets; genuine bounded local-score suprema; equality of positive and unrestricted complex local norms; unnormalized contraction against the norm itself. | Tensor-power and laboratory-regrouping construction; multiplicativity. |
| `RepetitionContraction` | Actual insertion maps and block/complement purifications; disjoint and diagonal contractions with the stated physical index order; the two-block common purification image; arbitrary-laboratory local factorization. | Instantiation at all selected blocks of the tensor-power local test and composition with the global weighted maps. |
| `RepetitionGram` | Squared Euclidean vector norms; actual positive definite weight and its inverse; exact weighted average and diagonal/off-diagonal coefficients. | The shared-image construction and the specific bounds on the displayed Gram entries. |
| `RepetitionCovariance` | Actual inverse square root, whitening, real symmetry and vector normalization; positive Kronecker monotonicity and finite-mixture domination. | Construction of a universal covariance and its polynomial cost; its mixture representation and square-root prefactor bound. |
| `RepetitionMarginal` | The actual reduced matrix of a reshaped vector; exact contraction/rank-one expectation; actual trace norm `Tr(sqrt(E†E))`; perturbation and diagonal contraction estimates. | Existence of the selected approximation and the states in its mixture. |
| `RepetitionFinite` | Composed residual estimates for arbitrarily many, unequal laboratories, with actual norm values, covariances, finite mixtures and trace-norm errors. | Existence of the common selection and universal covariance, then the global recurrence and limits. |

### Complex indices and vectorization

The disjoint contraction retains the manuscript's factors `J_(b',a)`, `(T*T†)_(a',b)` and `(U*U†)_(u',u)`. The residual score has the intended orientation. Replacing it by a transposed or conjugated physical score would change the statement; the reviewed formulas do not make that replacement.

The selected-coordinate marginal uses `weightVector J = conj(Matrix.vec J)`, which is the vector whose conjugate coefficients contract against `J_(b',a)`. The covariance identity initially uses `Matrix.vec J`. Their composition must establish entrywise reality of the actual inverse square root from its Hermitian and symmetric properties. The final marginal/covariance bridge discharges this normalization from the actual covariance data.

### Norms and support

`hsSq` is the squared Frobenius/Hilbert--Schmidt norm; `vecSq` is the squared Euclidean vector norm. Neither uses the default supremum norm on a function type. The local matrix tests are complex and may contain arbitrary correlations within a laboratory. Zero local matrices and zero-dimensional alphabets are covered in the unnormalized norm bound.

The positive and complex local norms are suprema of explicitly defined matrix-test score sets, with zero inserted as a declared degenerate convention. For nonempty local alphabets, the positive norm is proved equal to the supremum of the unaugmented test set. Optimizer attainment is not included in this checkpoint and is not needed if the subsequent finite estimate is proved uniformly for every local test before taking a supremum.

### Covariance, diagonal terms and error scale

The whitening identity uses `J = (sqrt D)⁻¹` constructed from a positive definite `D`. With `Dᵀ = D` and `Tr D = 1`, its covariance quadratic form is exactly one. Finite mixtures preserve the square `C²` of the domination cost. These conclusions use actual matrices, rather than a scalar normalization supplied under a theorem-like name.

The diagonal contraction norm is bounded by the product of the actual Hilbert--Schmidt norms. The diagonal insertion trace contributes the separate purifier dimension; its parameter is the dimension of the already-grouped block purifier. Identifying that dimension with a one-site dimension raised to the block length remains part of the tensor-power instantiation.

For off-diagonal terms, the squared contraction error is `η * hsSq(J)`. In `RepetitionFinite.offDiagonal_residual_bound` it enters through `sqrt(C² + η*hsSq(J))` and remains multiplied by the norm of the residual score. The result therefore does not compare a fixed additive error with an exponentially small acceptance probability.

The Gram estimate has the exact coefficients `(1−1/L)` and `1/L`. Its cross-term assumptions concern real parts of actual traces; the composed absolute-value estimates supply valid upper bounds for those real parts.

## Coverage decision

No definite semantic defect was found in the reviewed finite matrix statements. Their displayed hypotheses retain the unresolved existence problems. The general positive-operator multiplicativity theorem, unrestricted parallel repetition, entropy limits, memory theorem and Werner relative-entropy formula remain outside this checkpoint's formal coverage.

The most useful next complete target is the universal covariance construction, including its square-root mixture bound. [NEXT_TARGET.md](NEXT_TARGET.md) records the required objects, the uniform selection quantifiers, and an independently AI-checked written direct-sum alternative for the eventual mixed-input step.

## Reviewed source identity

The final read-only inspection was completed on 14 December 2026 after the source owners froze the modules. These SHA-256 values identify the reviewed bytes. A later source change requires checking the affected review statements again.

| Source | SHA-256 |
|---|---|
| `Extensions/RepetitionPolar.lean` | `938a0381956f88711d423c134bb08e1b51d7d77f20ea3021222fea0c34f275b8` |
| `Extensions/RepetitionContraction.lean` | `39dc92c4d8b7158e955d7f6799ff6353323d00ead735bf0b902bb2710a567d10` |
| `Extensions/RepetitionGram.lean` | `a1e4d04ea62a7076fc75976a3ab0b6657554109fce59216e40fb9c4f50aa182c` |
| `Extensions/RepetitionCovariance.lean` | `23d229ce1f0d0cd684e82d45e337eb483c40fd05e389ba8fc31f976d6fbe7feb` |
| `Extensions/RepetitionMarginal.lean` | `7f263508bdc390198deeac05ba62396969fde1bd0e927d0b412d9666e6c93db8` |
| `Extensions/RepetitionFinite.lean` | `8ca0c7c60ee41d4b49eb982e358737ca10e5771fe0883302d4640114b27b242f` |
