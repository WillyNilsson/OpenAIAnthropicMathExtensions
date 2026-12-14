# Next target for Lean specialist II

## Priority: construct the universal covariance

The next complete mathematical target should be the universal-covariance lemma in `notes/repetition.tex`, including its square-root mixture bound. The present matrix modules now support the polar restriction, actual disjoint-block contraction, marginal perturbation, and weighted Gram estimates. They do not yet supply the covariance to which those estimates must be applied.

This target has a concrete finite-dimensional statement and directly supplies the polynomial cost that makes the final tensor-power argument work. It also reuses the established matrix order, square-root, inverse, Kronecker, and finite-mixture infrastructure. The common-subset selection lemma is equally necessary, but it additionally needs finite hypergraph Ramsey theory, informationally complete measurements, conditional states, and a trace-norm reconstruction estimate. A search of the pinned mathlib source found no ready-made interface covering those steps.

### Required actual objects and conclusion

For `d,k ≥ 1`, let `W = Fin k → Fin d` and let `sigmaPow σ` be the literal matrix on `W` whose entry at `(a,b)` is `∏ j, σ (a j) (b j)`. This can use `RepetitionPolar.productMatrix`; the factors are constant in `j`.

Construct a matrix `D : Matrix W W ℂ` and prove all of the following from the construction:

1. `D.PosDef`, `Dᵀ = D`, and `D.trace = 1`.
2. Every positive one-site matrix `σ` with `σ.trace = 1` satisfies `sigmaPow σ ≤ C • D`.
3. `D` commutes with every such `sigmaPow σ`.
4. There is an actual finite probability ensemble `(p_z, σ_z)` of one-site density matrices with `D = ∑ z, p_z • sigmaPow σ_z`.
5. The same ensemble satisfies `CFC.sqrt D ≤ sqrt(C) • ∑ z, p_z • sigmaPow (CFC.sqrt σ_z)`.

The paper uses `C = choose(k+d²−1,d²−1)`. A rigorously established larger polynomial, for example `(k+1)^(d²)`, is sufficient for the central multiplicativity theorem. Proving a polynomial upper bound on the symmetric subspace dimension may be easier than first proving its exact binomial formula. Any change in the finite constant should remain explicit in the manuscript and registry.

The proposed finite-ensemble formulation is an alternative formalization interface, not a proved result in this checkpoint. It can replace the Haar integral in subsequent finite estimates once its existence and exact barycenter identity are proved. Assuming that identity would leave the main covariance construction unresolved.

### Suggested construction

Construct the symmetric projector on `(ℂ^d ⊗ ℂ^d)^{⊗k}` by averaging the actual permutation matrices. Prove positivity, idempotence, containment of every pure tensor `u^{⊗k}`, and a polynomial rank bound. Partially trace its normalized matrix over the purifying halves to obtain `D`.

The missing representation step is that this normalized symmetric projector is a convex mixture of projectors on vectors `u^{⊗k}`. A fully proved Haar moment identity followed by finite-dimensional convexity is one route. An exact finite moment ensemble is another. Either route must produce the actual density matrices and weights.

Commutation then comes from the permutation formula. The square-root comparison must be proved for the commuting positive matrices and composed with the actual ensemble identity. The algebraic whitening and two-factor domination results already available are downstream tools; they do not prove this representation step.

## Exact interfaces now available

- `RepetitionPolar.positiveLocalNorm_eq_complexLocalNorm` identifies the actual positive and unrestricted complex local suprema for arbitrary finite, possibly unequal laboratories.
- `RepetitionPolar.trace_productMatrix_le` bounds every unnormalized complex local contraction by that actual norm times the product of local Hilbert--Schmidt norms. Zero local matrices are covered.
- `RepetitionContraction.disjoint_gram_trace` gives the exact complex index contraction using actual block and complement purifications.
- `RepetitionMarginal.hsSq_disjoint_contract_le` propagates a trace-norm approximation of the actual selected marginal to the squared norm of the contracted matrix.
- `RepetitionGram.averaged_gram_bound` supplies the exact finite diagonal/off-diagonal averaging factors with an actual positive definite weight and its inverse.
- `RepetitionCovariance.inverseSqrt_density_normalization` proves the normalization for the actual inverse square root of a supplied real symmetric positive definite density matrix.
- `RepetitionFinite.offDiagonal_residual_bound` composes those ingredients for arbitrary laboratories: actual local finite mixtures and trace-norm errors imply the residual trace bound with factor `b(Ω) * ∏ l, sqrt(C_l² + η*hsSq(J_l))`.
- `RepetitionFinite.diagonal_residual_bound` gives the companion diagonal residual norm estimate; the actual insertion identity contributes the separate purifier dimension.

All names above have namespace prefix `Extensions.`. Use the repository's exact verification record for their compiled source version. The current norm definitions are genuine finite suprema. Attainment is a remaining compactness lemma, but the main proof can avoid it: establish the finite estimate for every normalized local test using a uniform selection threshold, then take the supremum. Strict positivity of `b(Ω)` for nonzero positive `Ω` is still needed for the logarithmic argument.

## Following target: uniform common-subset selection

The required theorem has the quantifier order

`fixed local dimensions, r ≥ 2, η > 0 → ∃ N → ∀ n ≥ N → ∀ input states → ∃ one common increasing r-site selection`.

Each selected marginal must be within trace norm `η` of an actual finite probability mixture of identical one-site tensor powers. The mixture may depend on the laboratory, while the selected positions must be common to all laboratories. The input states need no permutation symmetry. In the application their one-site dimensions are the squared local physical dimensions.

Preserve the proof's parameter order: choose the empirical block length, then the net accuracy, then invoke a uniform finite Ramsey threshold. Formalize the informationally complete measurement and its reconstruction norm; the reconstruction must preserve a genuine conditional one-site density for the candidate mixture. The transition from the selected paired-site marginal to the retained row/column coordinates also needs trace-norm contraction under the actual partial trace.

After both constructions, the remaining composition includes regrouping tensor powers, constructing all `V_S`, proving their common image, the finite recurrence, the ordered limits, and the mixed-input tensor step. `RepetitionBridge.supermultiplicative_rigidity` already proves the final scalar implication once its actual asymptotic premise has been supplied.

### A possible shorter mixed-input proof

For at least two laboratories, embed `Ω` and `Ψ` into the all-left and all-right sectors of the local spaces `H_l ⊕ K_l`. The resulting positive direct sum should satisfy `b(Ω ⊕ Ψ) = max(b(Ω),b(Ψ))`. The diagonal blocks of every local test have Hilbert--Schmidt norms `a_l,b_l` with `a_l²+b_l² ≤ 1`. Cauchy--Schwarz on two laboratories, followed by the remaining factors being at most one, gives `∏ a_l + ∏ b_l ≤ 1`.

Normalize the two nonzero norms to one. The mixed tensor is a local-sector compression of `(Ω ⊕ Ψ)^{⊗2}`. Identical-square multiplicativity then bounds its norm by one; product tests give the reverse inequality. The one-laboratory case is ordinary Hilbert--Schmidt Kronecker multiplicativity, and zero inputs are separate.

This written alternative received an independent internal AI algebra check in this work session. It still needs formal direct-sum, local-isometry, and normalization lemmas. It could avoid the manuscript's Schmidt-decomposition inequality and the construction of real Hermitian operator bases. It is not a substitute for the identical-power theorem.

## Implementation trap

The pinned mathlib `PiTensorProduct.injectiveSeminorm` is deprecated because its previous definition was extensionally the projective seminorm. The local variational norm in `RepetitionPolar` was defined directly to avoid this mismatch. Keep its explicit complex matrix domain and Hilbert--Schmidt normalization.

This is a technical continuation plan and internal AI assessment. The full positive-operator tensor theorem and the parallel-repetition law remain unclosed at this checkpoint.
