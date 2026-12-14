import Extensions.RepetitionMarginal

/-!
# Composed finite residual estimates for positive tensor repetition

These theorems combine the actual complex injective norm, actual local
contractions, the selected-coordinate reduced matrices and trace-norm errors.
The off-diagonal error stays multiplied by the norm of the remaining score.
The existence of a common selection and the universal covariance/prefactor
construction are still needed for the general multiplicativity theorem.
-/

noncomputable section
namespace Extensions.RepetitionFinite

open Matrix
open RepetitionPolar RepetitionContraction RepetitionCovariance RepetitionMarginal
open scoped MatrixOrder ComplexOrder Kronecker

variable {L : Type} [Fintype L] [DecidableEq L]
  {I K F : L → Type}
  [∀ l, Fintype (I l)] [∀ l, DecidableEq (I l)]
  [∀ l, Fintype (K l)] [∀ l, DecidableEq (K l)]
  [∀ l, Fintype (F l)]

/-- The off-diagonal residual bound with actual finite mixtures. There is
no supplied norm bound on the contracted matrices or supplied normalization
of the inverse covariance: both are derived from the displayed hypotheses. -/
theorem offDiagonal_residual_bound
    (Ω : Matrix (∀ l, I l × K l) (∀ l, I l × K l) ℂ) (hΩ : 0 ≤ Ω)
    (D : ∀ l, Matrix (I l) (I l) ℂ)
    (hD : ∀ l, (D l).PosDef) (hDt : ∀ l, (D l)ᵀ = D l)
    (htrace : ∀ l, (D l).trace = 1)
    (X : ∀ l, Matrix (Physical (I l) (K l)) (Physical (I l) (K l)) ℂ)
    (p : ∀ l, F l → ℝ) (hp : ∀ l s, 0 ≤ p l s)
    (hsum : ∀ l, ∑ s, p l s = 1)
    (A B : ∀ l, F l → Matrix (I l) (I l) ℂ)
    (hA : ∀ l s, 0 ≤ A l s) (hB : ∀ l s, 0 ≤ B l s)
    (C : L → ℝ) (η : ℝ) (hC : ∀ l, 0 ≤ C l)
    (hAD : ∀ l s, A l s ≤ C l • D l) (hBD : ∀ l s, B l s ≤ C l • D l)
    (hη : ∀ l, traceNorm
      (marginal (crossView (X l)) - ∑ s, p l s • (A l s ⊗ₖ B l s)) ≤ η) :
    ‖(Ω * productMatrix (fun l => RepetitionContraction.contract (inverseSqrt (D l)) (X l))).trace‖ ≤
      positiveLocalNorm Ω * ∏ l, Real.sqrt
        (C l ^ 2 + η * hsSq (inverseSqrt (D l))) := by
  apply (trace_productMatrix_le Ω hΩ _).trans
  apply mul_le_mul_of_nonneg_left _ (positiveLocalNorm_nonneg Ω)
  apply Finset.prod_le_prod
  · intro l _; exact Real.sqrt_nonneg _
  · intro l _
    apply Real.sqrt_le_sqrt
    exact hsSq_disjoint_contract_mixture (D l) (hD l) (hDt l) (htrace l) (X l)
      (p l) (hp l) (hsum l) (A l) (B l) (hA l) (hB l) (C l) η (hC l)
      (hAD l) (hBD l) (hη l)

/-- The diagonal residual trace bound for actual Hilbert--Schmidt unit
local tests. The purification-dimension factor is supplied by the separate
actual diagonal insertion identity. -/
theorem diagonal_residual_bound
    (Ω : Matrix (∀ l, I l × K l) (∀ l, I l × K l) ℂ) (hΩ : 0 ≤ Ω)
    (J : ∀ l, Matrix (I l) (I l) ℂ)
    (X : ∀ l, Matrix (Physical (I l) (K l)) (Physical (I l) (K l)) ℂ)
    (hX : ∀ l, hsSq (X l) = 1) :
    ‖(Ω * productMatrix (fun l => diagonalContract (J l) (X l))).trace‖ ≤
      positiveLocalNorm Ω * ∏ l, Real.sqrt (hsSq (J l)) := by
  apply (trace_productMatrix_le Ω hΩ _).trans
  apply mul_le_mul_of_nonneg_left _ (positiveLocalNorm_nonneg Ω)
  apply Finset.prod_le_prod
  · intro l _; exact Real.sqrt_nonneg _
  · intro l _
    apply Real.sqrt_le_sqrt
    simpa only [hX, mul_one] using hsSq_diagonal_contract_le (J l) (X l)

#print axioms offDiagonal_residual_bound
#print axioms diagonal_residual_bound

end Extensions.RepetitionFinite
