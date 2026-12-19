import Extensions.RepetitionPOVM
import Extensions.RepetitionRate

/-!
# Physical closure of grouped separable states

Local coordinate changes and independent blocks are implemented as actual
matrix maps. Their preservation of the convex hull of normalized complex
product vectors is proved here and used for repeated record distributions.
-/

noncomputable section

namespace Extensions.RepetitionPOVMState

open Matrix Finset RepetitionGram RepetitionMarginal RepetitionOperational
open RepetitionTensorPower RepetitionRate
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {L : Type} [Fintype L] [DecidableEq L]
  {H G : L → Type} [∀ l, Fintype (H l)] [∀ l, Fintype (G l)]

/-- Reindex every complete local register as a real-linear matrix map. -/
def reindexLinear (e : ∀ l, G l ≃ H l) :
    Matrix (∀ l, H l) (∀ l, H l) ℂ →ₗ[ℝ] Matrix (∀ l, G l) (∀ l, G l) ℂ where
  toFun ρ := ρ.submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq L] in
/-- Local coordinate changes preserve actual grouped separable states. -/
theorem reindex_mem (e : ∀ l, G l ≃ H l)
    {ρ : Matrix (∀ l, H l) (∀ l, H l) ℂ} (hρ : ρ ∈ separableStates) :
    ρ.submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e) ∈ separableStates := by
  apply (convexHull_min
    (t := {ρ | reindexLinear e ρ ∈ separableStates}) ?_
    ((convex_convexHull ℝ _).linear_preimage (reindexLinear e))) hρ
  rintro σ ⟨x, hx, rfl⟩
  apply subset_convexHull ℝ productPureStates
  refine ⟨fun l a => x l (e l a), ?_, ?_⟩
  · intro l
    exact ((e l).sum_comp (fun a => ‖x l a‖ ^ 2)).trans (hx l)
  · rfl

/-- Tensoring with a fixed first block is real linear in the second block. -/
def tensorLeftLinear (ρ : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    Matrix (∀ l, G l) (∀ l, G l) ℂ →ₗ[ℝ]
      Matrix (∀ l, H l × G l) (∀ l, H l × G l) ℂ where
  toFun σ := localTensor ρ σ
  map_add' σ τ := by
    ext a b
    simp [localTensor, mul_add]
  map_smul' c σ := by
    ext a b
    simp [localTensor, Complex.real_smul]
    ring

/-- Tensoring with a fixed second block is real linear in the first block. -/
def tensorRightLinear (σ : Matrix (∀ l, G l) (∀ l, G l) ℂ) :
    Matrix (∀ l, H l) (∀ l, H l) ℂ →ₗ[ℝ]
      Matrix (∀ l, H l × G l) (∀ l, H l × G l) ℂ where
  toFun ρ := localTensor ρ σ
  map_add' ρ τ := by
    ext a b
    simp [localTensor, add_mul]
  map_smul' c ρ := by
    ext a b
    simp [localTensor, Complex.real_smul]
    ring

omit [DecidableEq L] [∀ l, Fintype (H l)] [∀ l, Fintype (G l)] in
/-- The literal tensor of pure product densities is the density of the
tensor-product local vectors. -/
theorem localTensor_rankOne (x : ∀ l, H l → ℂ) (y : ∀ l, G l → ℂ) :
    localTensor (rankOne (productVector x)) (rankOne (productVector y)) =
      rankOne (productVector (fun l a => x l a.1 * y l a.2)) := by
  ext a b
  simp only [localTensor, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    pairEquiv, rankOne, Matrix.vecMulVec_apply, productVector, Pi.star_apply,
    star_mul, Finset.prod_mul_distrib]
  change ((∏ l, x l (a l).1) * star (∏ l, x l (b l).1)) *
      ((∏ l, y l (a l).2) * star (∏ l, y l (b l).2)) =
    ((∏ l, x l (a l).1) * (∏ l, y l (a l).2)) *
      (star (∏ l, y l (b l).2) * star (∏ l, x l (b l).1))
  ring

omit [DecidableEq L] in
/-- Independent pure product states stay pure product states under grouping. -/
theorem pure_localTensor_mem {ρ : Matrix (∀ l, H l) (∀ l, H l) ℂ}
    {σ : Matrix (∀ l, G l) (∀ l, G l) ℂ}
    (hρ : ρ ∈ productPureStates) (hσ : σ ∈ productPureStates) :
    localTensor ρ σ ∈ productPureStates := by
  obtain ⟨x, hx, rfl⟩ := hρ
  obtain ⟨y, hy, rfl⟩ := hσ
  refine ⟨fun l a => x l a.1 * y l a.2, ?_, ?_⟩
  · intro l
    rw [vecSq_tensorVector, hx, hy, mul_one]
  · exact (localTensor_rankOne x y).symm

omit [DecidableEq L] in
/-- Arbitrary finite separable mixtures stay separable under independent
physical block preparation. -/
theorem localTensor_mem {ρ : Matrix (∀ l, H l) (∀ l, H l) ℂ}
    {σ : Matrix (∀ l, G l) (∀ l, G l) ℂ}
    (hρ : ρ ∈ separableStates) (hσ : σ ∈ separableStates) :
    localTensor ρ σ ∈ separableStates := by
  have hpure (R : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hR : R ∈ productPureStates) :
      localTensor R σ ∈ separableStates := by
    apply (convexHull_min
      (t := {S | tensorLeftLinear R S ∈ separableStates}) ?_
      ((convex_convexHull ℝ _).linear_preimage (tensorLeftLinear R))) hσ
    intro S hS
    exact subset_convexHull ℝ _ (pure_localTensor_mem hR hS)
  apply (convexHull_min
    (t := {R | tensorRightLinear σ R ∈ separableStates}) ?_
    ((convex_convexHull ℝ _).linear_preimage (tensorRightLinear σ))) hρ
  exact hpure

/-- The trace pairing of actual tensor blocks factors. Hermiticity of the first
pair makes its trace real; no artificial independence assumption is supplied. -/
theorem rt_localTensor_mul (ρ A : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (σ B : Matrix (∀ l, G l) (∀ l, G l) ℂ)
    (hρ : ρ.IsHermitian) (hA : A.IsHermitian) :
    Third.rt (localTensor ρ σ * localTensor A B) =
      Third.rt (ρ * A) * Third.rt (σ * B) := by
  rw [localTensor, localTensor, Matrix.submatrix_mul_equiv, rt_submatrix_equiv,
    ← Matrix.mul_kronecker_mul]
  simp only [Third.rt, Matrix.trace_kronecker, Complex.mul_re,
    trace_mul_im_eq_zero ρ A hρ hA, zero_mul, sub_zero]

end Extensions.RepetitionPOVMState
