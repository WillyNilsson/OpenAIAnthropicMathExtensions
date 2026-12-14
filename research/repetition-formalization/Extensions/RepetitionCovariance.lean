import Extensions.RepetitionGram
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# The covariance normalization used in the repetition contraction

This module proves the actual vectorized inverse-square-root normalization
behind the polynomial domination cost. It does not construct the universal
covariance or prove its symmetric-projector/Haar representation.
-/

noncomputable section
namespace Extensions.RepetitionCovariance

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I K : Type} [Fintype I] [Fintype K]

/-- Column-vectorization conventions, including the necessary transpose. -/
theorem qform_kronecker_vec (P : Matrix I I ℂ) (Q : Matrix K K ℂ)
    (X : Matrix I K ℂ) :
    RepetitionGram.qform (Q ⊗ₖ P) (Matrix.vec X) =
      Third.rt (Xᴴ * P * X * Qᵀ) := by
  rw [RepetitionGram.qform, Matrix.kronecker_mulVec_vec, Matrix.star_vec_dotProduct_vec]
  simp only [Third.rt, Matrix.mul_assoc]

/-- Positive Kronecker factors preserve the Loewner order. -/
theorem kronecker_mono {A B : Matrix I I ℂ} {P Q : Matrix K K ℂ}
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hAB : A ≤ B) (hPQ : P ≤ Q) :
    A ⊗ₖ P ≤ B ⊗ₖ Q := by
  have hleft := (Matrix.le_iff.mp hAB).kronecker hQ.posSemidef
  have hright := hA.posSemidef.kronecker (Matrix.le_iff.mp hPQ)
  have hsum := hleft.add hright
  apply Matrix.le_iff.mpr
  convert hsum using 1
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply]
  ring

/-- Two dominated local states incur exactly the square of the covariance cost. -/
theorem product_domination (D A B : Matrix I I ℂ) (C : ℝ)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hAD : A ≤ C • D) (hBD : B ≤ C • D) :
    A ⊗ₖ B ≤ (C ^ 2) • (D ⊗ₖ D) := by
  have h := kronecker_mono hA (hD.posSemidef.smul hC).nonneg hAD hBD
  simpa only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, pow_two] using h

/-- A finite mixture retains the same covariance domination constant. -/
theorem mixture_domination {F : Type} [Fintype F]
    (p : F → ℝ) (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1)
    (D : Matrix I I ℂ) (A B : F → Matrix I I ℂ) (C : ℝ)
    (hD : 0 ≤ D) (hA : ∀ s, 0 ≤ A s) (hC : 0 ≤ C)
    (hAD : ∀ s, A s ≤ C • D) (hBD : ∀ s, B s ≤ C • D) :
    (∑ s, p s • (A s ⊗ₖ B s)) ≤ (C ^ 2) • (D ⊗ₖ D) := by
  have ht (s : F) : p s • (A s ⊗ₖ B s) ≤ p s • ((C ^ 2) • (D ⊗ₖ D)) := by
    have h := (Matrix.le_iff.mp (product_domination D (A s) (B s) C hD (hA s)
      hC (hAD s) (hBD s))).smul (hp s)
    exact Matrix.le_iff.mpr (by simpa only [smul_sub] using h)
  calc
    _ ≤ ∑ s, p s • ((C ^ 2) • (D ⊗ₖ D)) := Finset.sum_le_sum fun s _ => ht s
    _ = _ := by rw [← Finset.sum_smul, hsum, one_smul]

variable [DecidableEq I]

private theorem sqrt_det_unit (D : Matrix I I ℂ) (hD : D.PosDef) :
    IsUnit (CFC.sqrt D).det := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have he := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg)
  rw [Matrix.det_mul, hz, zero_mul] at he
  exact (Matrix.isUnit_iff_isUnit_det D |>.mp hD.isUnit).ne_zero he.symm

/-- The inverse square root is derived from the given covariance. -/
def inverseSqrt (D : Matrix I I ℂ) : Matrix I I ℂ := (CFC.sqrt D)⁻¹

theorem inverseSqrt_hermitian (D : Matrix I I ℂ) : (inverseSqrt D).IsHermitian := by
  unfold inverseSqrt
  exact ((CFC.sqrt_nonneg D).posSemidef.isHermitian).inv

/-- Actual whitening identity; no whitening equation is supplied as a premise. -/
theorem inverseSqrt_whitens (D : Matrix I I ℂ) (hD : D.PosDef) :
    inverseSqrt D * D * inverseSqrt D = 1 := by
  have hd := sqrt_det_unit D hD
  have hs := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  unfold inverseSqrt
  calc
    (CFC.sqrt D)⁻¹ * D * (CFC.sqrt D)⁻¹ =
        (CFC.sqrt D)⁻¹ * (CFC.sqrt D * CFC.sqrt D) * (CFC.sqrt D)⁻¹ := by
      rw [hs]
    _ =
        ((CFC.sqrt D)⁻¹ * CFC.sqrt D) * (CFC.sqrt D * (CFC.sqrt D)⁻¹) := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hd, Matrix.mul_nonsing_inv _ hd, one_mul]

/-- A real symmetric covariance has a symmetric inverse square root. -/
theorem inverseSqrt_symmetric (D : Matrix I I ℂ) (hD : D.PosDef)
    (hDt : Dᵀ = D) : (inverseSqrt D)ᵀ = inverseSqrt D := by
  have hs : (CFC.sqrt D)ᵀ = CFC.sqrt D := by
    symm
    apply CFC.sqrt_unique _ ((CFC.sqrt_nonneg D).posSemidef.transpose.nonneg)
    rw [← Matrix.transpose_mul, CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg, hDt]
  simp only [inverseSqrt, Matrix.transpose_nonsing_inv, hs]

/-- The covariance vector has exactly the trace normalization, not a
dimension-dependent norm bound. -/
theorem inverseSqrt_vector_normalization (D : Matrix I I ℂ) (hD : D.PosDef)
    (hDt : Dᵀ = D) :
    RepetitionGram.qform (D ⊗ₖ D) (Matrix.vec (inverseSqrt D)) = Third.rt D := by
  rw [qform_kronecker_vec, (inverseSqrt_hermitian D).eq, hDt,
    inverseSqrt_whitens D hD, one_mul]

/-- Density normalization gives the constant one in `tn:offdiagbound`. -/
theorem inverseSqrt_density_normalization (D : Matrix I I ℂ) (hD : D.PosDef)
    (hDt : Dᵀ = D) (htrace : D.trace = 1) :
    RepetitionGram.qform (D ⊗ₖ D) (Matrix.vec (inverseSqrt D)) = 1 := by
  rw [inverseSqrt_vector_normalization D hD hDt, Third.rt, htrace]
  rfl

#print axioms inverseSqrt_whitens
#print axioms inverseSqrt_symmetric
#print axioms inverseSqrt_density_normalization
#print axioms mixture_domination

end Extensions.RepetitionCovariance
