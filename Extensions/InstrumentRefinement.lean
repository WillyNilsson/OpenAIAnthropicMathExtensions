import Extensions.HelperMeasurement

/-! Refining arbitrary finite matrix-valued helper Kraus outcomes by
measuring their output basis. The complete scalar instrument has the
same coarse terminal density after the helper output is discarded. -/
namespace Extensions.InstrumentRefinement
open Finset ComplexConjugate HelperMeasurement
open scoped Matrix ComplexOrder
noncomputable section

variable {E H Z A : Type*} [Fintype E] [DecidableEq E]
  [Fintype H] [Fintype Z] [Fintype A] [DecidableEq A]

def CompleteMatrix (K : Z → Matrix H E ℂ) : Prop :=
  (∑ z, (K z)ᴴ * K z) = 1

def refined (K : Z → Matrix H E ℂ) : Z × H → E → ℂ :=
  fun zh e => K zh.1 zh.2 e

omit [Fintype E] [Fintype A] [DecidableEq A] in
theorem refined_complete {K : Z → Matrix H E ℂ} (hk : CompleteMatrix K) :
    Complete (refined K) := by
  intro e f
  have h := congrFun (congrFun hk e) f
  simpa [refined,Fintype.sum_prod_type,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.one_apply] using h

def liftedMatrix (K : Z → Matrix H E ℂ) (z : Z) : Matrix (A × H) (A × E) ℂ :=
  fun a b => if a.1=b.1 then K z a.2 b.2 else 0

def postMatrix (K : Z → Matrix H E ℂ) (ρ : Matrix (A × E) (A × E) ℂ) (z : Z) :
    Matrix (A × H) (A × H) ℂ :=
  liftedMatrix K z * ρ * (liftedMatrix K z)ᴴ

def discardHelper (σ : Matrix (A × H) (A × H) ℂ) : Matrix A A ℂ :=
  fun a b => ∑ h, σ (a,h) (b,h)

omit [DecidableEq E] [Fintype H] [Fintype Z] in
theorem diagonal_block (K : Z → Matrix H E ℂ) (ρ : Matrix (A × E) (A × E) ℂ)
    (z : Z) (h : H) (a b : A) :
    postMatrix K ρ z (a,h) (b,h) = postState (refined K) ρ (z,h) a b := by
  simp [postMatrix,postState,Matrix.mul_apply,Matrix.conjTranspose_apply,
    liftedMatrix,lifted,refined]

omit [DecidableEq E] [Fintype Z] in
theorem coarse_density (K : Z → Matrix H E ℂ) (ρ : Matrix (A × E) (A × E) ℂ)
    (z : Z) :
    discardHelper (postMatrix K ρ z) = ∑ h, postState (refined K) ρ (z,h) := by
  ext a b
  simp only [discardHelper,Matrix.sum_apply,diagonal_block]

omit [DecidableEq E] [Fintype Z] in
theorem postMatrix_positive (K : Z → Matrix H E ℂ)
    {ρ : Matrix (A × E) (A × E) ℂ} (hρ : ρ.PosSemidef) (z : Z) :
    (postMatrix K ρ z).PosSemidef :=
  hρ.mul_mul_conjTranspose_same (liftedMatrix K z)

theorem refined_density_instrument {K : Z → Matrix H E ℂ} (hk : CompleteMatrix K)
    {ρ : Matrix (A × E) (A × E) ℂ} (hρ : ρ.PosSemidef) (one : ρ.trace = 1) :
    (∀ zh, (postState (refined K) ρ zh).PosSemidef) ∧
      (∑ zh, (postState (refined K) ρ zh).trace) = 1 :=
  density_instrument (refined_complete hk) hρ one

theorem coarse_trace {K : Z → Matrix H E ℂ} (hk : CompleteMatrix K)
    (ρ : Matrix (A × E) (A × E) ℂ) :
    (∑ z, (discardHelper (postMatrix K ρ z)).trace) = ρ.trace := by
  simp_rw [coarse_density,Matrix.trace_sum]
  simpa only [Fintype.sum_prod_type] using postState_trace (refined_complete hk) ρ

end
end Extensions.InstrumentRefinement
