import Extensions.RepetitionEntropyRemainder

/-! Explicit uniform constants for the finite pair-count lower estimate. -/
noncomputable section
namespace Extensions.RepetitionCountUniform
open Finset

def sizeThreshold (c η T F : ℝ) : ℝ :=
  1 + F + 16*T/(c^2*η^2) + 4*F/(c*η)

def interiorRadius (c η : ℝ) : ℝ := c*η/8

theorem sizeThreshold_bounds (c η T F N : ℝ)
    (hc : 0 < c) (hη : 0 < η) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (hN : sizeThreshold c η T F ≤ N) :
    1 ≤ N ∧ F ≤ N ∧ 16*T/(c^2*η^2) ≤ N ∧ 4*F/(c*η) ≤ N := by
  have h₁ : 0 ≤ 16*T/(c^2*η^2) := by positivity
  have h₂ : 0 ≤ 4*F/(c*η) := by positivity
  dsimp only [sizeThreshold] at hN
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- A fixed linear neighborhood suffices for every bounded filler size. -/
theorem interior_conditions (c η T F N f E : ℝ)
    (hc : 0 < c) (hη : 0 < η) (hη1 : η ≤ 1) (hT : 0 ≤ T)
    (hF : 0 ≤ F) (hf0 : 0 ≤ f) (hf : f ≤ F)
    (hN : sizeThreshold c η T F ≤ N)
    (hE : E < (interiorRadius c η)^2*(2*N+f)^2) :
    0 < N ∧ 0 < 2*N+f ∧ 2*N+f ≤ 3*N ∧
      Real.sqrt (T*N) ≤ c*N/2 ∧
      Real.sqrt E + Real.sqrt (T*N) + f < c*N*η := by
  obtain ⟨hN1,hNF,hNT,hNf⟩ := sizeThreshold_bounds c η T F N hc hη hT hF hN
  have hNp : 0 < N := by linarith
  have hnp : 0 < 2*N+f := by positivity
  have hn3 : 2*N+f ≤ 3*N := by linarith
  have hcη : 0 < c*η := mul_pos hc hη
  have hden : 0 < c^2*η^2 := mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos hη)
  have hTN := (div_le_iff₀ hden).mp hNT
  have hTN' := mul_le_mul_of_nonneg_right hTN hNp.le
  have hroot : Real.sqrt (T*N) ≤ c*N*η/4 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith
  have hfill := (div_le_iff₀ hcη).mp hNf
  have hfill' : f ≤ c*N*η/4 := by nlinarith
  have hηN := mul_le_mul_of_nonneg_left hη1 (mul_pos hc hNp).le
  have hroot' : Real.sqrt (T*N) ≤ c*N/2 := by nlinarith
  have hep : 0 < interiorRadius c η := by unfold interiorRadius; positivity
  have hEsqrt : Real.sqrt E < interiorRadius c η*(2*N+f) := by
    apply (Real.sqrt_lt' (mul_pos hep hnp)).mpr
    simpa only [mul_pow] using hE
  have hsmall := mul_le_mul_of_nonneg_left hn3 hep.le
  dsimp only [interiorRadius] at hEsqrt hsmall
  have hp := mul_pos (mul_pos hc hNp) hη
  refine ⟨hNp,hnp,hn3,hroot',?_⟩
  nlinarith

/-- The exact finite Gaussian exponent has constants independent of the number of copies. -/
theorem exponent_uniform (c η T F N f E s n : ℝ)
    (hc : 0 < c) (hη : 0 < η) (hN : 1 ≤ N) (hn : 0 < n)
    (hn3 : n ≤ 3*N) (hf0 : 0 ≤ f) (hf : f ≤ F)
    (hE : 0 ≤ E) (hs : 0 ≤ s) :
    (E+T*N+s*f^2)/(c*N*η/2) ≤
      (6/(c*η))*(E/n) + (2/(c*η))*(T+s*F^2) := by
  have hNp : 0 < N := by linarith
  have hcη : 0 < c*η := mul_pos hc hη
  have hfrac : E/N ≤ 3*(E/n) := by
    have he := mul_le_mul_of_nonneg_left hn3 hE
    calc
      E/N ≤ (3*E)/n := (div_le_div_iff₀ hNp hn).mpr (by nlinarith)
      _ = _ := by ring
  have hsq : f^2 ≤ F^2 := sq_le_sq₀ hf0 (hf0.trans hf) |>.mpr hf
  have hfnum : 0 ≤ s*f^2 := mul_nonneg hs (sq_nonneg _)
  have hfdiv : s*f^2/N ≤ s*F^2 := by
    exact (div_le_self hfnum hN).trans (mul_le_mul_of_nonneg_left hsq hs)
  calc
    _ = (2/(c*η))*(E/N+T+s*f^2/N) := by field_simp
    _ ≤ (2/(c*η))*(3*(E/n)+T+s*F^2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end Extensions.RepetitionCountUniform
