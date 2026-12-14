import Extensions.RepetitionCovariance
import Extensions.RepetitionPolar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# The covariance square-root comparison

The inequalities here concern actual finite complex matrices. The main
finite-ensemble theorem derives the square-root mixture bound from a positive
barycenter, commutation, and domination. It does not construct that ensemble.
-/

noncomputable section

namespace Extensions.RepetitionSquareRoot

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Positive real scalar multiplication commutes with the positive square root. -/
theorem sqrt_smul (D : Matrix I I ℂ) (C : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    CFC.sqrt (C • D) = Real.sqrt C • CFC.sqrt D := by
  apply CFC.sqrt_unique
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, Real.mul_self_sqrt hC,
      CFC.sqrt_mul_sqrt_self D hD]
  · exact ((CFC.sqrt_nonneg D).posSemidef.smul (Real.sqrt_nonneg C)).nonneg

/-- Functional calculus preserves commutation on either side. -/
theorem sqrt_commute {A D : Matrix I I ℂ} (h : Commute A D) :
    Commute (CFC.sqrt A) (CFC.sqrt D) := by
  exact (h.cfcₙ_nnreal NNReal.sqrt).symm.cfcₙ_nnreal NNReal.sqrt |>.symm

/-- Multiplication by a commuting positive matrix preserves Loewner order. -/
theorem commuting_mul_le_left (P A B : Matrix I I ℂ) (hP : 0 ≤ P)
    (hPA : Commute P A) (hPB : Commute P B) (hAB : A ≤ B) :
    P * A ≤ P * B := by
  have h := (hPB.sub_right hPA).mul_nonneg hP (sub_nonneg.mpr hAB)
  exact sub_nonneg.mp (by simpa only [mul_sub] using h)

/-- A dominated positive matrix is bounded by the product of the two square
roots with the square-root domination cost. -/
theorem le_sqrt_cost_mul (D A : Matrix I I ℂ) (C : ℝ)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hcomm : Commute D A) (hdom : A ≤ C • D) :
    A ≤ Real.sqrt C • (CFC.sqrt D * CFC.sqrt A) := by
  have hs : CFC.sqrt A ≤ Real.sqrt C • CFC.sqrt D := by
    rw [← sqrt_smul D C hD hC]
    exact CFC.sqrt_le_sqrt A (C • D) hdom
  have h := commuting_mul_le_left (CFC.sqrt A) (CFC.sqrt A)
    (Real.sqrt C • CFC.sqrt D) (CFC.sqrt_nonneg A)
    (Commute.refl _) ((sqrt_commute hcomm).symm.smul_right _) hs
  rw [CFC.sqrt_mul_sqrt_self A hA, mul_smul_comm,
    (sqrt_commute hcomm).symm.eq] at h
  exact h

/-- Inverting an invertible matrix preserves a commutation relation. -/
theorem inverse_commute (S B : Matrix I I ℂ) (hS : IsUnit S.det)
    (h : Commute S B) : Commute S⁻¹ B := by
  change S⁻¹ * B = B * S⁻¹
  calc
    S⁻¹ * B = S⁻¹ * (B * S) * S⁻¹ := by
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS, mul_one]
    _ = S⁻¹ * (S * B) * S⁻¹ := by rw [h.eq]
    _ = B * S⁻¹ := by
      rw [← Matrix.mul_assoc S⁻¹ S B, Matrix.nonsing_inv_mul S hS, one_mul]

/-- The finite-ensemble square-root comparison. The barycenter identity is
literal; no desired square-root inequality is assumed. The weights need not
be normalized separately, since the argument only uses their nonnegativity
and the displayed barycenter. -/
theorem mixture_sqrt_comparison {F : Type} [Fintype F]
    (p : F → ℝ) (hp : ∀ s, 0 ≤ p s)
    (D : Matrix I I ℂ) (A : F → Matrix I I ℂ) (C : ℝ)
    (hD : D.PosDef) (hA : ∀ s, 0 ≤ A s) (hC : 0 ≤ C)
    (hcomm : ∀ s, Commute D (A s))
    (hdom : ∀ s, A s ≤ C • D) (hbary : ∑ s, p s • A s = D) :
    CFC.sqrt D ≤ Real.sqrt C • ∑ s, p s • CFC.sqrt (A s) := by
  classical
  let S := CFC.sqrt D
  let B := ∑ s, p s • CFC.sqrt (A s)
  have hSD : S * S = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg D
  have hSinv0 : 0 ≤ S⁻¹ := hS0.posSemidef.inv.nonneg
  have hSunit : IsUnit S.det := by
    apply (Matrix.isUnit_iff_isUnit_det S).mp
    exact (CFC.isUnit_sqrt_iff D hD.posSemidef.nonneg).mpr hD.isUnit
  have hSB : Commute S B := by
    apply Commute.sum_right
    intro s _
    exact (sqrt_commute (hcomm s)).smul_right (p s)
  have hsum : D ≤ Real.sqrt C • (S * B) := by
    have ht (s : F) : p s • A s ≤
        p s • (Real.sqrt C • (S * CFC.sqrt (A s))) := by
      have h := (Matrix.le_iff.mp (le_sqrt_cost_mul D (A s) C
        hD.posSemidef.nonneg (hA s) hC (hcomm s) (hdom s))).smul (hp s)
      exact Matrix.le_iff.mpr (by simpa only [smul_sub] using h)
    calc
      D = ∑ s, p s • A s := hbary.symm
      _ ≤ ∑ s, p s • (Real.sqrt C • (S * CFC.sqrt (A s))) :=
        Finset.sum_le_sum fun s _ => ht s
      _ = Real.sqrt C • (S * B) := by
        dsimp only [B]
        simp only [Matrix.mul_sum, Finset.smul_sum, mul_smul_comm]
        congr 1
        funext s
        exact smul_comm (p s) (Real.sqrt C) _
  have hSinvS : Commute S⁻¹ S := inverse_commute S S hSunit (.refl S)
  have hSinvD : Commute S⁻¹ D := by
    rw [← hSD]
    exact hSinvS.mul_right hSinvS
  have hSinvB : Commute S⁻¹ B := inverse_commute S B hSunit hSB
  have h := commuting_mul_le_left S⁻¹ D (Real.sqrt C • (S * B)) hSinv0
    hSinvD ((hSinvS.mul_right hSinvB).smul_right _) hsum
  rw [← hSD, ← Matrix.mul_assoc S⁻¹ S S, Matrix.nonsing_inv_mul S hSunit,
    one_mul, mul_smul_comm, ← Matrix.mul_assoc S⁻¹ S B,
    Matrix.nonsing_inv_mul S hSunit, one_mul] at h
  exact h

section TensorProducts

variable {L : Type} [Fintype L] [DecidableEq L]
    {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- Positive square roots factor over the literal tensor product of any finite
dependent family of local matrix spaces. -/
theorem sqrt_productMatrix (X : ∀ l, Matrix (H l) (H l) ℂ)
    (hX : ∀ l, 0 ≤ X l) :
    CFC.sqrt (RepetitionPolar.productMatrix X) =
      RepetitionPolar.productMatrix (fun l => CFC.sqrt (X l)) := by
  apply CFC.sqrt_unique
  · rw [RepetitionPolar.productMatrix_mul]
    congr 1
    funext l
    exact CFC.sqrt_mul_sqrt_self (X l) (hX l)
  · exact RepetitionPolar.productMatrix_nonneg _ fun l => CFC.sqrt_nonneg (X l)

end TensorProducts

section TensorPowers

variable {K H F : Type} [Fintype K] [DecidableEq K]
    [Fintype H] [DecidableEq H] [Fintype F]

/-- The literal tensor-power form of the covariance square-root comparison.
Only the one-site positivity is supplied. The tensor positivity and the
factorization of its square root are proved internally. -/
theorem mixture_tensorPower_sqrt_comparison
    (p : F → ℝ) (hp : ∀ s, 0 ≤ p s)
    (D : Matrix (K → H) (K → H) ℂ) (σ : F → Matrix H H ℂ) (C : ℝ)
    (hD : D.PosDef) (hσ : ∀ s, 0 ≤ σ s) (hC : 0 ≤ C)
    (hcomm : ∀ s, Commute D (RepetitionPolar.productMatrix (fun _ : K => σ s)))
    (hdom : ∀ s, RepetitionPolar.productMatrix (fun _ : K => σ s) ≤ C • D)
    (hbary : ∑ s, p s • RepetitionPolar.productMatrix (fun _ : K => σ s) = D) :
    CFC.sqrt D ≤ Real.sqrt C • ∑ s, p s •
      RepetitionPolar.productMatrix (fun _ : K => CFC.sqrt (σ s)) := by
  have h := mixture_sqrt_comparison p hp D
    (fun s => RepetitionPolar.productMatrix (fun _ : K => σ s)) C hD
    (fun s => RepetitionPolar.productMatrix_nonneg _ (fun _ => hσ s))
    hC hcomm hdom hbary
  simpa only [sqrt_productMatrix _ (fun _ => hσ _)] using h

end TensorPowers

#print axioms le_sqrt_cost_mul
#print axioms mixture_sqrt_comparison
#print axioms sqrt_productMatrix
#print axioms mixture_tensorPower_sqrt_comparison

end Extensions.RepetitionSquareRoot
