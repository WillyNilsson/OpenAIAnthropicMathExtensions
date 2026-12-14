import Extensions.BellChannelRepresentation

/-!
# Actual Heisenberg duals of finite quantum channels

The dual is reconstructed from matrix units, with the full complex trace
pairing proved. Positivity follows from the explicit Choi square-root
Kraus expansion. All input and output local dimensions may differ.
-/

noncomputable section

namespace Extensions.PPTChannelDual

open Matrix Finset BellCompletion BellChannelCore BellPPTChannel BellChannelRepresentation
open scoped MatrixOrder ComplexOrder ComplexConjugate

variable {In Out : Type} [Fintype In] [Fintype Out]
  [DecidableEq In] [DecidableEq Out]

/-- The ordinary Heisenberg dual, defined for every complex-linear map. -/
def dual (F : Mat In →ₗ[ℂ] Mat Out) : Mat Out →ₗ[ℂ] Mat In where
  toFun E := Matrix.of fun i j => (E * F (Matrix.single j i 1)).trace
  map_add' E D := by
    ext i j
    simp [Matrix.add_mul, Matrix.trace_add]
  map_smul' z E := by
    ext i j
    simp [Matrix.trace_smul]

/-- Exact trace duality on all matrices, not only density matrices. -/
theorem trace_pairing (F : Mat In →ₗ[ℂ] Mat Out) (E : Mat Out) (rho : Mat In) :
    (dual F E * rho).trace = (E * F rho).trace := by
  have he : (E * F rho).trace =
      ∑ i, ∑ j, rho i j * (E * F (Matrix.single i j 1)).trace := by
    rw [linear_expansion F rho]
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul]
  rw [he]
  change (∑ i, ∑ j, (E * F (Matrix.single j i 1)).trace * rho j i) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dual_factor (V : Matrix (In × Out) (In × Out) ℂ) (E : Mat Out) :
    dual (fromChoiLinear (V * Vᴴ)) E =
      ∑ r, (kraus V r)ᴴ * E * kraus V r := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro rho
  rw [trace_pairing]
  change (E * fromChoi (V * Vᴴ) rho).trace = _
  rw [factor_action]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r _
  symm
  calc
    (((kraus V r)ᴴ * E * kraus V r) * rho).trace =
        ((kraus V r)ᴴ * (E * kraus V r * rho)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (E * kraus V r * rho * (kraus V r)ᴴ).trace := Matrix.trace_mul_comm _ _
    _ = (E * (kraus V r * rho * (kraus V r)ᴴ)).trace := by
      simp only [Matrix.mul_assoc]

/-- A completely positive Schrödinger map has a positive actual dual. -/
theorem dual_nonneg (F : Mat In →ₗ[ℂ] Mat Out) (hF : CompletelyPositive F)
    (E : Mat Out) (hE : 0 ≤ E) : 0 ≤ dual F E := by
  let V := CFC.sqrt (choi F)
  have hV : V.IsHermitian := (CFC.sqrt_nonneg (choi F)).posSemidef.isHermitian
  have hVV : V * Vᴴ = choi F := by
    rw [hV.eq]
    exact CFC.sqrt_mul_sqrt_self _ (choi_nonneg F hF)
  rw [← fromChoiLinear_choi F, ← hVV, dual_factor]
  apply Finset.sum_nonneg
  intro r _
  simpa only [Matrix.conjTranspose_conjTranspose] using
    (hE.posSemidef.mul_mul_conjTranspose_same ((kraus V r)ᴴ)).nonneg

theorem dual_mono (F : Mat In →ₗ[ℂ] Mat Out) (hF : CompletelyPositive F)
    {E D : Mat Out} (h : E ≤ D) : dual F E ≤ dual F D := by
  apply sub_nonneg.mp
  rw [← map_sub]
  exact dual_nonneg F hF _ (sub_nonneg.mpr h)

/-- Trace preservation is exactly unitality of the dual. -/
theorem dual_one (F : Mat In →ₗ[ℂ] Mat Out)
    (hF : ∀ rho, (F rho).trace = rho.trace) : dual F 1 = 1 := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro rho
  rw [trace_pairing, one_mul, one_mul, hF]

section PartialTranspose

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

omit [DecidableEq A] [DecidableEq B] in
theorem trace_pt (X : Mat (A × B)) : (Third.pt X).trace = X.trace := by
  rfl

omit [DecidableEq A] [DecidableEq B] in
/-- Partial transpose is its own dual for the full complex trace pairing. -/
theorem pt_trace_pairing (X Y : Mat (A × B)) :
    (Third.pt X * Y).trace = (X * Third.pt Y).trace := by
  have h := Third.trace_pt_adj X ((Third.pt Y)ᴴ)
  simpa only [Third.pt_adjoint, Third.pt_twice, Matrix.conjTranspose_conjTranspose] using h

/-- The actual adjoint commutes with input/output transpose conjugation.
The relation hypothesis specifies the second map; it is not a positivity
or norm assumption. -/
theorem dual_partialTranspose
    (F G : Mat (A × B) →ₗ[ℂ] Mat (C × D))
    (hG : ∀ rho, G rho = Third.pt (F (Third.pt rho))) (E : Mat (C × D)) :
    dual G E = Third.pt (dual F (Third.pt E)) := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro rho
  calc
    (dual G E * rho).trace = (E * G rho).trace := trace_pairing G E rho
    _ = (E * Third.pt (F (Third.pt rho))).trace := by rw [hG]
    _ = (Third.pt E * F (Third.pt rho)).trace := (pt_trace_pairing E _).symm
    _ = (dual F (Third.pt E) * Third.pt rho).trace := (trace_pairing F _ _).symm
    _ = (Third.pt (dual F (Third.pt E)) * rho).trace := (pt_trace_pairing _ _).symm

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem transpose_trace_preserving
    (F G : Mat (A × B) →ₗ[ℂ] Mat (C × D))
    (hG : ∀ rho, G rho = Third.pt (F (Third.pt rho)))
    (hF : ∀ rho, (F rho).trace = rho.trace) (rho : Mat (A × B)) :
    (G rho).trace = rho.trace := by
  rw [hG, trace_pt, hF, trace_pt]

end PartialTranspose
end Extensions.PPTChannelDual
