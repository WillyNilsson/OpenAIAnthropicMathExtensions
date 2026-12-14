import Extensions.BellPPTChannel

/-!
# A universal partially transposed output decomposition

Every finite completely PPT-preserving channel maps a maximally entangled
resource to a density matrix whose partial transpose has a positive-minus-
positive decomposition with total trace equal to the resource dimension.
The decomposition is derived from the actual channel, including dimension one.
-/

noncomputable section

namespace Extensions
namespace BellChannelNegativity

open Matrix Finset BellCompletion BellChannelCore BellChannelInput BellPPTChannel
open scoped MatrixOrder ComplexOrder ComplexConjugate

section General
variable {In Out : Type} [Fintype In] [Fintype Out]
  [DecidableEq In] [DecidableEq Out]

/-- Positivity of the actual Choi action, from its explicit Kraus factors. -/
theorem fromChoi_nonneg (J : Mat (In × Out)) (hJ : 0 ≤ J)
    (rho : Mat In) (hrho : 0 ≤ rho) : 0 ≤ fromChoi J rho := by
  let V := CFC.sqrt J
  have hV : V.IsHermitian := (CFC.sqrt_nonneg J).posSemidef.isHermitian
  have hVV : V * Vᴴ = J := by
    rw [hV.eq]
    exact CFC.sqrt_mul_sqrt_self J hJ
  rw [← hVV, factor_action]
  exact Finset.sum_nonneg fun r _ =>
    (hrho.posSemidef.mul_mul_conjTranspose_same (kraus V r)).nonneg

end General

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- The conjugate by input and output partial transposes, as a complex linear map. -/
def transposeMap (L : PPTChannel (K := K) (I := I)) :
    Mat (K × K) →ₗ[ℂ] Mat (I × I) :=
  fromChoiLinear (pptChoi L.choi)

theorem transposeMap_nonneg (L : PPTChannel (K := K) (I := I))
    (rho : Mat (K × K)) (h : 0 ≤ rho) : 0 ≤ transposeMap L rho :=
  fromChoi_nonneg _ L.ppt_positive _ h

omit [DecidableEq I] in
theorem transposeMap_trace (L : PPTChannel (K := K) (I := I))
    (rho : Mat (K × K)) : Third.rt (transposeMap L rho) = Third.rt rho := by
  change Third.rt (fromChoi (pptChoi L.choi) rho) = Third.rt rho
  rw [L.transpose_action, Third.rt_pt]
  unfold Third.rt
  rw [L.trace_preserving]
  exact Third.rt_pt rho

theorem output_nonneg (L : PPTChannel (K := K) (I := I)) :
    0 ≤ L.map bell := fromChoi_nonneg _ L.positive _ bell_nonneg

omit [DecidableEq I] in
theorem output_trace [Nonempty K] (L : PPTChannel (K := K) (I := I)) :
    Third.rt (L.map bell) = 1 := by
  simp only [Third.rt, L.trace_preserving, bell_trace, Complex.one_re]

/-- Positive swap sector of the partially transposed resource. -/
def resourcePlus : Mat (K × K) :=
  ((2 * (Fintype.card K : ℝ))⁻¹) • (1 + swap)

/-- Negative swap sector of the partially transposed resource. -/
def resourceMinus : Mat (K × K) :=
  ((2 * (Fintype.card K : ℝ))⁻¹) • (1 - swap)

theorem resourcePlus_nonneg : 0 ≤ (resourcePlus : Mat (K × K)) :=
  (one_add_swap_nonneg.posSemidef.smul (by positivity)).nonneg

theorem resourceMinus_nonneg : 0 ≤ (resourceMinus : Mat (K × K)) :=
  (one_sub_swap_nonneg.posSemidef.smul (by positivity)).nonneg

theorem resource_difference :
    (resourcePlus : Mat (K × K)) - resourceMinus = Third.pt bell := by
  rw [resourcePlus, resourceMinus, bell_pt, ← smul_sub]
  have he : (1 + (swap : Mat (K × K))) - (1 - swap) = (2 : ℝ) • swap := by
    module
  rw [he, smul_smul]
  congr 1
  ring

theorem resource_sum :
    (resourcePlus : Mat (K × K)) + resourceMinus =
      ((Fintype.card K : ℝ)⁻¹) • (1 : Mat (K × K)) := by
  rw [resourcePlus, resourceMinus, ← smul_add]
  have he : (1 + (swap : Mat (K × K))) + (1 - swap) =
      (2 : ℝ) • (1 : Mat (K × K)) := by
    module
  rw [he, smul_smul]
  congr 1
  ring

theorem resource_trace_sum [Nonempty K] :
    Third.rt (resourcePlus : Mat (K × K)) + Third.rt (resourceMinus : Mat (K × K)) =
      (Fintype.card K : ℝ) := by
  rw [← rt_add, resource_sum, rt_smul]
  have ht : Third.rt (1 : Mat (K × K)) = (Fintype.card K : ℝ) ^ 2 := by
    simp [Third.rt, Matrix.trace_one, Fintype.card_prod, pow_two]
  rw [ht]
  have hd : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Universal positive decomposition for the actual output of any allowed
channel. No premise supplies the desired output norm or decomposition. -/
theorem arbitrary_channel_decomposition [Nonempty K]
    (L : PPTChannel (K := K) (I := I)) :
    ∃ P N : Mat (I × I), 0 ≤ P ∧ 0 ≤ N ∧
      Third.pt (L.map bell) = P - N ∧
      Third.rt P + Third.rt N = (Fintype.card K : ℝ) := by
  refine ⟨transposeMap L resourcePlus, transposeMap L resourceMinus,
    transposeMap_nonneg L _ resourcePlus_nonneg,
    transposeMap_nonneg L _ resourceMinus_nonneg, ?_, ?_⟩
  · rw [← map_sub, resource_difference]
    change Third.pt (L.map bell) = fromChoi (pptChoi L.choi) (Third.pt bell)
    rw [L.transpose_action, Third.pt_twice]
  · rw [transposeMap_trace, transposeMap_trace, resource_trace_sum]

end BellChannelNegativity
end Extensions
