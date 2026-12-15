import Extensions.ObservationErasureAlgebra
import Extensions.ObservationExactDecoder

/-!
# Independent half-erasure and the actual quantum decoder

The erased-set expectation is defined by a literal finite uniform average.
It is identified with the existing code weight and with the full-Bell overlap
of the actual unconditional decoder.  Conditional erasure guessing and the
rank/annihilator formulas are established in `ObservationErasureAlgebra`.
-/

noncomputable section
open Finset Matrix
open scoped Classical

namespace Extensions.ObservationErasureProfile

open ObservationCodedOperators ObservationCodedPreparation ObservationCodeExistence

variable {I J : Type} [Fintype I] [Fintype J]


/-- The exact expectation for independent half-erasure of every raw coordinate.
The powerset enumerates every possible erased set exactly once. -/
def halfErasureSuccess (H : Matrix I J Bit) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset J).powerset, erasureSuccess H S) /
    (2 : ℝ) ^ Fintype.card J

/-- The weights used in the half-erasure expectation sum to one. -/
theorem half_erasure_weights_sum :
    (∑ _S ∈ (Finset.univ : Finset J).powerset,
      1 / (2 : ℝ) ^ Fintype.card J) = 1 := by
  simp

/-- The manuscript's exact rank-average formula, with no full-rank premise. -/
theorem halfErasureSuccess_eq_rank_average (H : Matrix I J Bit) :
    halfErasureSuccess H =
      (∑ S ∈ (Finset.univ : Finset J).powerset,
        1 / (2 : ℝ) ^ (erasedColumns H S).rank) /
          (2 : ℝ) ^ Fintype.card J := by
  simp_rw [halfErasureSuccess, erasureSuccess_eq_rank]

private theorem character_survival_sum (z : Bits J) :
    (∑ S ∈ (Finset.univ : Finset J).powerset,
      if ∀ j ∈ S, z j = 0 then (1 : ℝ) else 0) =
        (2 : ℝ) ^ Fintype.card J * ∏ j, bitWeight (z j) := by
  calc
    _ = ∑ S ∈ (Finset.univ : Finset J).powerset,
        ∏ j ∈ S, (if z j = 0 then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : ∀ j ∈ S, z j = 0
      · simpa only [if_pos h] using
          (Finset.prod_boole (M₀ := ℝ) (s := S) (p := fun j => z j = 0)).symm
      · simpa only [if_neg h] using
          (Finset.prod_boole (M₀ := ℝ) (s := S) (p := fun j => z j = 0)).symm
    _ = ∏ j : J, (1 + if z j = 0 then (1 : ℝ) else 0) :=
      (Finset.prod_one_add (Finset.univ : Finset J)).symm
    _ = ∏ j : J, 2 * bitWeight (z j) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : z j = 0 <;> norm_num [bitWeight, hj]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

/-- The exact erasure optimum equals the already defined quantum code weight. -/
theorem halfErasureSuccess_eq_totalWeight (H : Matrix I J Bit) :
    halfErasureSuccess H = totalWeight H / (Fintype.card (Bits I) : ℝ) := by
  have he (u : Bits I) :
      (∑ S ∈ (Finset.univ : Finset J).powerset,
        if ∀ j ∈ S, codeWord H u j = 0 then (1 : ℝ) else 0) =
          (2 : ℝ) ^ Fintype.card J * wordWeight H u :=
    character_survival_sum (codeWord H u)
  have hs :
      (∑ S ∈ (Finset.univ : Finset J).powerset,
        ∑ u : Bits I, if ∀ j ∈ S, codeWord H u j = 0 then (1 : ℝ) else 0) =
          (2 : ℝ) ^ Fintype.card J * totalWeight H := by
    calc
      _ = ∑ u : Bits I, ∑ S ∈ (Finset.univ : Finset J).powerset,
          if ∀ j ∈ S, codeWord H u j = 0 then (1 : ℝ) else 0 :=
        Finset.sum_comm
      _ = ∑ u : Bits I, (2 : ℝ) ^ Fintype.card J * wordWeight H u :=
        Finset.sum_congr rfl (fun u _ => he u)
      _ = _ := (Finset.mul_sum _ _ _).symm
  calc
    halfErasureSuccess H =
        (∑ S ∈ (Finset.univ : Finset J).powerset,
          (∑ u : Bits I, if ∀ j ∈ S, codeWord H u j = 0 then (1 : ℝ) else 0) /
            (Fintype.card (Bits I) : ℝ)) / (2 : ℝ) ^ Fintype.card J := by
      unfold halfErasureSuccess
      congr 1
      apply Finset.sum_congr rfl
      intro S _
      convert erasureSuccess_eq_character_sum H S using 1
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : ∀ j ∈ S, codeWord H u j = 0
      · simp only [if_pos h]
      · simp only [if_neg h]
    _ = ((∑ S ∈ (Finset.univ : Finset J).powerset,
          ∑ u : Bits I, if ∀ j ∈ S, codeWord H u j = 0 then (1 : ℝ) else 0) /
            (Fintype.card (Bits I) : ℝ)) / (2 : ℝ) ^ Fintype.card J := by
      congr 1
      exact (Finset.sum_div _ _ _).symm
    _ = (((2 : ℝ) ^ Fintype.card J * totalWeight H) /
            (Fintype.card (Bits I) : ℝ)) / (2 : ℝ) ^ Fintype.card J := by
      rw [hs]
    _ = _ := by
      rw [mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]

/-- Direct bridge to the actual unconditional quantum decoder: its full-Bell
squared fidelity is the independently defined half-erasure optimum.  Its scope
is the equality of these operational values, using the checked quantum output
identity and the explicit finite erasure experiment. -/
theorem bellOverlap_decode_type_one_eq_halfErasure (H : Matrix I J Bit) :
    ObservationCodedFidelity.bellOverlap
      (ObservationCodedDecoder.decode H (ObservationCodedStates.codedCore H true)) =
        halfErasureSuccess H := by
  rw [ObservationExactDecoder.bellOverlap_decode_type_one_core,
    halfErasureSuccess_eq_totalWeight]

end Extensions.ObservationErasureProfile
