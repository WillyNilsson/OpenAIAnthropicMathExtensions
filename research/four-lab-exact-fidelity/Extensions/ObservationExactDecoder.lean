import Extensions.ObservationCodedFidelity
import Extensions.ObservationCodeExistence

/-!
# Exact output of the existing four-laboratory decoder

The protocol is the complete computational-basis measurement and announced
phase correction already defined in `ObservationCodedDecoder`.  On type-one
records its flag parity supplies an arbitrary completion of the erased raw
bits.  We calculate its actual unconditional matrix output, rather than
assuming a success probability or introducing another channel.

An active transpose-code coordinate contributes eight of the sixteen local
helper records after phase correction.  The resulting Bell overlap is the
exact weight-profile value for every finite binary matrix, without a rank
assumption.
-/

open Finset Matrix
open scoped Classical
noncomputable section

namespace Extensions.ObservationExactDecoder

open ObservationCodedOperators ObservationCodedPreparation
open ObservationCodedStates ObservationCodedDecoder ObservationCodedFidelity
open ObservationCodeExistence

variable {I J : Type} [Fintype I] [Fintype J]

/-- Phase correction cancels the flag signs of the type-one operator.
Only equality of the two measured data bits remains on an active coordinate. -/
theorem local_corrected_diagonal (z : Bit) (c d : LocalHelper) :
    sign (z * (c.1 + d.1)) * localPower true z (c, d) (c, d) =
      if z = 0 then 1 else if c.2 = d.2 then 1 else 0 := by
  rcases bit_eq_zero_or_one z with rfl | rfl
  · simp [localPower]
  · by_cases h : c.2 = d.2
    · simp only [one_mul, one_ne_zero, ↓reduceIte, localPower, localOperator,
        localSwap, Prod.ext_iff, h, and_self, sign_add]
      calc
        (sign c.1 * sign d.1) * (sign c.1 * sign d.1) =
            (sign c.1 * sign c.1) * (sign d.1 * sign d.1) := by ring
        _ = 1 := by rw [sign_mul_self, sign_mul_self, one_mul]
    · simp [localPower, localOperator, localSwap, Prod.ext_iff, h]

/-- Summing all sixteen measured helper outcomes gives the exact factor
`16` on an inactive coordinate and `8` on an active one. -/
theorem local_corrected_diagonal_sum (z : Bit) :
    (∑ q : LocalHelper × LocalHelper,
      sign (z * (q.1.1 + q.2.1)) * localPower true z q q) =
        (16 : ℂ) * (bitWeight z : ℂ) := by
  calc
    _ = ∑ q : LocalHelper × LocalHelper,
        if z = 0 then (1 : ℂ) else if q.1.2 = q.2.2 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      exact local_corrected_diagonal z q.1 q.2
    _ = _ := by
      rcases bit_eq_zero_or_one z with rfl | rfl
      · norm_num [bitWeight, LocalHelper, Fintype.card_prod, ZMod.card]
      · simp only [LocalHelper, Fintype.sum_prod_type, sum_bit, bitWeight]
        norm_num

/-- The complete helper sum factors over the actual raw coordinates. -/
theorem corrected_raw_diagonal_sum (z : Bits J) :
    (∑ q : RecordBasis J, character z (readRaw q) * rawMatrix true z q q) =
      (Fintype.card (RecordBasis J) : ℂ) *
        ((∏ j, bitWeight (z j) : ℝ) : ℂ) := by
  simp only [character, readRaw, rawMatrix, ← Finset.prod_mul_distrib]
  rw [← Equiv.sum_comp
    (ObservationTensorBlocks.regroupCopies
      (I := J) (E := LocalHelper) (H := LocalHelper))
    (fun q : RecordBasis J => ∏ j,
      sign (z j * ((q.1 j).1 + (q.2 j).1)) *
        localPower true (z j) (q.1 j, q.2 j) (q.1 j, q.2 j))]
  change (∑ q : J → LocalHelper × LocalHelper, ∏ j,
      sign (z j * ((q j).1.1 + (q j).2.1)) *
        localPower true (z j) (q j) (q j)) = _
  calc
    _ = ∏ j, ∑ q : LocalHelper × LocalHelper,
        sign (z j * (q.1.1 + q.2.1)) * localPower true (z j) q q :=
      (Fintype.prod_sum (fun j (q : LocalHelper × LocalHelper) =>
        sign (z j * (q.1.1 + q.2.1)) * localPower true (z j) q q)).symm
    _ = ∏ j, (16 : ℂ) * (bitWeight (z j) : ℂ) := by
      apply Finset.prod_congr rfl
      intro j _
      exact local_corrected_diagonal_sum (z j)
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Complex.ofReal_prod, card_helper_pair, Nat.cast_pow, Nat.cast_ofNat]

/-- The transpose-code character transfers the actual announced correction
to the raw helper factors. -/
theorem corrected_coded_diagonal_sum (H : Matrix I J Bit) (u : Bits I) :
    (∑ q : RecordBasis J,
      character (announcedPhase H q) u * codedMatrix H true u q q) =
      (Fintype.card (RecordBasis J) : ℂ) * (wordWeight H u : ℂ) := by
  simp only [announcedPhase, character_forward, codedMatrix]
  exact corrected_raw_diagonal_sum (codeWord H u)

/-- Every entry of the actual unconditional type-one decoded state.
The off-diagonal terminal coherences are weighted by the literal code profile. -/
theorem decode_type_one_core_apply (H : Matrix I J Bit) (a b : Terminal I) :
    decode H (codedCore H true) a b =
      if a.1 = a.2 ∧ b.1 = b.2 then
        (Fintype.card (Bits I) : ℂ)⁻¹ * (wordWeight H (a.1 + b.1) : ℂ)
      else 0 := by
  rw [decode]
  simp only [Matrix.sum_apply, decoder_branch_apply, codedCore_apply]
  by_cases ha : a.1 = a.2
  · by_cases hb : b.1 = b.2
    · simp only [if_pos (And.intro ha hb)]
      have hterm (q : RecordBasis J) :
          character (announcedPhase H q) a.2 *
              (((Fintype.card (Bits I) : ℂ) *
                (Fintype.card (RecordBasis J) : ℂ))⁻¹ *
                codedMatrix H true (a.1 + b.1) q q) *
              character (announcedPhase H q) b.2 =
          ((Fintype.card (Bits I) : ℂ) *
            (Fintype.card (RecordBasis J) : ℂ))⁻¹ *
              (character (announcedPhase H q) (a.1 + b.1) *
                codedMatrix H true (a.1 + b.1) q q) := by
        rw [character_add_right, ha, hb]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, corrected_coded_diagonal_sum]
      have hq : (Fintype.card (RecordBasis J) : ℂ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      rw [_root_.mul_inv_rev]
      field_simp
    · simp [hb]
  · simp [ha]

/-- The same entry formula for the literal uniform raw-bit preparation. -/
theorem decode_type_one_prepared_apply (H : Matrix I J Bit) (a b : Terminal I) :
    decode H (preparedState H true) a b =
      if a.1 = a.2 ∧ b.1 = b.2 then
        (Fintype.card (Bits I) : ℂ)⁻¹ * (wordWeight H (a.1 + b.1) : ℂ)
      else 0 := by
  rw [preparedState_eq_codedCore]
  exact decode_type_one_core_apply H a b

/-- The literal matrix output attains the complete code weight profile. -/
theorem bellOverlap_decode_type_one_core (H : Matrix I J Bit) :
    bellOverlap (decode H (codedCore H true)) =
      totalWeight H / (Fintype.card (Bits I) : ℝ) := by
  have htrans (a : Bits I) :
      (∑ b : Bits I, (wordWeight H (b + a) : ℂ)) = (totalWeight H : ℂ) := by
    rw [totalWeight, Complex.ofReal_sum]
    exact Equiv.sum_comp (Equiv.addRight a) (fun u : Bits I => (wordWeight H u : ℂ))
  have hd : (Fintype.card (Bits I) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have htrace :
      Matrix.trace (phaseBell (0 : Bits I) * decode H (codedCore H true)) =
        (Fintype.card (Bits I) : ℂ)⁻¹ * (totalWeight H : ℂ) := by
    have hproduct (a b : Terminal I) :
        phaseBell (0 : Bits I) a b * decode H (codedCore H true) b a =
          if a.1 = a.2 ∧ b.1 = b.2 then
            (Fintype.card (Bits I) : ℂ)⁻¹ *
              ((Fintype.card (Bits I) : ℂ)⁻¹ * (wordWeight H (b.1 + a.1) : ℂ))
          else 0 := by
      by_cases ha : a.1 = a.2 <;> by_cases hb : b.1 = b.2 <;>
        simp [phaseBell, character_zero, decode_type_one_core_apply, ha, hb]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      hproduct, Fintype.sum_prod_type]
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [← Finset.mul_sum]
    simp_rw [htrans]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    field_simp
  rw [bellOverlap, htrace]
  rw [show (Fintype.card (Bits I) : ℂ) =
    ((Fintype.card (Bits I) : ℝ) : ℂ) by norm_cast,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact (div_eq_inv_mul _ _).symm

/-- Exact Bell overlap of the actual decoder for either core type.  The
type-zero value and the type-one weight profile hold without rank assumptions. -/
theorem bellOverlap_decode_codedCore (H : Matrix I J Bit) (t : Bool) :
    bellOverlap (decode H (codedCore H t)) =
      if t then totalWeight H / (Fintype.card (Bits I) : ℝ) else 1 := by
  cases t
  · rw [decode_type_zero_core, bellOverlap_bell]
    rfl
  · exact bellOverlap_decode_type_one_core H

/-- Exact attainment on the explicit uniform raw-bit preparation itself. -/
theorem bellOverlap_decode_preparedState (H : Matrix I J Bit) (t : Bool) :
    bellOverlap (decode H (preparedState H t)) =
      if t then totalWeight H / (Fintype.card (Bits I) : ℝ) else 1 := by
  rw [preparedState_eq_codedCore, bellOverlap_decode_codedCore]

end Extensions.ObservationExactDecoder
