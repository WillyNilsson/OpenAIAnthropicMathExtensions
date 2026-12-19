import Extensions.ObservationCrossingMomentStates
import Extensions.ObservationCrossingMomentFive

/-!
# The actual C marginal used by the fifth copy

Every entry and scalar below is calculated from the coded state itself.
-/

open Matrix Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationCrossingMomentMarginal

open ObservationCodedOperators ObservationCodedStates ObservationCodedLabels
open ObservationCrossingMomentStates
open ObservationCrossingMomentFive

variable {I J L : Type*} [Fintype I] [Fintype J]

def marginalScalar (I J : Type*) [Fintype I] [Fintype J] : ℂ :=
  coreScalar I J * (Fintype.card (Bits I) : ℂ) * (Fintype.card (Helper J) : ℂ)

theorem coreScalar_ne_zero : coreScalar I J ≠ 0 := by
  apply inv_ne_zero
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem crossingScalar_ne_zero : crossingScalar I J ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero _ coreScalar_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem marginalScalar_ne_zero : marginalScalar I J ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero coreScalar_ne_zero
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem codedCore_cMarginal_entry (H : Matrix I J Bit) (t : Bool)
    (x y : Helper J) :
    (∑ a : Bits I, ∑ b : Bits I, ∑ d : Helper J,
      codedCore H t ((a,b),(x,d)) ((a,b),(y,d))) =
      if x = y then marginalScalar I J else 0 := by
  simp only [codedCore_apply, and_self, bits_add_self, codedMatrix_zero,
    Matrix.one_apply, Prod.mk.injEq, and_true]
  by_cases hxy : x = y
  · simp [hxy, marginalScalar, coreScalar, Finset.sum_ite_irrel, mul_comm,
      mul_left_comm]
  · simp [hxy]

theorem labelledCore_cMarginal_entry (H : Matrix I J Bit)
    (p : L → ℂ) (c : L → Bool) (x y : L × Helper J) :
    (∑ a : Bits I, ∑ b : Bits I, ∑ d : Helper J,
      labelledCore H p c ((a,b),(x,d)) ((a,b),(y,d))) =
      if x = y then marginalScalar I J * p x.1 else 0 := by
  rcases x with ⟨l,x⟩
  rcases y with ⟨l',y⟩
  by_cases hl : l = l'
  · subst l'
    simp only [labelledCore_apply, ite_true, ← Finset.mul_sum]
    rw [codedCore_cMarginal_entry]
    by_cases hxy : x = y
    · simp [hxy, mul_comm]
    · simp [hxy]
  · simp [labelledCore_apply, hl]

theorem labelledCore_insert_entry [Fintype L] (H : Matrix I J Bit)
    (p : L → ℂ) (c : L → Bool) (x y : LabelCoreIndex I J L) :
    (∑ z : L × Helper J,
      labelledCore H p c x (y.1,(z,y.2.2)) *
        (∑ a : Bits I, ∑ b : Bits I, ∑ d : Helper J,
          labelledCore H p c ((a,b),(z,d)) ((a,b),(y.2.1,d)))) =
      labelledCore H (fun l => marginalScalar I J * p l ^ 2) c x y := by
  simp_rw [labelledCore_cMarginal_entry]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
  simp only [labelledCore_apply]
  by_cases hl : x.2.1.1 = y.2.1.1
  · simp only [hl, ite_true]
    ring
  · simp [hl]

theorem cMarginal_labelledCore (H : Matrix I J Bit) (p : L → ℂ) (c : L → Bool) :
    cMarginal (labelledCore H p c) =
      fun x y => if x = y then marginalScalar I J * p x.1 else 0 := by
  ext x y
  exact labelledCore_cMarginal_entry H p c x y

theorem insertC_labelledCore [Fintype L]
    (H : Matrix I J Bit) (p : L → ℂ) (c : L → Bool) :
    insertC (labelledCore H p c) (cMarginal (labelledCore H p c)) =
      labelledCore H (fun l => marginalScalar I J * p l ^ 2) c := by
  ext x y
  exact labelledCore_insert_entry H p c x y

end Extensions.ObservationCrossingMomentMarginal
