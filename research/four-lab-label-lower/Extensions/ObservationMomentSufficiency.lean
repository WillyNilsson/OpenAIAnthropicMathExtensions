import Extensions.ObservationLabelLowerBound
import Extensions.ObservationMomentNecessity
import Extensions.ObservationFourFrameReduction

/-!
# Moment cancellation implies actual four-frame blindness

The necessary stable-dimension bound is derived from the moment conditions:
if fewer than k positive labels existed, their vanishing polynomial would
force the signed first mass to vanish. No label-count premise is assumed.
The actual C-only Haar equality is then transported to all four frames.
-/

open scoped Classical BigOperators
open Finset Polynomial
noncomputable section

namespace Extensions.ObservationMomentSufficiency

open ObservationRealLabelConditions ObservationLabelAdmissible
open ObservationLabelLowerAlgebra ObservationLabelLowerWitness
open ObservationCodedOperators ObservationCodedStates ObservationCodedLabels
open ObservationLabelStates ObservationFourLabBlindness ObservationRealLabelQuantum
open ObservationFourFrameReduction ObservationMomentNecessity

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

omit [Fintype I] [Fintype J] in
/-- The first-mass imbalance forces at least k labels. This statement has
no supplied cardinality condition and is valid for every natural k. -/
theorem label_card_ge_order {k : ℕ} {δ : ℝ} {p : L → ℝ} {c : L → Bool}
    (hδmax : δ ≤ 1 / 4) (hfamily : MomentFamily k δ p c) :
    k ≤ Fintype.card L := by
  by_contra hn
  let P : Polynomial ℝ := ∏ l : L, (1 - C (p l)⁻¹ * X)
  have hPdegree : P.natDegree ≤ Fintype.card L := by
    calc
      _ ≤ ∑ l : L, (1 - C (p l)⁻¹ * X : Polynomial ℝ).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _l : L, 1 := Finset.sum_le_sum (fun l _ => linear_natDegree_le (p l)⁻¹)
      _ = _ := by simp
  have hPzero : P.eval 0 = 1 := by simp [P, Polynomial.eval_prod]
  have hProot : ∀ l, P.eval (p l) = 0 := by
    intro l
    simp only [P, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    simp [(hfamily.positive l).ne']
  have hid := polynomial_mass_identity p c hfamily.total hfamily.moments P
    (by omega) hPzero
  simp only [hProot, mul_zero, Finset.sum_const_zero, sub_zero] at hid
  have hb := hfamily.falseMass_le.trans hδmax
  linarith

theorem helper_jointTwirl_eq_of_momentFamily
    (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool)
    {k : ℕ} {δ : ℝ} (hδmax : δ ≤ 1 / 4) (hfamily : MomentFamily k δ p c)
    (m : ℕ) (hm : m ≤ k) :
    ObservationTensorHaar.jointTwirl (I := Fin m) (helperView (realHighSource H p c)) =
      ObservationTensorHaar.jointTwirl (I := Fin m) (helperView (realLowSource H p c)) := by
  rw [helperView_realHighSource, helperView_realLowSource]
  have hdim : m ≤ Fintype.card (L × Helper J) := by
    rw [Fintype.card_prod]
    exact (hm.trans (label_card_ge_order hδmax hfamily)).trans
      (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  exact jointTwirl_labelled_eq_of_signed_moments p c (codedPair H)
    (codedState_partialTrace H).symm hfamily.moments
    (by simpa only [Fintype.card_fin] using hm)
    (by simpa only [Fintype.card_fin] using hdim)

theorem fourFrameBlindThrough_of_momentFamily
    (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool)
    {k : ℕ} {δ : ℝ} (hδmax : δ ≤ 1 / 4) (hfamily : MomentFamily k δ p c) :
    FourFrameBlindThrough k H p c := by
  intro m hm
  exact fourTwirl_eq_of_helperView_jointTwirl_eq _ _
    (helper_jointTwirl_eq_of_momentFamily H p c hδmax hfamily m hm)

end Extensions.ObservationMomentSufficiency
