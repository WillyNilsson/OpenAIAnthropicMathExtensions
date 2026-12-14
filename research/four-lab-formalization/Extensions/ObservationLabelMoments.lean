import Extensions.ObservationLabelStates

/-!
The literal signed-power-sum hypothesis in Proposition 69 implies the scalar
cycle-moment interface used by the actual-matrix theorem. This module makes
the general-label statement explicit, while the rational construction remains
fully discharged independently in `ObservationLabelStates`.
-/

open Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationLabelMoments

open ObservationPermutation ObservationLabelStates

variable {E H L I : Type*}

/-- Vanishing of one signed power sum gives reversal invariance for every
complex-valued response to the selected core type. -/
theorem response_of_signed_moment [Fintype L] (p : L → ℝ) (c : L → Bool)
    (n : ℕ) (hzero : (∑ l : L, (if c l then (1 : ℝ) else -1) * p l ^ n) = 0)
    (F : Bool → ℂ) :
    (∑ l : L, (p l : ℂ) ^ n * F (c l)) =
      ∑ l : L, (p l : ℂ) ^ n * F (!c l) := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = ((∑ l : L, (if c l then (1 : ℝ) else -1) * p l ^ n : ℝ) : ℂ) *
        (F true - F false) := by
      rw [Complex.ofReal_sum, sum_mul]
      apply sum_congr rfl
      intro l _
      cases c l <;> simp <;> ring
    _ = 0 := by rw [hzero, Complex.ofReal_zero, zero_mul]

/-- General-label sufficiency in the exact signed-power-sum form of
Proposition 69, for the actual joint matrices and with every other system open.
The statement has no hypothesis asserting the desired contraction equality. -/
theorem openContractions_of_signed_moments
    [Fintype I] [DecidableEq I] [Fintype H] [Fintype L]
    {k : ℕ} (p : L → ℝ) (c : L → Bool)
    (W : Bool → Matrix (E × H) (E × H) ℂ)
    (hred : partialTrace (W false) = partialTrace (W true))
    (hmom : ∀ n : ℕ, 2 ≤ n → n ≤ k →
      (∑ l : L, (if c l then (1 : ℝ) else -1) * p l ^ n) = 0)
    (π : Equiv.Perm I) (hcopies : Fintype.card I ≤ k) :
    openContraction (labelState (fun l => (p l : ℂ)) c W) π =
      openContraction (labelState (fun l => (p l : ℂ)) (fun l => !c l) W) π :=
  label_reversal_openContractions (fun l => (p l : ℂ)) c W hred
    (fun n hn hk F => response_of_signed_moment p c n (hmom n hn hk) F) π hcopies

#print axioms Extensions.ObservationLabelMoments.response_of_signed_moment
#print axioms Extensions.ObservationLabelMoments.openContractions_of_signed_moments

end Extensions.ObservationLabelMoments
