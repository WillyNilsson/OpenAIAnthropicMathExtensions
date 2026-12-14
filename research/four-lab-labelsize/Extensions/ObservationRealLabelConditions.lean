import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Exact finite real-label conditions for the four-laboratory construction

This module contains only finite real sums and cardinalities. A true label
has positive sign and selects core type zero in the high quantum source.
Moments from two through `k` vanish; the first moment is not required to
vanish. The next moment is nonzero, without imposing a parity-dependent
orientation. The analytic existence theorem must supply every field below.
-/

open Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationRealLabelConditions

variable {L K : Type} [Fintype L] [Fintype K]

/-- Total weight of the negative signed labels. -/
def falseMass (p : L → ℝ) (c : L → Bool) : ℝ :=
  ∑ l, if c l then 0 else p l

/-- Literal signed power sum of the same finite positive label weights. -/
def signedMoment (p : L → ℝ) (c : L → Bool) (j : ℕ) : ℝ :=
  ∑ l, (if c l then (1 : ℝ) else -1) * p l ^ j

/-- The complete label contract. The lower cardinality bound discharges the
stable-dimension gate of the existing Haar theorem; the upper bound controls
the entire enlarged C laboratory. This is a specification, not an existence
claim. -/
structure LabelConditions (k : ℕ) (δ : ℝ) (C : ℕ)
    (p : L → ℝ) (c : L → Bool) : Prop where
  positive : ∀ l, 0 < p l
  total : ∑ l, p l = 1
  falseMass_le : falseMass p c ≤ δ
  moments : ∀ j, 2 ≤ j → j ≤ k → signedMoment p c j = 0
  nextMoment : signedMoment p c (k + 1) ≠ 0
  cardLower : k ≤ Fintype.card L
  cardUpper : (Fintype.card L : ℝ) ≤ (C : ℝ) * (k : ℝ)^3 / δ^2

omit [Fintype K] in
theorem true_mass_add_falseMass (p : L → ℝ) (c : L → Bool) :
    (∑ l, if c l then p l else 0) + falseMass p c = ∑ l, p l := by
  rw [falseMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  cases c l <;> simp

omit [Fintype K] in
theorem true_mass_eq_one_sub_falseMass (p : L → ℝ) (c : L → Bool)
    (hsum : ∑ l, p l = 1) :
    (∑ l, if c l then p l else 0) = 1 - falseMass p c :=
  eq_sub_iff_add_eq.mpr ((true_mass_add_falseMass p c).trans hsum)

omit [Fintype K] in
theorem reversed_true_mass (p : L → ℝ) (c : L → Bool) :
    (∑ l, if !c l then p l else 0) = falseMass p c := by
  apply Finset.sum_congr rfl
  intro l _
  cases c l <;> rfl

omit [Fintype K] in
theorem falseMass_nonneg (p : L → ℝ) (c : L → Bool) (hp : ∀ l, 0 ≤ p l) :
    0 ≤ falseMass p c := by
  apply Finset.sum_nonneg
  intro l _
  cases c l
  · exact hp l
  · exact le_rfl

theorem falseMass_reindex (e : K ≃ L) (p : L → ℝ) (c : L → Bool) :
    falseMass (fun l => p (e l)) (fun l => c (e l)) = falseMass p c :=
  Equiv.sum_comp e (fun l => if c l then 0 else p l)

theorem signedMoment_reindex (e : K ≃ L) (p : L → ℝ) (c : L → Bool) (j : ℕ) :
    signedMoment (fun l => p (e l)) (fun l => c (e l)) j = signedMoment p c j :=
  Equiv.sum_comp e (fun l => (if c l then (1 : ℝ) else -1) * p l ^ j)

/-- A finite equivalence preserves every condition, including both exact
moments and the two cardinality bounds. This permits the analytic sum/sigma
label type to be exported on a standard finite basis without changing it. -/
theorem LabelConditions.reindex {k : ℕ} {δ : ℝ} {C : ℕ}
    {p : L → ℝ} {c : L → Bool} (h : LabelConditions k δ C p c) (e : K ≃ L) :
    LabelConditions k δ C (fun l => p (e l)) (fun l => c (e l)) := by
  refine {
    positive := fun l => h.positive (e l)
    total := (Equiv.sum_comp e p).trans h.total
    falseMass_le := ?_
    moments := ?_
    nextMoment := ?_
    cardLower := ?_
    cardUpper := ?_ }
  · rw [falseMass_reindex]
    exact h.falseMass_le
  · intro j hj hk
    rw [signedMoment_reindex]
    exact h.moments j hj hk
  · rw [signedMoment_reindex]
    exact h.nextMoment
  · rw [Fintype.card_congr e]
    exact h.cardLower
  · rw [Fintype.card_congr e]
    exact h.cardUpper

#print axioms Extensions.ObservationRealLabelConditions.LabelConditions.reindex

end Extensions.ObservationRealLabelConditions
