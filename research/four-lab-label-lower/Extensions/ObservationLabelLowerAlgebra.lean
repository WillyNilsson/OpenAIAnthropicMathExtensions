import Extensions.ObservationRealLabelConditions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-!
# Finite moment algebra for the cubic label-count lower bound

The statements concern the literal positive label weights. Polynomial moment
comparison is derived from their signed power sums, and the elementary square
bound also proves that the negative label mass cannot vanish.
-/

noncomputable section
open scoped BigOperators
open Finset Polynomial

namespace Extensions.ObservationLabelLowerAlgebra

open ObservationRealLabelConditions

variable {L : Type} [Fintype L]

def positiveLabels (c : L → Bool) : Finset L := univ.filter (fun l => c l = true)

def negativeLabels (c : L → Bool) : Finset L := univ.filter (fun l => c l = false)

theorem mem_positiveLabels (c : L → Bool) (l : L) :
    l ∈ positiveLabels c ↔ c l = true := by
  simp [positiveLabels]

theorem mem_negativeLabels (c : L → Bool) (l : L) :
    l ∈ negativeLabels c ↔ c l = false := by
  simp [negativeLabels]

theorem falseMass_eq_sum (p : L → ℝ) (c : L → Bool) :
    falseMass p c = ∑ l ∈ negativeLabels c, p l := by
  rw [falseMass, negativeLabels, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  cases c l <;> simp

theorem positive_mass (p : L → ℝ) (c : L → Bool)
    (htotal : ∑ l, p l = 1) :
    ∑ l ∈ positiveLabels c, p l = 1 - falseMass p c := by
  rw [positiveLabels, Finset.sum_filter]
  exact true_mass_eq_one_sub_falseMass p c htotal

theorem signed_sum_split (f : L → ℝ) (c : L → Bool) :
    (∑ l, (if c l then (1 : ℝ) else -1) * f l) =
      (∑ l ∈ positiveLabels c, f l) - ∑ l ∈ negativeLabels c, f l := by
  rw [positiveLabels, negativeLabels, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  cases c l <;> simp

theorem power_sum_eq (p : L → ℝ) (c : L → Bool) (j : ℕ)
    (hmoment : signedMoment p c j = 0) :
    (∑ l ∈ positiveLabels c, p l ^ j) = ∑ l ∈ negativeLabels c, p l ^ j := by
  exact sub_eq_zero.mp ((signed_sum_split (fun l => p l ^ j) c).symm.trans hmoment)

theorem square_mass_bound (p : L → ℝ) (c : L → Bool)
    (hp : ∀ l, 0 ≤ p l) (htotal : ∑ l, p l = 1)
    (hmoment : signedMoment p c 2 = 0) :
    (1 - falseMass p c) ^ 2 ≤ (Fintype.card L : ℝ) * falseMass p c ^ 2 := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (positiveLabels c)
    (fun _ : L => (1 : ℝ)) p
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hCS
  rw [positive_mass p c htotal, power_sum_eq p c 2 hmoment] at hCS
  have hnegative := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := negativeLabels c) (f := p) (fun l _ => hp l)
  rw [← falseMass_eq_sum p c] at hnegative
  have hcard : ((positiveLabels c).card : ℝ) ≤ (Fintype.card L : ℝ) := by
    exact_mod_cast Finset.card_le_univ (positiveLabels c)
  calc
    _ ≤ ((positiveLabels c).card : ℝ) * ∑ l ∈ negativeLabels c, p l ^ 2 := hCS
    _ ≤ ((positiveLabels c).card : ℝ) * falseMass p c ^ 2 :=
      mul_le_mul_of_nonneg_left hnegative (Nat.cast_nonneg _)
    _ ≤ (Fintype.card L : ℝ) * falseMass p c ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

theorem falseMass_pos (p : L → ℝ) (c : L → Bool)
    (hp : ∀ l, 0 ≤ p l) (htotal : ∑ l, p l = 1)
    (hmoment : signedMoment p c 2 = 0) : 0 < falseMass p c := by
  have hn := falseMass_nonneg p c hp
  have hb := square_mass_bound p c hp htotal hmoment
  by_contra h
  have hz : falseMass p c = 0 := le_antisymm (le_of_not_gt h) hn
  norm_num [hz] at hb

/-- Moments from degree two through k annihilate every polynomial of that
degree range whose constant and linear coefficients vanish. -/
theorem signed_eval_eq_zero {k : ℕ} (p : L → ℝ) (c : L → Bool)
    (hmom : ∀ j, 2 ≤ j → j ≤ k → signedMoment p c j = 0)
    (P : Polynomial ℝ) (hdegree : P.natDegree ≤ k)
    (hzero : P.coeff 0 = 0) (hone : P.coeff 1 = 0) :
    (∑ l, (if c l then (1 : ℝ) else -1) * P.eval (p l)) = 0 := by
  calc
    _ = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * signedMoment p c j := by
      simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum, signedMoment]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjk : j ≤ k := by
        have := Finset.mem_range.mp hj
        omega
      rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
      · simp [hzero]
      · simp [hone]
      · rw [hmom j hj2 hjk, mul_zero]

theorem polynomial_moment_eq {k : ℕ} (p : L → ℝ) (c : L → Bool)
    (hmom : ∀ j, 2 ≤ j → j ≤ k → signedMoment p c j = 0)
    (P : Polynomial ℝ) (hdegree : P.natDegree ≤ k)
    (hzero : P.coeff 0 = 0) (hone : P.coeff 1 = 0) :
    (∑ l ∈ positiveLabels c, P.eval (p l)) =
      ∑ l ∈ negativeLabels c, P.eval (p l) := by
  apply sub_eq_zero.mp
  rw [← signed_sum_split]
  exact signed_eval_eq_zero p c hmom P hdegree hzero hone

/-- A polynomial with value one at zero preserves the signed first-mass
difference after multiplication by the label weight. -/
theorem polynomial_mass_identity {k : ℕ} (p : L → ℝ) (c : L → Bool)
    (htotal : ∑ l, p l = 1)
    (hmom : ∀ j, 2 ≤ j → j ≤ k → signedMoment p c j = 0)
    (J : Polynomial ℝ) (hdegree : J.natDegree + 1 ≤ k) (hJzero : J.eval 0 = 1) :
    (∑ l ∈ positiveLabels c, p l * J.eval (p l)) -
      (∑ l ∈ negativeLabels c, p l * J.eval (p l)) = 1 - 2 * falseMass p c := by
  have hdeg : (X * (J - 1)).natDegree ≤ k := by
    calc
      _ ≤ X.natDegree + (J - 1).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + J.natDegree := by
        have hd := Polynomial.natDegree_sub_le J (1 : Polynomial ℝ)
        simpa using Nat.add_le_add_left hd 1
      _ ≤ k := by omega
  have hzero : (X * (J - 1)).coeff 0 = 0 := by simp
  have hone : (X * (J - 1)).coeff 1 = 0 := by
    simpa [Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero] using
      sub_eq_zero.mpr hJzero
  have heq := polynomial_moment_eq p c hmom (X * (J - 1)) hdeg hzero hone
  have heval : ∀ x : ℝ, (X * (J - 1)).eval x = x * J.eval x - x := by
    intro x
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one]
    ring
  simp only [heval, Finset.sum_sub_distrib] at heq
  rw [positive_mass p c htotal, ← falseMass_eq_sum p c] at heq
  linarith

end Extensions.ObservationLabelLowerAlgebra
