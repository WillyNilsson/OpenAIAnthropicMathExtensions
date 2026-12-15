import Extensions.ObservationCrossingMomentTrace
import Extensions.ObservationRealLabelConditions

/-!
# Scalar extraction from crossing tests

The label powers refer to the same literal real weights and signs as the
quantum sources. The trace identities hold for arbitrary matrices.
-/

open Matrix Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationCrossingMomentAlgebra

open ObservationRealLabelConditions

variable {L : Type} [Fintype L]

def truePower (p : L → ℝ) (c : L → Bool) (j : ℕ) : ℝ :=
  ∑ l, if c l then p l ^ j else 0

def falsePower (p : L → ℝ) (c : L → Bool) (j : ℕ) : ℝ :=
  ∑ l, if c l then 0 else p l ^ j

theorem truePower_add_falsePower (p : L → ℝ) (c : L → Bool) (j : ℕ) :
    truePower p c j + falsePower p c j = ∑ l, p l ^ j := by
  rw [truePower, falsePower, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  cases c l <;> simp

theorem signedMoment_eq_power_sub (p : L → ℝ) (c : L → Bool) (j : ℕ) :
    signedMoment p c j = truePower p c j - falsePower p c j := by
  rw [signedMoment, truePower, falsePower, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  cases c l <;> simp

theorem truePower_reverse (p : L → ℝ) (c : L → Bool) (j : ℕ) :
    truePower p (fun l => !c l) j = falsePower p c j := by
  unfold truePower falsePower
  apply Finset.sum_congr rfl
  intro l _
  change (if !c l then p l ^ j else 0) = _
  cases c l <;> rfl

theorem falsePower_reverse (p : L → ℝ) (c : L → Bool) (j : ℕ) :
    falsePower p (fun l => !c l) j = truePower p c j := by
  unfold truePower falsePower
  apply Finset.sum_congr rfl
  intro l _
  change (if !c l then 0 else p l ^ j) = _
  cases c l <;> rfl

theorem labelPower_decompose {D : Type*} (p : L → ℝ) (c : L → Bool)
    (j : ℕ) (S : Bool → Matrix D D ℂ) :
    (∑ l, (p l : ℂ)^j • S (!(c l))) =
      (truePower p c j : ℂ) • S false + (falsePower p c j : ℂ) • S true := by
  simp only [truePower, falsePower, Complex.ofReal_sum, Finset.sum_smul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  cases c l <;> simp

theorem trace_swapped_product {D : Type*} [Fintype D]
    (P Q R T : ℂ) (A B : Matrix D D ℂ) :
    Matrix.trace ((P • A + Q • B) * (R • A + T • B)) -
        Matrix.trace ((Q • A + P • B) * (T • A + R • B)) =
      (P*R-Q*T) * (Matrix.trace (A*A) - Matrix.trace (B*B)) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm B A]
  ring

theorem trace_scaled_product {D : Type*} [Fintype D]
    (s t : ℂ) (A B : Matrix D D ℂ) :
    Matrix.trace ((s • A) * (t • B)) = s*t * Matrix.trace (A*B) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem powers_two_three_of_products (p : L → ℝ) (c : L → Bool)
    (hp : ∀ l, 0 < p l) (hsum : ∑ l, p l = 1)
    (h2 : truePower p c 2 ^ 2 = falsePower p c 2 ^ 2)
    (h23 : truePower p c 2 * truePower p c 3 =
      falsePower p c 2 * falsePower p c 3) :
    signedMoment p c 2 = 0 ∧ signedMoment p c 3 = 0 := by
  have hP : 0 ≤ truePower p c 2 := by
    apply Finset.sum_nonneg
    intro l _
    cases c l
    · exact le_rfl
    · exact pow_nonneg (hp l).le _
  have hQ : 0 ≤ falsePower p c 2 := by
    apply Finset.sum_nonneg
    intro l _
    cases c l <;> simp [sq_nonneg]
  have heq : truePower p c 2 = falsePower p c 2 := by nlinarith
  have hex : ∃ l : L, p l ≠ 0 := by
    by_contra hn
    push Not at hn
    have hz : (∑ l, p l) = 0 := Finset.sum_eq_zero (fun l _ => hn l)
    linarith
  obtain ⟨l,hl⟩ := hex
  have hsq : 0 < ∑ l, p l ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg (p i)) ⟨l, mem_univ l, sq_pos_of_ne_zero hl⟩
  have hPpos : 0 < truePower p c 2 := by
    rw [← truePower_add_falsePower, ← heq] at hsq
    linarith
  have heq3 : truePower p c 3 = falsePower p c 3 := by
    rw [← heq] at h23
    exact mul_left_cancel₀ (ne_of_gt hPpos) h23
  constructor
  · rw [signedMoment_eq_power_sub, heq, sub_self]
  · rw [signedMoment_eq_power_sub, heq3, sub_self]

end Extensions.ObservationCrossingMomentAlgebra
