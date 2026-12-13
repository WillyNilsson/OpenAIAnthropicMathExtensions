import FluctuationExtensions.Scalar
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt

/-! Spectral-free finite-law bounds. The physical or quantum reduction to this
law is a separate written argument. No matrix theorem is assumed here. -/
namespace FluctuationExtensions
open Finset Scalar
noncomputable section

theorem remainder_nonnegative (u : ℝ) : 0 ≤ remainder u := by
  have h := Real.add_one_le_exp (-u)
  unfold remainder
  linarith

/-- A hard endpoint is replaced by the actual squared positive-tail mass. -/
theorem scalar_tail_bound (R u : ℝ) :
    u ^ 2 ≤ coefficient R * remainder u + (if R < u then u ^ 2 else 0) := by
  by_cases h : R < u
  · simp only [if_pos h]
    have hc := mul_nonneg (le_of_lt (coefficient_positive R)) (remainder_nonnegative u)
    linarith
  · simp only [if_neg h, add_zero]
    exact sharp_scalar_bound R u (le_of_not_gt h)

theorem finite_tail_bound {ι : Type*} [Fintype ι]
    (w U : ι → ℝ) (R : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hunit : ∑ i, w i = 1) :
    ∑ i, w i * U i ^ 2 ≤ coefficient R *
        ((∑ i, w i * U i) + (∑ i, w i * Real.exp (-U i)) - 1) +
      ∑ i, w i * (if R < U i then U i ^ 2 else 0) := by
  have h := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    mul_le_mul_of_nonneg_left (scalar_tail_bound R (U i)) (hw i))
  have he : (∑ i, w i * (coefficient R * remainder (U i) +
      (if R < U i then U i ^ 2 else 0))) = coefficient R *
      ((∑ i, w i * U i) + (∑ i, w i * Real.exp (-U i)) - 1) +
      ∑ i, w i * (if R < U i then U i ^ 2 else 0) := by
    have hr : (∑ i, w i * remainder (U i)) =
        (∑ i, w i * U i) + (∑ i, w i * Real.exp (-U i)) - 1 := by
      simp_rw [remainder, mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib]
      rw [hunit]
      ring
    calc
      _ = coefficient R * (∑ i, w i * remainder (U i)) +
          ∑ i, w i * (if R < U i then U i ^ 2 else 0) := by
        simp only [mul_add, sum_add_distrib, mul_sum]
        congr 1
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hr]
  exact he ▸ h

theorem finite_tail_mean_bound {ι : Type*} [Fintype ι]
    (w U : ι → ℝ) (R : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hunit : ∑ i, w i = 1) (hlaplace : ∑ i, w i * Real.exp (-U i) ≤ 1) :
    ∑ i, w i * U i ^ 2 ≤ coefficient R * (∑ i, w i * U i) +
      ∑ i, w i * (if R < U i then U i ^ 2 else 0) := by
  have h := finite_tail_bound w U R hw hunit
  have hc := mul_nonneg (le_of_lt (coefficient_positive R)) (sub_nonneg.mpr hlaplace)
  nlinarith

private theorem remainder_linear_positive (u : ℝ) (hu : 0 ≤ u) :
    u ^ 2 ≤ (2 + u) * remainder u := by
  let f : ℝ → ℝ := fun x => (x + 2) * Real.exp (-x) + x - 2
  have hd (x : ℝ) : HasDerivAt f (1 - (x + 1) * Real.exp (-x)) x := by
    unfold f
    convert ((((hasDerivAt_id x).add_const 2).mul
      ((hasDerivAt_id x).neg.exp)).add (hasDerivAt_id x)).sub_const 2 using 1
    all_goals first | rfl | (dsimp; ring)
  have hn (x : ℝ) : 0 ≤ 1 - (x + 1) * Real.exp (-x) := by
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x)
      (le_of_lt (Real.exp_pos (-x)))
    rw [← Real.exp_add] at he
    simp only [add_neg_cancel, Real.exp_zero] at he
    linarith
  have hm : Monotone f := monotone_of_deriv_nonneg
    (fun x => (hd x).differentiableAt) (fun x => by rw [(hd x).deriv]; exact hn x)
  have h := hm hu
  change f 0 ≤ f u at h
  dsimp [f] at h
  norm_num at h
  unfold remainder
  nlinarith

/-- A self-normalized pointwise bound used for the sharp third-moment estimate. -/
theorem scalar_linear_remainder (u : ℝ) :
    u ^ 2 ≤ (2 + max u 0) * remainder u := by
  by_cases hu : 0 ≤ u
  · rw [max_eq_left hu]
    exact remainder_linear_positive u hu
  · rw [max_eq_right (le_of_not_ge hu), add_zero]
    simpa [coefficient_zero] using sharp_scalar_bound 0 u (le_of_not_ge hu)

theorem positive_square_remainder (u : ℝ) :
    (max u 0) ^ 2 * remainder u ≤ (max u 0) ^ 3 := by
  by_cases hu : 0 ≤ u
  · rw [max_eq_left hu]
    have he : Real.exp (-u) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hu)
    have h : remainder u ≤ u := by unfold remainder; linarith
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg u)
    nlinarith
  · simp [max_eq_right (le_of_not_ge hu)]

/-- No upper endpoint and no Laplace normalization are needed in this form. -/
theorem third_moment_remainder_bound {ι : Type*} [Fintype ι]
    (w U : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * U i ^ 2 ≤ 2 * (∑ i, w i * remainder (U i)) +
      Real.sqrt ((∑ i, w i * remainder (U i)) *
        (∑ i, w i * (max (U i) 0) ^ 3)) := by
  have hc : (∑ i, w i * max (U i) 0 * remainder (U i)) ^ 2 ≤
      (∑ i, w i * remainder (U i)) * (∑ i, w i * (max (U i) 0) ^ 3) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    · intro i _; exact mul_nonneg (hw i) (remainder_nonnegative (U i))
    · intro i _
      exact mul_nonneg (hw i) (pow_nonneg (le_max_right _ _) _)
    · intro i _
      have h := mul_le_mul_of_nonneg_left (positive_square_remainder (U i))
        (mul_nonneg (sq_nonneg (w i)) (remainder_nonnegative (U i)))
      nlinarith
  have hs := Real.le_sqrt_of_sq_le hc
  have hpoint := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    mul_le_mul_of_nonneg_left (scalar_linear_remainder (U i)) (hw i))
  have he : (∑ i, w i * ((2 + max (U i) 0) * remainder (U i))) =
      2 * (∑ i, w i * remainder (U i)) +
      ∑ i, w i * max (U i) 0 * remainder (U i) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he] at hpoint
  linarith

/-- A bounded positive third moment supplies a spectral-free nonlinear rate. -/
theorem third_moment_mean_bound {ι : Type*} [Fintype ι]
    (w U : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hunit : ∑ i, w i = 1) (hlaplace : ∑ i, w i * Real.exp (-U i) ≤ 1) :
    ∑ i, w i * U i ^ 2 ≤ 2 * (∑ i, w i * U i) +
      Real.sqrt ((∑ i, w i * U i) * (∑ i, w i * (max (U i) 0) ^ 3)) := by
  have hd : (∑ i, w i * remainder (U i)) ≤ ∑ i, w i * U i := by
    simp_rw [remainder, mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib]
    rw [hunit]
    linarith
  have hm : 0 ≤ ∑ i, w i * (max (U i) 0) ^ 3 :=
    sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (le_max_right _ _) _))
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hd hm)
  have h := third_moment_remainder_bound w U hw
  linarith

end
end FluctuationExtensions
