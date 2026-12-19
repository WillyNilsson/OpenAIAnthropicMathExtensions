import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

/-!
# The exact Chebyshev cutoff for the label-count lower bound

This is the manuscript's actual polynomial, including its value at zero.
It is obtained by dividing a polynomial with zero constant coefficient by
`X`; no continuity-extension or polynomial-existence premise is assumed.
The derivative bound for Chebyshev polynomials and the mean-value theorem
prove the uniform upper estimate without an extra trigonometric assumption.
-/

open Polynomial
noncomputable section

namespace Extensions.ObservationChebyshevCutoff

private def numerator (h : ℕ) (a : ℝ) : ℝ[X] :=
  1 - (Chebyshev.T ℝ (h : ℤ)).comp (1 - C (2 / a) * X)

/-- The polynomial extending `a * (1 - T_h (1 - 2*x/a)) / (2*h^2*x)`.
Its definition is total; the quantitative statements assume `h ≥ 1` and
`a > 0`. -/
def cutoff (h : ℕ) (a : ℝ) : ℝ[X] :=
  C (a / (2 * (h : ℝ) ^ 2)) * (numerator h a).divX

private theorem numerator_eval_zero (h : ℕ) (a : ℝ) :
    (numerator h a).eval 0 = 0 := by
  simp [numerator, eval_comp, Chebyshev.T_eval_one]

private theorem numerator_coeff_zero (h : ℕ) (a : ℝ) :
    (numerator h a).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero]
  exact numerator_eval_zero h a

private theorem numerator_derivative_eval_zero (h : ℕ) (a : ℝ) :
    (numerator h a).derivative.eval 0 = (2 / a) * (h : ℝ) ^ 2 := by
  simp [numerator, derivative_comp, eval_comp, Chebyshev.derivative_T_eval_one]

private theorem numerator_coeff_one (h : ℕ) (a : ℝ) :
    (numerator h a).coeff 1 = (2 / a) * (h : ℝ) ^ 2 := by
  simpa only [← coeff_zero_eq_eval_zero, coeff_derivative, zero_add, Nat.cast_zero, mul_one]
    using numerator_derivative_eval_zero h a

/-- The removable singularity in the displayed rational formula has
the required normalization exactly. -/
theorem cutoff_eval_zero {h : ℕ} {a : ℝ} (hh : 1 ≤ h) (ha : 0 < a) :
    (cutoff h a).eval 0 = 1 := by
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  simp only [cutoff, eval_mul, eval_C, ← coeff_zero_eq_eval_zero, coeff_divX, zero_add]
  rw [numerator_coeff_one]
  field_simp

private theorem affine_natDegree_le (a : ℝ) :
    (1 - C (2 / a) * X : ℝ[X]).natDegree ≤ 1 := by
  exact (natDegree_sub_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

private theorem numerator_natDegree_le (h : ℕ) (a : ℝ) :
    (numerator h a).natDegree ≤ h := by
  have hT : (Chebyshev.T ℝ (h : ℤ)).natDegree = h := by
    simp [Chebyshev.natDegree_T]
  have hcomp : ((Chebyshev.T ℝ (h : ℤ)).comp (1 - C (2 / a) * X)).natDegree ≤ h :=
    natDegree_comp_le.trans (by simpa [hT] using (Nat.mul_le_mul_left h (affine_natDegree_le a)))
  unfold numerator
  exact (natDegree_sub_le _ _).trans (max_le (by simp) hcomp)

/-- The cutoff has the exact degree allowance needed for moment cancellation. -/
theorem cutoff_natDegree_le (h : ℕ) (a : ℝ) :
    (cutoff h a).natDegree ≤ h - 1 := by
  unfold cutoff
  calc
    (C (a / (2 * (h : ℝ) ^ 2)) * (numerator h a).divX).natDegree
        ≤ (numerator h a).divX.natDegree := natDegree_C_mul_le _ _
    _ = (numerator h a).natDegree - 1 := natDegree_divX_eq_natDegree_tsub_one
    _ ≤ h - 1 := Nat.sub_le_sub_right (numerator_natDegree_le h a) 1

/-- Multiplication by `x` restores the literal Chebyshev numerator. This
identity also holds at zero, so it does not hide a division assumption. -/
theorem mul_cutoff_eval (h : ℕ) (a x : ℝ) :
    x * (cutoff h a).eval x = a / (2 * (h : ℝ) ^ 2) *
      (1 - (Chebyshev.T ℝ (h : ℤ)).eval (1 - (2 / a) * x)) := by
  have hd := congrArg (fun P : ℝ[X] => P.eval x) (X_mul_divX_add (numerator h a))
  simp only [eval_add, eval_mul, eval_X, eval_C, numerator_coeff_zero, add_zero] at hd
  calc
    x * (cutoff h a).eval x = a / (2 * (h : ℝ) ^ 2) *
        (x * (numerator h a).divX.eval x) := by simp [cutoff]; ring
    _ = a / (2 * (h : ℝ) ^ 2) * (numerator h a).eval x := by rw [hd]
    _ = _ := by simp [numerator, eval_comp]

private theorem chebyshev_one_sub_le (h : ℕ) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    1 - (Chebyshev.T ℝ (h : ℤ)).eval y ≤ (h : ℝ) ^ 2 * (1 - y) := by
  let P := Chebyshev.T ℝ (h : ℤ)
  have hbound : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ‖P.derivative.eval z‖ ≤ (h : ℝ) ^ 2 := by
    intro z hz
    simpa only [P, Real.norm_eq_abs, Function.iterate_one, Chebyshev.derivative_T_eval_one,
      Int.cast_natCast] using
      Chebyshev.abs_iterate_derivative_T_real_le (h : ℤ) 1 (abs_le.mpr hz)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ => P.eval z) (f' := fun z : ℝ => P.derivative.eval z)
    (fun z _ => (P.hasDerivAt z).hasDerivWithinAt) hbound
    (convex_Icc (-1 : ℝ) 1) hy (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> norm_num)
  have hTy := (Chebyshev.eval_T_real_mem_Icc (h : ℤ) hy).2
  simpa only [P, Chebyshev.T_eval_one, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hTy), abs_of_nonneg (sub_nonneg.mpr hy.2)] using hmv

private theorem affine_mem_Icc {a x : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    1 - (2 / a) * x ∈ Set.Icc (-1 : ℝ) 1 := by
  have h0 : 0 ≤ (2 / a) * x := by positivity
  have h2 : (2 / a) * x ≤ 2 := by
    calc
      (2 / a) * x ≤ (2 / a) * a := mul_le_mul_of_nonneg_left hxa (by positivity)
      _ = 2 := by field_simp
  constructor <;> linarith

/-- The actual cutoff is nonnegative throughout the small-weight interval. -/
theorem cutoff_eval_nonneg {h : ℕ} {a x : ℝ} (hh : 1 ≤ h) (ha : 0 < a)
    (hx0 : 0 ≤ x) (hxa : x ≤ a) : 0 ≤ (cutoff h a).eval x := by
  by_cases hx : x = 0
  · subst x
    rw [cutoff_eval_zero hh ha]
    norm_num
  have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
  have hT := (Chebyshev.eval_T_real_mem_Icc (h : ℤ) (affine_mem_Icc ha hx0 hxa)).2
  apply nonneg_of_mul_nonneg_right (b := (cutoff h a).eval x) (a := x) _ hxp
  rw [mul_cutoff_eval]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hT)

/-- The first Chebyshev estimate is uniform up to and including zero. -/
theorem cutoff_eval_le_one {h : ℕ} {a x : ℝ} (hh : 1 ≤ h) (ha : 0 < a)
    (hx0 : 0 ≤ x) (hxa : x ≤ a) : (cutoff h a).eval x ≤ 1 := by
  by_cases hx : x = 0
  · subst x
    exact (cutoff_eval_zero hh ha).le
  have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  have hT := chebyshev_one_sub_le h (affine_mem_Icc ha hx0 hxa)
  have hb := mul_le_mul_of_nonneg_left hT (show 0 ≤ a / (2 * (h : ℝ)^2) by positivity)
  have hid : a / (2 * (h : ℝ)^2) * ((h : ℝ)^2 *
      (1 - (1 - (2 / a) * x))) = x := by field_simp; ring
  rw [← mul_cutoff_eval, hid] at hb
  exact (mul_le_mul_iff_right₀ hxp).mp (by simpa only [mul_one] using hb)

/-- The second Chebyshev estimate controls a weight times the cutoff. -/
theorem mul_cutoff_eval_le {h : ℕ} {a x : ℝ} (hh : 1 ≤ h) (ha : 0 < a)
    (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    x * (cutoff h a).eval x ≤ a / (h : ℝ)^2 := by
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  have hT := (Chebyshev.eval_T_real_mem_Icc (h : ℤ) (affine_mem_Icc ha hx0 hxa)).1
  rw [mul_cutoff_eval]
  calc
    a / (2 * (h : ℝ)^2) * (1 - (Chebyshev.T ℝ (h : ℤ)).eval (1 - (2 / a) * x))
        ≤ a / (2 * (h : ℝ)^2) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = a / (h : ℝ)^2 := by field_simp

/-- The estimate used by the lower-bound sum: its square is essential
for the sign control outside the small-weight interval. -/
theorem mul_cutoff_eval_sq_le {h : ℕ} {a x : ℝ} (hh : 1 ≤ h) (ha : 0 < a)
    (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    x * ((cutoff h a).eval x)^2 ≤ a / (h : ℝ)^2 := by
  have hv0 := cutoff_eval_nonneg hh ha hx0 hxa
  have hv1 := cutoff_eval_le_one hh ha hx0 hxa
  have hsq : ((cutoff h a).eval x)^2 ≤ (cutoff h a).eval x := by nlinarith
  exact (mul_le_mul_of_nonneg_left hsq hx0).trans (mul_cutoff_eval_le hh ha hx0 hxa)

/-- All local bounds concern the same explicitly constructed polynomial. -/
theorem cutoff_eval_bounds {h : ℕ} {a x : ℝ} (hh : 1 ≤ h) (ha : 0 < a)
    (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    0 ≤ (cutoff h a).eval x ∧ (cutoff h a).eval x ≤ 1 ∧
      x * ((cutoff h a).eval x)^2 ≤ a / (h : ℝ)^2 :=
  ⟨cutoff_eval_nonneg hh ha hx0 hxa, cutoff_eval_le_one hh ha hx0 hxa,
    mul_cutoff_eval_sq_le hh ha hx0 hxa⟩

#print axioms Extensions.ObservationChebyshevCutoff.cutoff_eval_zero
#print axioms Extensions.ObservationChebyshevCutoff.cutoff_natDegree_le
#print axioms Extensions.ObservationChebyshevCutoff.cutoff_eval_bounds

end Extensions.ObservationChebyshevCutoff
