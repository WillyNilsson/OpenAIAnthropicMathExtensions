import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

noncomputable section

open scoped BigOperators
open Finset

namespace Extensions.ObservationLabelElementary

/-- Finite complement products retain the elementary union bound. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 :=
      fun i hi => hf i (mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := sum_nonneg (fun i hi => (hs i hi).1)
    have hh := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hfa.2)
    rw [sum_insert ha, prod_insert ha]
    nlinarith [mul_nonneg hfa.1 hsum]

/-- A purely finite bound for a product of positive perturbations. -/
theorem prod_one_add_le_inv_one_sub_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hs : ∑ i ∈ s, f i < 1) :
    ∏ i ∈ s, (1 + f i) ≤ 1 / (1 - ∑ i ∈ s, f i) := by
  have hsmall : ∀ i ∈ s, f i < 1 := by
    intro i hi
    exact (single_le_sum hf hi).trans_lt hs
  have hprodpos : 0 < ∏ i ∈ s, (1 - f i) :=
    prod_pos (fun i hi => sub_pos.mpr (hsmall i hi))
  have hprod := one_sub_sum_le_prod_one_sub s f (fun i hi => ⟨hf i hi, (hsmall i hi).le⟩)
  have hpoint : ∀ i ∈ s, 1 + f i ≤ (1 - f i)⁻¹ := by
    intro i hi
    rw [← one_div]
    apply (le_div_iff₀ (sub_pos.mpr (hsmall i hi))).2
    nlinarith [sq_nonneg (f i)]
  have hupper : (∏ i ∈ s, (1 + f i)) ≤ (∏ i ∈ s, (1 - f i))⁻¹ := by
    rw [← prod_inv_distrib]
    exact prod_le_prod (fun i hi => by linarith [hf i hi]) hpoint
  exact hupper.trans (by simpa only [one_div] using inv_anti₀ (sub_pos.mpr hs) hprod)

/-- One step of the square-root telescoping bound. -/
theorem inv_sqrt_succ_le (a : ℝ) (ha : 0 ≤ a) :
    1 / Real.sqrt (a + 1) ≤ 2 * (Real.sqrt (a + 1) - Real.sqrt a) := by
  have hb : 0 < Real.sqrt (a + 1) := Real.sqrt_pos.2 (by linarith)
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt (show 0 ≤ a + 1 by linarith)
  apply (div_le_iff₀ hb).2
  nlinarith [sq_nonneg (Real.sqrt (a + 1) - Real.sqrt a)]

/-- One step of the inverse-square-root telescoping bound. -/
theorem inv_mul_sqrt_succ_le (a : ℝ) (ha : 1 ≤ a) :
    1 / ((a + 1) * Real.sqrt (a + 1)) ≤
      2 * (1 / Real.sqrt a - 1 / Real.sqrt (a + 1)) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < a + 1 := by linarith
  have hsa0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hsb0 : 0 < Real.sqrt (a + 1) := Real.sqrt_pos.2 hb0
  have hsa := Real.sq_sqrt ha0.le
  have hsb := Real.sq_sqrt hb0.le
  have hle : Real.sqrt a ≤ Real.sqrt (a + 1) := Real.sqrt_le_sqrt (by linarith)
  have hdiff : 0 ≤ Real.sqrt (a + 1) - Real.sqrt a := sub_nonneg.mpr hle
  have hprod : Real.sqrt a * Real.sqrt (a + 1) ≤ a + 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hle hsb0.le]
  have hmain : Real.sqrt a ≤ 2 * (a + 1) * (Real.sqrt (a + 1) - Real.sqrt a) := by
    nlinarith [mul_nonneg hdiff (show 0 ≤ a + 1 - Real.sqrt a * Real.sqrt (a + 1) by linarith)]
  apply (div_le_iff₀ (mul_pos hb0 hsb0)).2
  field_simp [ne_of_gt hsa0, ne_of_gt hsb0]
  nlinarith [mul_nonneg hsb0.le (sub_nonneg.mpr hmain)]

/-- The finite harmonic sum grows at most as twice the square root. -/
theorem harmonic_le_two_sqrt (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (1 / (i : ℝ)) ≤ 2 * Real.sqrt (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hb : 0 < (m : ℝ) + 1 := by positivity
    have hsqrt : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 hb
    have hsquare := Real.sq_sqrt hb.le
    have hs : Real.sqrt ((m : ℝ) + 1) ≤ (m : ℝ) + 1 := by
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      have hn := Real.sqrt_nonneg ((m : ℝ) + 1)
      nlinarith [sq_nonneg (m : ℝ)]
    have hi : 1 / ((m : ℝ) + 1) ≤ 1 / Real.sqrt ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le hsqrt hs
    have ht := inv_sqrt_succ_le (m : ℝ) (Nat.cast_nonneg _)
    push_cast
    linarith

/-- A sharpened finite p-series bound, with an explicit positive tail. -/
theorem sum_inv_mul_sqrt_le_tail (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc 1 m, (1 / ((i : ℝ) * Real.sqrt (i : ℝ))) ≤
      3 - 2 / Real.sqrt (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | @succ m hm ih =>
    rw [sum_Icc_succ_top (by omega)]
    have ht := inv_mul_sqrt_succ_le (m : ℝ) (by exact_mod_cast hm)
    push_cast
    simp only [div_eq_mul_inv, one_mul] at ih ht ⊢
    linarith

/-- The uniform finite inverse-three-halves bound used by the label count. -/
theorem sum_inv_mul_sqrt_le_three (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (1 / ((i : ℝ) * Real.sqrt (i : ℝ))) ≤ 3 := by
  by_cases hm : m = 0
  · subst m; simp
  have h := sum_inv_mul_sqrt_le_tail m (by omega)
  have hnonneg : 0 ≤ 2 / Real.sqrt (m : ℝ) := by positivity
  linarith

/-- The original half-grid numerator product has an elementary rational bound. -/
theorem half_grid_product_le (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, (1 - 1 / (2 * (j : ℝ)))^2 ≤
      1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega)]
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    have hm1 : 0 < 2 * (m : ℝ) + 1 := by positivity
    have hm2 : 0 < 2 * ((m : ℝ) + 1) := by positivity
    have hm3 : 0 < 2 * ((m : ℝ) + 1) + 1 := by positivity
    calc
      _ ≤ (1 / (2 * (m : ℝ) + 1)) * (1 - 1 / (2 * ((m + 1 : ℕ) : ℝ)))^2 :=
        mul_le_mul_of_nonneg_right ih (sq_nonneg _)
      _ ≤ _ := by
        push_cast
        field_simp
        nlinarith

end Extensions.ObservationLabelElementary
