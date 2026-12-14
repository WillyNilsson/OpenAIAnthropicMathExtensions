import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform arithmetic constants for the label-count lower bound

This module converts the finite moment inequalities into the explicit
absolute lower constant 1/2048. The moment inequalities are hypotheses here;
the final label theorem must derive them from the actual finite family.
-/

namespace Extensions.ObservationLabelLowerArithmetic

theorem floor_quarter_pos {k : ℕ} (hk : 4 ≤ k) : 1 ≤ k / 4 := by omega

theorem floor_quarter_degree {k : ℕ} : 4 * (k / 4) ≤ k := by omega

theorem eight_mul_floor_quarter {k : ℕ} (hk : 4 ≤ k) : k ≤ 8 * (k / 4) := by omega

theorem cubic_lower_of_floor_bound {k : ℕ} {N b δ : ℝ}
    (hk : 4 ≤ k) (hN : 0 ≤ N) (hb : 0 < b) (hδ : 0 < δ)
    (hbδ : b ≤ δ) (hδmax : δ ≤ 1 / 4)
    (hbound : (1 - 2 * b)^2 ≤ N * b^2 / (k / 4 : ℕ)^3) :
    (k : ℝ)^3 / (2048 * δ^2) ≤ N := by
  have hh : (0 : ℝ) < (k / 4 : ℕ) := by
    exact_mod_cast (show 0 < k / 4 by omega)
  have hh3 : (0 : ℝ) < (k / 4 : ℕ)^3 := pow_pos hh 3
  have hmass : (1 / 4 : ℝ) ≤ (1 - 2 * b)^2 := by
    have : b ≤ 1 / 4 := hbδ.trans hδmax
    nlinarith [sq_nonneg (b - 1 / 4)]
  have hprod := (le_div_iff₀ hh3).mp hbound
  have hprod' := mul_le_mul_of_nonneg_right hmass hh3.le
  have hb2 : b^2 ≤ δ^2 := by nlinarith
  have hscale := mul_le_mul_of_nonneg_left hb2 hN
  have hfloor : (k : ℝ) ≤ 8 * (k / 4 : ℕ) := by
    exact_mod_cast eight_mul_floor_quarter hk
  have hcube : (k : ℝ)^3 ≤ 512 * (k / 4 : ℕ)^3 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg k) hfloor 3
    nlinarith [this]
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2048) (sq_pos_of_pos hδ))).mpr
  nlinarith

theorem cubic_lower_at_three {N b δ : ℝ}
    (hN : 0 ≤ N) (hb : 0 < b) (hδ : 0 < δ)
    (hbδ : b ≤ δ) (hδmax : δ ≤ 1 / 4)
    (hbound : (1 - b)^2 ≤ N * b^2) :
    (3 : ℝ)^3 / (2048 * δ^2) ≤ N := by
  have hmass : (1 / 4 : ℝ) ≤ (1 - b)^2 := by
    have : b ≤ 1 / 4 := hbδ.trans hδmax
    nlinarith [sq_nonneg (b - 1 / 4)]
  have hb2 : b^2 ≤ δ^2 := by nlinarith
  have hscale := mul_le_mul_of_nonneg_left hb2 hN
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2048) (sq_pos_of_pos hδ))).mpr
  norm_num
  nlinarith

end Extensions.ObservationLabelLowerArithmetic
