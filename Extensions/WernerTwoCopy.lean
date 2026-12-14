import Extensions.Third
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite ingredients of the Werner two-copy calculation

The matrix inequality is valid for every finite complex square matrix.
The remaining statements solve the scalar relaxation after the quantum
contractions have been identified with r, f1, and f2. That reshaping and
marginal identification, the physical endpoint constructions, and the
asymptotic relative-entropy interpretation are separate proof obligations.
-/

open scoped BigOperators
open Matrix

namespace Extensions
namespace WernerTwoCopy

/-- The trace-versus-Hilbert--Schmidt bound, with unnormalized trace. -/
theorem trace_hilbert_schmidt {D : Type} [Fintype D] [DecidableEq D]
    (C : Matrix D D ℂ) :
    ‖C.trace‖ ^ 2 ≤ (Fintype.card D : ℝ) * ∑ i, ∑ j, ‖C i j‖ ^ 2 := by
  have h := Third.trace_cauchy C (1 : Matrix D D ℂ)
  simp only [Matrix.conjTranspose_one, Matrix.mul_one] at h
  have hid : Third.rt (1 : Matrix D D ℂ) = (Fintype.card D : ℝ) := by
    simp [Third.rt]
  rw [hid, Third.rt_sq] at h
  simpa only [Fintype.sum_prod_type, mul_comm] using h

/-- Scalar two-copy acceptance after the swap contractions are evaluated. -/
def acceptance (A B r f1 f2 : ℝ) : ℝ :=
  A ^ 2 - A * B * (f1 + f2) + B ^ 2 * r

/-- The exact upper value of the scalar relaxation used for the Werner
    two-copy formula. All dimension-dependent assumptions are explicit. -/
theorem scalar_upper {A B d r f1 f2 : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hd : 0 < d)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hf1 : r / d ≤ f1) (hf2 : r / d ≤ f2) :
    acceptance A B r f1 f2 ≤ max (A ^ 2) (A ^ 2 - 2 * A * B / d + B ^ 2) := by
  let endpoint := A ^ 2 - 2 * A * B / d + B ^ 2
  let bound := max (A ^ 2) endpoint
  have hsum : 2 * r / d ≤ f1 + f2 := by
    calc
      2 * r / d = r / d + r / d := by ring
      _ ≤ f1 + f2 := add_le_add hf1 hf2
  have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg hA hB)
  have hfirst : acceptance A B r f1 f2 ≤ (1 - r) * A ^ 2 + r * endpoint := by
    dsimp [acceptance]
    calc
      A ^ 2 - A * B * (f1 + f2) + B ^ 2 * r ≤
          A ^ 2 - A * B * (2 * r / d) + B ^ 2 * r := by linarith only [hmul]
      _ = (1 - r) * A ^ 2 + r * endpoint := by dsimp [endpoint]; ring
  have hleft := mul_le_mul_of_nonneg_left (le_max_left (A ^ 2) endpoint)
    (sub_nonneg.mpr hr1)
  have hright := mul_le_mul_of_nonneg_left (le_max_right (A ^ 2) endpoint) hr0
  change acceptance A B r f1 f2 ≤ bound
  calc
    _ ≤ (1 - r) * A ^ 2 + r * endpoint := hfirst
    _ ≤ (1 - r) * bound + r * bound := add_le_add hleft hright
    _ = bound := by ring

/-- The scalar bound is attained at one of its two feasible endpoints.
    This theorem makes no claim that an arbitrary physical model realizes
    those endpoints; that is the separate product/Bell-vector construction. -/
theorem scalar_attained (A B d : ℝ) (_hd : 0 < d) :
    ∃ r f1 f2 : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r / d ≤ f1 ∧ r / d ≤ f2 ∧
      acceptance A B r f1 f2 = max (A ^ 2) (A ^ 2 - 2 * A * B / d + B ^ 2) := by
  by_cases h : A ^ 2 - 2 * A * B / d + B ^ 2 ≤ A ^ 2
  · refine ⟨0, 0, 0, by norm_num, by norm_num, by simp, by simp, ?_⟩
    simp [acceptance, max_eq_left h]
  · refine ⟨1, 1 / d, 1 / d, by norm_num, by norm_num, le_rfl, le_rfl, ?_⟩
    rw [max_eq_right (le_of_lt (lt_of_not_ge h))]
    dsimp [acceptance]
    ring

/-- Below the switch, the uncorrelated scalar endpoint is optimal. -/
theorem first_branch {A B d : ℝ} (hB : 0 ≤ B) (h : B ≤ 2 * A / d) :
    max (A ^ 2) (A ^ 2 - 2 * A * B / d + B ^ 2) = A ^ 2 := by
  apply max_eq_left
  have hp := mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr h)
  simp only [div_eq_mul_inv] at hp ⊢
  nlinarith only [hp]

/-- Above the switch, the r=1 scalar endpoint is optimal. -/
theorem second_branch {A B d : ℝ} (hB : 0 ≤ B) (h : 2 * A / d ≤ B) :
    max (A ^ 2) (A ^ 2 - 2 * A * B / d + B ^ 2) =
      A ^ 2 - 2 * A * B / d + B ^ 2 := by
  apply max_eq_right
  have hp := mul_nonneg hB (sub_nonneg.mpr h)
  simp only [div_eq_mul_inv] at hp ⊢
  nlinarith only [hp]

/-- For A=(z+1)/2 and B=(z-1)/2, the switch B/A=2/d occurs
    at z=(d+2)/(d-2). Taking z=exp(v) gives the tilted-test threshold. -/
theorem tilt_switch {d : ℝ} (hd : 2 < d) (z : ℝ) :
    (z - 1) / 2 ≤ 2 * ((z + 1) / 2) / d ↔ z ≤ (d + 2) / (d - 2) := by
  have hd0 : 0 < d := lt_trans (by norm_num) hd
  have hd2 : 0 < d - 2 := sub_pos.mpr hd
  rw [le_div_iff₀ hd0, le_div_iff₀ hd2]
  constructor <;> intro h <;> nlinarith

/-- The exact ratio at the positive switch, without an exponential notation. -/
theorem ratio_switch {A B d : ℝ} (hA : 0 < A) :
    B = 2 * A / d ↔ B / A = 2 / d := by
  rw [div_eq_iff (ne_of_gt hA)]
  have he : 2 * A / d = 2 / d * A := by ring
  rw [he]

end WernerTwoCopy

end Extensions
