import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Original transfer lemmas for the Alpöge research project.

These lemmas make an arithmetic cancellation bound into explicit cutoffs.
The upstream number-field theorem is an explicit hypothesis, not an axiom
silently introduced into this file. This file does not reverify that theorem.

Mathematical work: ChatGPT, under the direction of Willy Nilsson.
-/

namespace AlpogeResearch

/-- `Z n` denotes a nontrivial cancellation at index `n`.
`H n` bounds the total logarithmic height of its variable coefficients. -/
def CancellationBound (Z : ℕ → Prop) (H : ℕ → ℝ) (δ C D : ℝ) : Prop :=
  ∀ n : ℕ, Z n → δ * (n : ℝ) ≤ C * H n + D

/-- A sublinear-height modulus supplies the first hypothesis; the second
inequality absorbs the fixed arithmetic cost. -/
theorem zero_free_at_small_height
    {Z : ℕ → Prop} {H : ℕ → ℝ} {δ C D : ℝ} {n : ℕ}
    (hcancel : CancellationBound Z H δ C D)
    (hsmall : 2 * C * H n ≤ δ * (n : ℝ))
    (hlarge : 2 * D < δ * (n : ℝ)) : ¬ Z n := by
  intro hz
  have h := hcancel n hz
  nlinarith

/-- Exact linear-envelope cutoff, without division or rounding conventions. -/
theorem zero_index_bound_linear
    {Z : ℕ → Prop} {H : ℕ → ℝ} {δ C D a b : ℝ} {n : ℕ}
    (hcancel : CancellationBound Z H δ C D) (hC : 0 ≤ C)
    (henv : H n ≤ a * (n : ℝ) + b) (hz : Z n) :
    (δ - C * a) * (n : ℝ) ≤ C * b + D := by
  have h := hcancel n hz
  have he := mul_le_mul_of_nonneg_left henv hC
  nlinarith

/-- Young's inequality converts a square-root height bound into a polynomial
inequality for every possible zero index. -/
theorem zero_index_bound_sqrt
    {Z : ℕ → Prop} {H : ℕ → ℝ} {δ C D a b : ℝ} {n : ℕ}
    (hcancel : CancellationBound Z H δ C D) (hδ : 0 < δ) (hC : 0 ≤ C)
    (henv : H n ≤ a * Real.sqrt (n : ℝ) + b) (hz : Z n) :
    δ ^ 2 * (n : ℝ) ≤ (C * a) ^ 2 + 2 * δ * (C * b + D) := by
  have h := hcancel n hz
  have he := mul_le_mul_of_nonneg_left henv hC
  have hmain : δ * (n : ℝ) ≤ C * a * Real.sqrt (n : ℝ) + (C * b + D) := by
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hmain (le_of_lt hδ)
  have hsqrt := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hsqrtmul : δ ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 = δ ^ 2 * (n : ℝ) :=
    congrArg (fun x : ℝ => δ ^ 2 * x) hsqrt
  nlinarith [sq_nonneg (δ * Real.sqrt (n : ℝ) - C * a)]

/-- A convenient elementary logarithm envelope. -/
theorem log_succ_le_two_sqrt (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hs := Real.sqrt_nonneg (n : ℝ)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hp : 0 < 1 + Real.sqrt (n : ℝ) := by linarith
  have harg : (n : ℝ) + 1 ≤ (1 + Real.sqrt (n : ℝ)) ^ 2 := by nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < (n : ℝ) + 1) harg
  rw [Real.log_pow] at hlog
  have hlin := Real.log_le_sub_one_of_pos hp
  norm_num at hlog
  linarith

/-- Explicit cutoff for coefficient heights bounded by
`a sqrt(n) + b log(n+1) + c`. -/
theorem zero_index_bound_sqrt_log
    {Z : ℕ → Prop} {H : ℕ → ℝ} {δ C D a b c : ℝ} {n : ℕ}
    (hcancel : CancellationBound Z H δ C D) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hb : 0 ≤ b)
    (henv : H n ≤ a * Real.sqrt (n : ℝ) + b * Real.log ((n : ℝ) + 1) + c)
    (hz : Z n) :
    δ ^ 2 * (n : ℝ) ≤ (C * (a + 2 * b)) ^ 2 + 2 * δ * (C * c + D) := by
  have hl := mul_le_mul_of_nonneg_left (log_succ_le_two_sqrt n) hb
  have he : H n ≤ (a + 2 * b) * Real.sqrt (n : ℝ) + c := by nlinarith
  exact zero_index_bound_sqrt hcancel hδ hC he hz

/-- The strict complementary inequality is a zero-freeness certificate. -/
theorem zero_free_sqrt_log
    {Z : ℕ → Prop} {H : ℕ → ℝ} {δ C D a b c : ℝ} {n : ℕ}
    (hcancel : CancellationBound Z H δ C D) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hb : 0 ≤ b)
    (henv : H n ≤ a * Real.sqrt (n : ℝ) + b * Real.log ((n : ℝ) + 1) + c)
    (hlarge : (C * (a + 2 * b)) ^ 2 + 2 * δ * (C * c + D) < δ ^ 2 * (n : ℝ)) :
    ¬ Z n := by
  intro hz
  exact (not_le_of_gt hlarge) (zero_index_bound_sqrt_log hcancel hδ hC hb henv hz)

#print axioms zero_free_at_small_height
#print axioms zero_index_bound_linear
#print axioms zero_index_bound_sqrt
#print axioms log_succ_le_two_sqrt
#print axioms zero_index_bound_sqrt_log
#print axioms zero_free_sqrt_log

end AlpogeResearch
