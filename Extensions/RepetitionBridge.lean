import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The asymptotic-to-finite step in the repetition argument

The main tensor proof first seeks an asymptotic exponential upper bound for
positive, supermultiplicative optima. This module checks the final logical
step: such an upper bound at the one-copy value forces exact equality at
every finite copy count. It does NOT prove the Ramsey, covariance, or Gram
estimates that would supply the asymptotic premise.

The premise is stated with epsilon and an eventual cutoff. This avoids
hiding the order of quantifiers in a limit or a limsup convention.
-/

namespace Extensions
namespace RepetitionBridge

/-- Superadditivity implies the bound along every arithmetic progression. -/
theorem multiples_lower (f : ℕ → ℝ) (hzero : f 0 = 0)
    (hadd : ∀ m n, f m + f n ≤ f (m + n)) (n k : ℕ) :
    (k : ℝ) * f n ≤ f (k * n) := by
  induction k with
  | zero => simp [hzero]
  | succ k ih =>
    simp only [Nat.succ_mul, Nat.cast_add, Nat.cast_one]
    calc
      ((k : ℝ) + 1) * f n = (k : ℝ) * f n + f n := by ring
      _ ≤ f (k * n) + f n := add_le_add ih (le_refl (f n))
      _ ≤ f (k * n + n) := hadd _ _

/-- An asymptotic linear upper bound at the one-copy slope determines every
    finite value of a superadditive sequence. -/
theorem superadditive_rigidity (f : ℕ → ℝ) (hzero : f 0 = 0)
    (hadd : ∀ m n, f m + f n ≤ f (m + n))
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      f n ≤ (n : ℝ) * (f 1 + ε)) :
    ∀ n : ℕ, f n = (n : ℝ) * f 1 := by
  intro n
  have hlower : (n : ℝ) * f 1 ≤ f n := by
    simpa using multiples_lower f hzero hadd 1 n
  apply le_antisymm _ hlower
  by_cases hn : n = 0
  · simp [hn, hzero]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
    by_contra hupper
    have hgap : 0 < f n - (n : ℝ) * f 1 := sub_pos.mpr (lt_of_not_ge hupper)
    let ε : ℝ := (f n - (n : ℝ) * f 1) / (2 * (n : ℝ))
    have heps : 0 < ε := div_pos hgap (by positivity)
    obtain ⟨N, hN⟩ := hgrowth ε heps
    have hsize : N ≤ (N + 1) * n := by
      calc
        N ≤ N + 1 := Nat.le_succ N
        _ = (N + 1) * 1 := by simp
        _ ≤ (N + 1) * n := Nat.mul_le_mul_left _ hnpos
    have hup := hN ((N + 1) * n) hsize
    have hlo := multiples_lower f hzero hadd n (N + 1)
    have hk : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have heq : 2 * (n : ℝ) * ε = f n - (n : ℝ) * f 1 := by
      dsimp [ε]
      field_simp
    have hgap' : 0 < (N + 1 : ℕ) * ((n : ℝ) * ε) := by positivity
    push_cast at hup hlo
    nlinarith

/-- Multiplicative form. Positivity includes the zero-fold value, fixed to
    one. The eventual premise is a logarithmic exponential-growth bound. -/
theorem supermultiplicative_rigidity (a : ℕ → ℝ) (hzero : a 0 = 1)
    (hpos : ∀ n, 0 < a n)
    (hmul : ∀ m n, a m * a n ≤ a (m + n))
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.log (a n) ≤ (n : ℝ) * (Real.log (a 1) + ε)) :
    ∀ n : ℕ, a n = (a 1) ^ n := by
  have hlogadd : ∀ m n, Real.log (a m) + Real.log (a n) ≤ Real.log (a (m + n)) := by
    intro m n
    rw [← Real.log_mul (ne_of_gt (hpos m)) (ne_of_gt (hpos n))]
    exact Real.log_le_log (mul_pos (hpos m) (hpos n)) (hmul m n)
  have heq := superadditive_rigidity (fun n => Real.log (a n)) (by simp [hzero])
    hlogadd hgrowth
  intro n
  apply Real.log_injOn_pos (hpos n) (pow_pos (hpos 1) n)
  simpa only [Real.log_pow] using heq n

end RepetitionBridge

end Extensions
