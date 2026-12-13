import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-! Exact integer comparisons at the parity threshold of the resource
with perfectly anticorrelated terminal fluctuations. All arithmetic
is checked by the kernel without native reduction. -/
namespace Extensions.Parity
open Finset

def count (n : ℕ) := ∑ k ∈ range (n+1), n.choose k * 2^min k (n-k)

def row (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | k+1 =>
    let prev := row n k
    let x := prev.1 * (n-k)/(k+1)
    (x,prev.2 + x * 2^min (k+1) (n-(k+1)))

theorem partial_sum (n k : ℕ) :
    (row n k).1 = n.choose k ∧
    (row n k).2 = ∑ i ∈ range (k+1), n.choose i * 2^min i (n-i) := by
  induction k with
  | zero => simp [row]
  | succ k ih =>
    rw [row, sum_range_succ]
    simp only [ih.1, ih.2, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]
    trivial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem crossing :
    100 * 186 * count 186 ^ 2 < 529 * 2^(3*186) ∧
    529 * 2^(3*188) < 100 * 188 * count 188 ^ 2 := by
  unfold count
  rw [← (partial_sum 186 186).2, ← (partial_sum 188 188).2]
  decide +kernel

/-- At fixed offset from the middle, the squared binomial mass
multiplied by n increases on every parity subsequence. -/
theorem center_ratio (n k : ℕ) :
    4 * (n-k) * k ≤ n^2 ∧ n * (n+2) < (n+1)^2 := by
  have b : n * (n+2) < (n+1)^2 := by nlinarith
  by_cases hk : k ≤ n
  · have eq : n-k+k=n := Nat.sub_add_cancel hk
    have c := sq_nonneg (((n-k:ℕ) : ℤ) - k)
    constructor
    · zify
      nlinarith [congrArg (fun x : ℤ => x^2) (show ((n-k:ℕ) : ℤ) + k = n by exact_mod_cast eq)]
    exact b
  rw [Nat.sub_eq_zero_of_le (by omega : n ≤ k)]
  simp [b]


/-- The binomial terms aligned at fixed offset grow at least at this
rate. The extra endpoint terms are not needed for the estimate. -/
theorem binomial_step (n k : ℕ) :
    4 * (n+1)*n.choose k ≤ (n+2)*(n+2).choose (k+1) := by
  have eq : (n+2) * ((n+1) * n.choose k) =
      (n+2).choose (k+1) * (n+2-(k+1)) * (k+1) := by
    rw [Nat.add_one_mul_choose_eq,← mul_assoc,
        mul_comm (n+2) ((n+1).choose (k+1)),Nat.choose_mul_succ_eq]
  have h := Nat.mul_le_mul_left ((n+2).choose (k+1)) (center_ratio (n+2) (k+1)).1
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+2 by omega)
  calc
    _ = 4*((n+2)*((n+1)*n.choose k)) := by ring
    _ = (n+2).choose (k+1) * (4*(n+2-(k+1))*(k+1)) := by rw [eq]; ring
    _ ≤ _ := by convert h using 1; ring

theorem row_growth (n : ℕ) : 8*(n+1)*count n ≤ (n+2)*count (n+2) := by
  unfold count
  rw [mul_sum,mul_sum]
  let term (j : ℕ) := (n+2) * ((n+2).choose j * 2^min j (n+2-j))
  calc
    _ ≤ ∑ k ∈ range (n+1), term (k+1) := by
      apply sum_le_sum
      intro k hk
      have m : min (k+1) (n+2-(k+1)) = min k (n-k)+1 := by
        have := mem_range.mp hk
        omega
      dsimp only [term]
      rw [m,pow_succ]
      nlinarith only [Nat.mul_le_mul_right (2^min k (n-k)) (binomial_step n k)]
    _ ≤ ∑ j ∈ range (n+2+1),term j := by
      rw [sum_range_succ _ (n+2),sum_range_succ' _ (n+1)]
      omega

/-- Monotonicity of the squared normalized rank on each parity. -/
theorem normalized_growth (n : ℕ) : 64*n*(count n)^2 < (n+2)*(count (n+2))^2 := by
  have pos : 0 < count n := by
    unfold count
    rw [sum_range_succ']
    simp
  have h := Nat.pow_le_pow_left (row_growth n) 2
  have t := Nat.mul_lt_mul_of_pos_right (center_ratio n 0).2
    (pow_pos pos 2)
  apply Nat.lt_of_mul_lt_mul_left (a := n+2)
  nlinarith only [h,t]

end Extensions.Parity
