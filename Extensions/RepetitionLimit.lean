import Extensions.RepetitionBridge
import Extensions.RepetitionUniversal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Ordered limits and finite-power rigidity for repetition

The eventual finite Gram estimate first controls a fixed finite power by
supermultiplicativity. The approximation error then tends to zero at fixed
block count, followed by the block count tending to infinity. A polynomial
cost cannot support a strict finite-power violation.
-/

noncomputable section
namespace Extensions.RepetitionLimit
open Filter Finset
open scoped Topology

/-- An eventual ratio bound already bounds each fixed finite increment. -/
theorem finite_of_eventual_ratio (a : ℕ → ℝ)
    (hpos : ∀ n, 0 < a n)
    (hmul : ∀ m n, a m * a n ≤ a (m + n)) (k : ℕ) (q : ℝ)
    (h : ∃ N, ∀ n, N ≤ n → a n ≤ q * a (n - k)) : a k ≤ q := by
  obtain ⟨N, hN⟩ := h
  have hu := hN (k + N) (Nat.le_add_left N k)
  rw [Nat.add_sub_cancel_left] at hu
  exact (mul_le_mul_iff_left₀ (hpos N)).mp ((hmul k N).trans hu)

/-- Lower bound along an actual arithmetic progression. -/
theorem powers_le_multiples (a : ℕ → ℝ) (hzero : a 0 = 1)
    (hpos : ∀ n, 0 ≤ a n)
    (hmul : ∀ m n, a m * a n ≤ a (m + n)) (n j : ℕ) :
    a n ^ j ≤ a (j * n) := by
  induction j with
  | zero => simp [hzero]
  | succ j ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_le_mul_of_nonneg_right ih (hpos n)).trans (hmul (j * n) n)

/-- A fixed polynomial overhead forces exact finite powers for a positive
supermultiplicative sequence. No logarithmic-growth premise is assumed. -/
theorem polynomial_rigidity (a : ℕ → ℝ) (hzero : a 0 = 1)
    (hpos : ∀ n, 0 < a n)
    (hmul : ∀ m n, a m * a n ≤ a (m + n)) (D : ℕ)
    (hbound : ∀ n, a n ≤ a 1 ^ n * (n + 1 : ℝ) ^ D) :
    ∀ n, a n = a 1 ^ n := by
  intro n
  have hlo : a 1 ^ n ≤ a n := by
    simpa using powers_le_multiples a hzero (fun n => (hpos n).le) hmul 1 n
  apply le_antisymm _ hlo
  by_contra hn
  have hgap : a 1 ^ n < a n := lt_of_not_ge hn
  let r := a n / a 1 ^ n
  have hr : 1 < r := (one_lt_div (pow_pos (hpos 1) n)).mpr hgap
  have hrpos : 0 < r := lt_trans zero_lt_one hr
  have hpoly (j : ℕ) : r ^ j ≤ (j * n + 1 : ℝ) ^ D := by
    have hb := (powers_le_multiples a hzero (fun n => (hpos n).le) hmul n j).trans
      (hbound (j * n))
    dsimp only [r]
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos (pow_pos (hpos 1) n) j)).mpr
    simpa only [Nat.cast_mul, ← pow_mul, Nat.mul_comm, mul_comm] using hb
  have hf : Tendsto (fun j : ℕ => (n + 1 : ℝ) ^ D * ((j : ℝ)^D / r^j))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt D hr).const_mul
      ((n + 1 : ℝ)^D)
  have he : ∀ᶠ j : ℕ in atTop,
      1 ≤ (n + 1 : ℝ) ^ D * ((j : ℝ)^D / r^j) := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hbase : (j * n + 1 : ℝ) ≤ (n + 1 : ℝ) * j := by nlinarith
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ j * n + 1) hbase D
    have hu := (hpoly j).trans hpow
    rw [mul_pow] at hu
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hrpos j)).mpr
    simpa only [one_mul] using hu
  have hz : (1 : ℝ) ≤ 0 := ge_of_tendsto hf he
  linarith

/-- The order of limits used in the paper, with all thresholds explicit:
first the approximation error tends to zero at fixed block count, then the
block count tends to infinity. The finite estimate is multiplied by the
residual value throughout. -/
theorem ordered_gram_limits {L : Type} [Fintype L]
    (a : ℕ → ℝ) (hpos : ∀ n, 0 < a n)
    (hmul : ∀ m n, a m * a n ≤ a (m + n))
    (k : ℕ) (P D : ℝ) (C J : L → ℝ) (hC : ∀ l, 0 ≤ C l)
    (hfinite : ∀ blocks : ℕ, 2 ≤ blocks → ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n ≤
        (P * ((1 - (blocks : ℝ)⁻¹) * (∏ l, Real.sqrt (C l ^ 2 + η * J l)) +
          (blocks : ℝ)⁻¹ * D)) * a (n - k)) :
    a k ≤ P * ∏ l, C l := by
  have hblock (blocks : ℕ) (hb : 2 ≤ blocks) :
      a k ≤ P * ((1 - (blocks : ℝ)⁻¹) * (∏ l, C l) + (blocks : ℝ)⁻¹ * D) := by
    have hc : Continuous (fun η : ℝ =>
        P * ((1 - (blocks : ℝ)⁻¹) * (∏ l, Real.sqrt (C l ^ 2 + η * J l)) +
          (blocks : ℝ)⁻¹ * D)) := by fun_prop
    have ht := (hc.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have he (t : ℕ) : a k ≤
        P * ((1 - (blocks : ℝ)⁻¹) *
          (∏ l, Real.sqrt (C l ^ 2 + (1 / (t + 1 : ℝ)) * J l)) +
          (blocks : ℝ)⁻¹ * D) :=
      finite_of_eventual_ratio a hpos hmul k _
        (hfinite blocks hb (1 / (t + 1 : ℝ)) (by positivity))
    have hh := ge_of_tendsto' ht he
    simpa only [zero_mul, add_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (hC _)] using hh
  have hi : Tendsto (fun m : ℕ => (((m + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
  have hc : Continuous (fun x : ℝ => P * ((1 - x) * (∏ l, C l) + x * D)) :=
    by fun_prop
  have ht := (hc.tendsto 0).comp hi
  have hh := ge_of_tendsto' ht (fun m => hblock (m + 2) (by omega))
  simpa only [sub_zero, one_mul, zero_mul, add_zero] using hh

/-- A coarse integer polynomial suffices for the limiting covariance cost. -/
theorem covariance_cost_polynomial {L : Type} [Fintype L]
    (H : L → Type) [∀ l, Fintype (H l)] [∀ l, Nonempty (H l)] (k : ℕ) :
    (∏ l, Real.sqrt (RepetitionUniversal.covarianceCost (Fin k) (H l))) *
      (∏ l, RepetitionUniversal.covarianceCost (Fin k) (H l)) ≤
      (k + 1 : ℝ) ^ (2 * ∑ l, Fintype.card (H l) * Fintype.card (H l)) := by
  classical
  let C (l : L) := RepetitionUniversal.covarianceCost (Fin k) (H l)
  have hone (l : L) : 1 ≤ C l :=
    RepetitionSymmetric.one_le_projector_trace
  have hnonneg (l : L) : 0 ≤ C l := le_trans zero_le_one (hone l)
  have hprod : 0 ≤ ∏ l, C l := Finset.prod_nonneg (fun l _ => hnonneg l)
  have hs : (∏ l, Real.sqrt (C l)) ≤ ∏ l, C l := by
    apply Finset.prod_le_prod (fun l _ => Real.sqrt_nonneg (C l))
    intro l _
    exact Real.sqrt_le_self_iff.mpr (Or.inr (hone l))
  have hb : (∏ l, C l) ≤
      (k + 1 : ℝ) ^ (∑ l, Fintype.card (H l) * Fintype.card (H l)) := by
    calc
      (∏ l, C l) ≤ ∏ l, (k + 1 : ℝ) ^ (Fintype.card (H l) * Fintype.card (H l)) := by
        apply Finset.prod_le_prod (fun l _ => hnonneg l)
        intro l _
        simpa only [C, Fintype.card_fin] using
          (RepetitionUniversal.covarianceCost_le_polynomial (I := Fin k) (A := H l))
      _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
  calc
    (∏ l, Real.sqrt (C l)) * (∏ l, C l) ≤ (∏ l, C l) * (∏ l, C l) :=
      mul_le_mul_of_nonneg_right hs hprod
    _ = (∏ l, C l) ^ 2 := (pow_two _).symm
    _ ≤ ((k + 1 : ℝ) ^ (∑ l, Fintype.card (H l) * Fintype.card (H l))) ^ 2 :=
      pow_le_pow_left₀ hprod hb 2
    _ = _ := by rw [← pow_mul, Nat.mul_comm]

/-- The actual universal-covariance constants and the finite Gram estimate
imply exact powers. The only remaining analytical input is the displayed
finite estimate, with its approximation threshold uniform in n. -/
theorem exact_powers_of_finite_gram {L : Type} [Fintype L]
    (H : L → Type) [∀ l, Fintype (H l)] [∀ l, Nonempty (H l)]
    (a : ℕ → ℝ) (hzero : a 0 = 1) (hpos : ∀ n, 0 < a n)
    (hmul : ∀ m n, a m * a n ≤ a (m + n))
    (J : ℕ → L → ℝ) (D : ℕ → ℝ)
    (hfinite : ∀ k : ℕ, 0 < k → ∀ blocks : ℕ, 2 ≤ blocks → ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n ≤
        ((a 1 ^ k * ∏ l, Real.sqrt (RepetitionUniversal.covarianceCost (Fin k) (H l))) *
          ((1 - (blocks : ℝ)⁻¹) *
            (∏ l, Real.sqrt ((RepetitionUniversal.covarianceCost (Fin k) (H l)) ^ 2 +
              η * J k l)) + (blocks : ℝ)⁻¹ * D k)) * a (n - k)) :
    ∀ n, a n = a 1 ^ n := by
  classical
  apply polynomial_rigidity a hzero hpos hmul
    (2 * ∑ l, Fintype.card (H l) * Fintype.card (H l))
  intro k
  by_cases hk : k = 0
  · simp [hk, hzero]
  have hh := ordered_gram_limits a hpos hmul k
    (a 1 ^ k * ∏ l, Real.sqrt (RepetitionUniversal.covarianceCost (Fin k) (H l)))
    (D k) (fun l => RepetitionUniversal.covarianceCost (Fin k) (H l)) (J k)
    (fun l => (RepetitionUniversal.covarianceCost_pos (Fin k) (H l)).le)
    (hfinite k (Nat.pos_of_ne_zero hk))
  rw [mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (covariance_cost_polynomial H k)
    (pow_nonneg (hpos 1).le k))

#print axioms ordered_gram_limits
#print axioms polynomial_rigidity
#print axioms exact_powers_of_finite_gram

end Extensions.RepetitionLimit
