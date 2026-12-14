import Extensions.RepetitionEffectBound
import Extensions.RepetitionLaw
import Extensions.RepetitionMeasurement

/-!
# The half-exponent law for the original binary tests

The probability distribution is the literal Born distribution of separate
measurements on each copy. The input may correlate all copies inside a
laboratory and may mix product inputs across the laboratories.
-/

noncomputable section
namespace Extensions.RepetitionTail

open Matrix Finset RepetitionGram RepetitionPolar RepetitionOperational
open RepetitionEffectBound RepetitionPurification RepetitionLaw
open RepetitionPrefactor RepetitionTensorPower RepetitionMeasurement
open scoped Classical MatrixOrder ComplexOrder Kronecker

/-- Binary relative entropy with natural logarithms. Endpoint statements
separately specify the zero-reference-probability case. -/
def binaryRelativeEntropy (t s : ℝ) : ℝ :=
  t * Real.log (t / s) + (1 - t) * Real.log ((1 - t) / (1 - s))

/-- The nonnegative tilt used for the finite upper-tail bound. -/
def chernoffTilt (t s : ℝ) : ℝ :=
  Real.log (t * (1 - s) / (s * (1 - t))) / 2

theorem chernoffTilt_nonneg (s t : ℝ) (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    0 ≤ chernoffTilt t s := by
  have hden : 0 < s * (1 - t) := mul_pos hs (sub_pos.mpr ht)
  have hr : 1 < t * (1 - s) / (s * (1 - t)) := by
    apply (lt_div_iff₀ hden).mpr
    nlinarith
  exact div_nonneg (Real.log_nonneg hr.le) (by norm_num)

/-- Exact evaluation at the displayed finite Chernoff tilt; no limiting
optimization or unproved extremum formula is assumed. -/
theorem chernoff_evaluation (s t : ℝ) (hs : 0 < s) (hst : s < t) (ht : t < 1) (n : ℕ) :
    Real.exp (-chernoffTilt t s * n * t) *
      (Real.sqrt (1 + (Real.exp (2 * chernoffTilt t s) - 1) * s)) ^ n =
        Real.exp (-(n : ℝ) / 2 * binaryRelativeEntropy t s) := by
  have hs1 : 0 < 1 - s := sub_pos.mpr (hst.trans ht)
  have ht0 : 0 < t := hs.trans hst
  have ht1 : 0 < 1 - t := sub_pos.mpr ht
  have hr : 0 < t * (1 - s) / (s * (1 - t)) :=
    div_pos (mul_pos ht0 hs1) (mul_pos hs ht1)
  have he : Real.exp (2 * chernoffTilt t s) = t * (1 - s) / (s * (1 - t)) := by
    unfold chernoffTilt
    rw [show 2 * (Real.log (t * (1 - s) / (s * (1 - t))) / 2) =
      Real.log (t * (1 - s) / (s * (1 - t))) by ring, Real.exp_log hr]
  have ha : 1 + (t * (1 - s) / (s * (1 - t)) - 1) * s = (1 - s) / (1 - t) := by
    field_simp
    ring
  have hA : 0 < (1 - s) / (1 - t) := div_pos hs1 ht1
  rw [he, ha, ← Real.exp_log (Real.sqrt_pos.mpr hA), ← Real.exp_nat_mul,
    ← Real.exp_add, Real.log_sqrt hA.le]
  congr 1
  simp only [chernoffTilt, binaryRelativeEntropy,
    Real.log_div (ne_of_gt ht0) (ne_of_gt hs),
    Real.log_div (ne_of_gt ht1) (ne_of_gt hs1),
    Real.log_div (ne_of_gt hs1) (ne_of_gt ht1),
    Real.log_div (ne_of_gt (mul_pos ht0 hs1)) (ne_of_gt (mul_pos hs ht1)),
    Real.log_mul (ne_of_gt ht0) (ne_of_gt hs1),
    Real.log_mul (ne_of_gt hs) (ne_of_gt ht1)]
  ring

/-- The finite binary relative-entropy endpoint at complete success. -/
theorem sqrt_pow_eq_entropy_one (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (Real.sqrt s) ^ n = Real.exp (-(n : ℝ) / 2 * binaryRelativeEntropy 1 s) := by
  rw [← Real.exp_log (Real.sqrt_pos.mpr hs), ← Real.exp_nat_mul, Real.log_sqrt hs.le]
  simp only [binaryRelativeEntropy, sub_self, zero_mul, add_zero, one_mul,
    one_div, Real.log_inv]
  congr 1
  ring

section Operators
variable {L : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- The actual two-copy control value of an effect is at most the square
root of its physical single-copy support. -/
theorem pairValue_effect_le (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) : pairValue M ≤ Real.sqrt (support M) :=
  Real.sqrt_le_sqrt (support_pair_le_effect M hM0 hM1)

/-- The half-exponent all-success bound, with zero and zero-copy cases included. -/
theorem support_repetition_half (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (n : ℕ) :
    support (copies (K := Fin n) M) ≤ (Real.sqrt (support M)) ^ n :=
  (support_copies_le_pairValue M hM0 n).trans
    (pow_le_pow_left₀ (pairValue_nonneg _) (pairValue_effect_le M hM0 hM1) n)

/-- The all-success score of every actual grouped separable input. -/
theorem separable_repetition_half (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (n : ℕ)
    {ρ : Matrix (∀ l, Fin n → H l) (∀ l, Fin n → H l) ℂ}
    (hρ : ρ ∈ separableStates) :
    Third.rt (ρ * copies (K := Fin n) M) ≤ (Real.sqrt (support M)) ^ n :=
  (separable_score_le_support _ hρ).trans (support_repetition_half M hM0 hM1 n)

/-- The original effect's affine moment observable satisfies the exact
squared domination used in the half-exponent argument. -/
theorem effect_affine_square_le (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (c : ℝ) :
    (1 + c • M) * (1 + c • M) ≤ 1 + (2 * c + c ^ 2) • M := by
  have hp := (Matrix.le_iff.mp (effect_square_le M hM0 hM1)).smul (sq_nonneg c)
  apply Matrix.le_iff.mpr
  convert hp using 1
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  module

/-- Nonnegative tilting leaves the actual moment observable positive. -/
theorem tilted_nonneg (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : 0 ≤ M) (u : ℝ) (hu : 0 ≤ u) : 0 ≤ tilted M u := by
  apply add_nonneg zero_le_one
  exact (hM.posSemidef.smul (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hu))).nonneg

/-- Exact domination by the observable with twice the exponential tilt. -/
theorem tilted_square_le (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (u : ℝ) :
    tilted M u * tilted M u ≤ tilted M (2 * u) := by
  have he : 2 * (Real.exp u - 1) + (Real.exp u - 1) ^ 2 = Real.exp (2 * u) - 1 := by
    rw [two_mul u, Real.exp_add]
    ring
  simpa only [tilted, he] using effect_affine_square_le M hM0 hM1 (Real.exp u - 1)

/-- The two-copy control value of the tilted original measurement is bounded
by the square root of the single-copy Bernoulli moment at twice the tilt. -/
theorem tilted_pairValue_le (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (u : ℝ) (hu : 0 ≤ u) :
    pairValue (tilted M u) ≤
      Real.sqrt (1 + (Real.exp (2 * u) - 1) * support M) := by
  apply Real.sqrt_le_sqrt
  exact (support_pair_le_square _ (tilted_nonneg M hM0 u hu)).trans
    ((support_mono (tilted_square_le M hM0 hM1 u)).trans
      (support_affine_le M (Real.exp (2 * u) - 1)
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) hu)))))

/-- Moment bound for the literal joint outcome distribution of the unmodified tests. -/
theorem moment_bound (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (n : ℕ)
    {ρ : Matrix (∀ l, Fin n → H l) (∀ l, Fin n → H l) ℂ}
    (hρ : ρ ∈ separableStates) (u : ℝ) (hu : 0 ≤ u) :
    (∑ y : Fin n → Bool, probability M ρ y * Real.exp (u * successCount y)) ≤
      (Real.sqrt (1 + (Real.exp (2 * u) - 1) * support M)) ^ n := by
  rw [moment_identity]
  exact (separable_repetition_bound _ (tilted_nonneg M hM0 u hu) n hρ).trans
    (pow_le_pow_left₀ (pairValue_nonneg _) (tilted_pairValue_le M hM0 hM1 u hu) n)

/-- Finite Chernoff bound with every nonnegative tilt available for optimization. -/
theorem tail_chernoff (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (n : ℕ)
    {ρ : Matrix (∀ l, Fin n → H l) (∀ l, Fin n → H l) ℂ}
    (hρ : ρ ∈ separableStates) (t u : ℝ) (hu : 0 ≤ u) :
    tailProbability M ρ t ≤ Real.exp (-u * n * t) *
      (Real.sqrt (1 + (Real.exp (2 * u) - 1) * support M)) ^ n := by
  have h := tail_le_moment M hM0 hM1 ρ (separableStates_density hρ).1 t u hu
  simp only [Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_left (moment_bound M hM0 hM1 n hρ u hu)
    (Real.exp_pos _).le)

/-- The same all-success bound in the manuscript's real-power notation. -/
theorem support_repetition_half_rpow (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (n : ℕ) :
    support (copies (K := Fin n) M) ≤ (support M) ^ ((n : ℝ) / 2) := by
  have h := support_repetition_half M hM0 hM1 n
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (support_nonneg _)] at h
  convert h using 1
  congr 1
  ring

/-- The optimized binary relative-entropy upper tail for every finite number
of original tests and every actual grouped separable input. -/
theorem tail_binary_relativeEntropy (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (n : ℕ)
    {ρ : Matrix (∀ l, Fin n → H l) (∀ l, Fin n → H l) ℂ}
    (hρ : ρ ∈ separableStates) (t : ℝ)
    (hs : 0 < support M) (hst : support M < t) (ht : t < 1) :
    tailProbability M ρ t ≤
      Real.exp (-(n : ℝ) / 2 * binaryRelativeEntropy t (support M)) := by
  have h := tail_chernoff M hM0 hM1 n hρ t (chernoffTilt t (support M))
    (chernoffTilt_nonneg (support M) t hs hst ht)
  rwa [chernoff_evaluation (support M) t hs hst ht n] at h

/-- Complete success is the endpoint t=1 of the optimized finite law. -/
theorem tail_binary_relativeEntropy_one (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (n : ℕ)
    {ρ : Matrix (∀ l, Fin n → H l) (∀ l, Fin n → H l) ℂ}
    (hρ : ρ ∈ separableStates) (hs : 0 < support M) :
    tailProbability M ρ 1 ≤
      Real.exp (-(n : ℝ) / 2 * binaryRelativeEntropy 1 (support M)) := by
  rw [tail_one, ← sqrt_pow_eq_entropy_one (support M) hs n]
  exact separable_repetition_half M hM0 hM1 n hρ

/-- The optimized finite tail law includes the complete-success endpoint. -/
theorem tail_binary_relativeEntropy_closed (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (n : ℕ)
    {ρ : Matrix (∀ l, Fin n → H l) (∀ l, Fin n → H l) ℂ}
    (hρ : ρ ∈ separableStates) (t : ℝ)
    (hs : 0 < support M) (hst : support M < t) (ht : t ≤ 1) :
    tailProbability M ρ t ≤
      Real.exp (-(n : ℝ) / 2 * binaryRelativeEntropy t (support M)) := by
  rcases lt_or_eq_of_le ht with ht | rfl
  · exact tail_binary_relativeEntropy M hM0 hM1 n hρ t hs hst ht
  · exact tail_binary_relativeEntropy_one M hM0 hM1 n hρ hs

/-- A zero single-copy support gives zero probability of any positive
success fraction for any positive number of copies. No logarithmic value
at a zero reference probability is used. -/
theorem tail_eq_zero_of_support_zero (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (n : ℕ) (hn : 0 < n)
    {ρ : Matrix (∀ l, Fin n → H l) (∀ l, Fin n → H l) ℂ}
    (hρ : ρ ∈ separableStates) (t : ℝ) (ht : 0 < t)
    (hs : support M = 0) : tailProbability M ρ t = 0 := by
  have hnonneg : 0 ≤ tailProbability M ρ t := by
    have hd := separableStates_density hρ
    have hp := (probability_isProb M hM0 hM1 ρ hd.1 hd.2).1
    apply Finset.sum_nonneg
    intro y _
    split_ifs
    · exact hp y
    · exact le_rfl
  apply le_antisymm _ hnonneg
  by_contra hnot
  have hp : 0 < tailProbability M ρ t := lt_of_not_ge hnot
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let u := (|Real.log (tailProbability M ρ t)| + 1) / ((n : ℝ) * t)
  have hu : 0 ≤ u := (div_pos (by positivity) (mul_pos hnR ht)).le
  have hb := tail_chernoff M hM0 hM1 n hρ t u hu
  simp only [hs, mul_zero, add_zero, Real.sqrt_one, one_pow, mul_one] at hb
  have he : -u * (n : ℝ) * t = -(|Real.log (tailProbability M ρ t)| + 1) := by
    dsimp only [u]
    field_simp
  rw [he] at hb
  have hlt : Real.exp (-(|Real.log (tailProbability M ρ t)| + 1)) < tailProbability M ρ t := by
    calc
      _ < Real.exp (Real.log (tailProbability M ρ t)) := by
        apply Real.exp_lt_exp.mpr
        nlinarith [neg_abs_le (Real.log (tailProbability M ρ t))]
      _ = _ := Real.exp_log hp
  exact (not_lt_of_ge hb) hlt

/-- The manuscript's real-power bound for each actual separable input score. -/
theorem separable_repetition_half_rpow (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (n : ℕ)
    {ρ : Matrix (∀ l, Fin n → H l) (∀ l, Fin n → H l) ℂ}
    (hρ : ρ ∈ separableStates) :
    Third.rt (ρ * copies (K := Fin n) M) ≤ (support M) ^ ((n : ℝ) / 2) :=
  (separable_score_le_support _ hρ).trans (support_repetition_half_rpow M hM0 hM1 n)

end Operators
#print axioms support_repetition_half_rpow
#print axioms moment_bound
#print axioms tail_chernoff
#print axioms tail_binary_relativeEntropy_closed
#print axioms tail_eq_zero_of_support_zero
#print axioms separable_repetition_half_rpow

end Extensions.RepetitionTail
