import Extensions.RepetitionClassical
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Actual finite relative entropy and exponential tilts

The real-valued expression is used only with its explicit support condition.
Zero target cells contribute zero. A singular comparison is handled separately
when this finite expression is embedded in an extended-real optimization.
-/

noncomputable section
namespace Extensions.RepetitionRelativeEntropy
open Finset RepetitionClassical
open scoped Classical

variable {A B I : Type*} [Fintype A]

def kl (p q : A → ℝ) : ℝ := ∑ a, p a * (Real.log (p a) - Real.log (q a))

def Supports (p q : A → ℝ) : Prop := ∀ a, p a ≠ 0 → q a ≠ 0

omit [Fintype A] in
theorem supports_refl (p : A → ℝ) : Supports p p := fun _ h => h

omit [Fintype A] in
theorem supports_of_pos (p q : A → ℝ) (hq : ∀ a, 0 < q a) : Supports p q :=
  fun a _ => ne_of_gt (hq a)

theorem kl_self (p : A → ℝ) : kl p p = 0 := by simp [kl]

theorem cell_lower (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p ≠ 0 → q ≠ 0) : p - q ≤ p * (Real.log p - Real.log q) := by
  by_cases hz : p = 0
  · simp only [hz, zero_sub, zero_mul]
    exact neg_nonpos.mpr hq
  have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hz)
  have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm (hs hz))
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hqp hpp)) hp
  rw [Real.log_div (ne_of_gt hqp) hz] at h
  have he : p * (q / p - 1) = q - p := by field_simp
  rw [he] at h
  nlinarith

theorem kl_lower_mass (p q : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 ≤ q a) (hs : Supports p q) :
    (∑ a, p a) - ∑ a, q a ≤ kl p q := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun a _ => cell_lower (p a) (q a) (hp a) (hq a) (hs a)

theorem kl_nonneg (p q : A → ℝ) (hp : IsProb p) (hq : IsProb q)
    (hs : Supports p q) : 0 ≤ kl p q := by
  simpa only [hp.2, hq.2, sub_self] using kl_lower_mass p q hp.1 hq.1 hs

theorem kl_mono_right (p q q' : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 ≤ q a) (hs : Supports p q) (hle : ∀ a, q a ≤ q' a) :
    kl p q' ≤ kl p q := by
  apply Finset.sum_le_sum
  intro a _
  by_cases hz : p a = 0
  · simp only [hz, zero_mul, le_refl]
  have hqpos : 0 < q a := lt_of_le_of_ne (hq a) (Ne.symm (hs a hz))
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Real.log_le_log hqpos (hle a)) _) (hp a)

def moment (q f : A → ℝ) : ℝ := ∑ a, q a * Real.exp (f a)

theorem moment_pos (q f : A → ℝ) (hq : IsProb q) : 0 < moment q f := by
  have hex : ∃ a, 0 < q a := by
    by_contra hn
    push Not at hn
    have he : q = 0 := funext fun a => le_antisymm (hn a) (hq.1 a)
    have : (0 : ℝ) = 1 := by simpa only [he, Pi.zero_apply, Finset.sum_const_zero] using hq.2
    norm_num at this
  obtain ⟨a, ha⟩ := hex
  exact Finset.sum_pos' (fun b _ => mul_nonneg (hq.1 b) (Real.exp_pos _).le)
    ⟨a, mem_univ a, mul_pos ha (Real.exp_pos _)⟩

def tilt (q f : A → ℝ) (a : A) : ℝ := q a * Real.exp (f a) / moment q f

theorem tilt_isProb_of_moment_pos (q f : A → ℝ) (hq : ∀ a, 0 ≤ q a)
    (hz : 0 < moment q f) : IsProb (tilt q f) := by
  refine ⟨fun a => div_nonneg (mul_nonneg (hq a) (Real.exp_pos _).le) hz.le, ?_⟩
  simp only [tilt, ← Finset.sum_div]
  exact div_self (ne_of_gt hz)

theorem supports_tilt_of_moment_pos (p q f : A → ℝ)
    (hz : 0 < moment q f) (hs : Supports p q) : Supports p (tilt q f) := by
  intro a ha
  exact div_ne_zero (mul_ne_zero (hs a ha) (ne_of_gt (Real.exp_pos _))) (ne_of_gt hz)

theorem tilt_isProb (q f : A → ℝ) (hq : IsProb q) : IsProb (tilt q f) := by
  refine ⟨fun a => div_nonneg (mul_nonneg (hq.1 a) (Real.exp_pos _).le)
    (moment_pos q f hq).le, ?_⟩
  simp only [tilt, ← Finset.sum_div]
  exact div_self (ne_of_gt (moment_pos q f hq))

theorem supports_tilt (p q f : A → ℝ) (hq : IsProb q) (hs : Supports p q) :
    Supports p (tilt q f) := by
  intro a ha
  exact div_ne_zero (mul_ne_zero (hs a ha) (ne_of_gt (Real.exp_pos _)))
    (ne_of_gt (moment_pos q f hq))

theorem kl_tilt (p q f : A → ℝ) (hp : IsProb p) (hq : IsProb q)
    (hs : Supports p q) :
    kl p (tilt q f) = kl p q - expectation p f + Real.log (moment q f) := by
  have hc : ∀ a, p a * (Real.log (p a) - Real.log (tilt q f a)) =
      p a * (Real.log (p a) - Real.log (q a)) - p a * f a +
        p a * Real.log (moment q f) := by
    intro a
    by_cases hz : p a = 0
    · simp [hz]
    rw [tilt, Real.log_div (mul_ne_zero (hs a hz) (ne_of_gt (Real.exp_pos _)))
      (ne_of_gt (moment_pos q f hq)),
      Real.log_mul (hs a hz) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    ring
  simp only [kl, hc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hp.2, one_mul, expectation]

theorem kl_tilt_of_moment_pos (p q f : A → ℝ) (hp : IsProb p)
    (hz : 0 < moment q f) (hs : Supports p q) :
    kl p (tilt q f) = kl p q - expectation p f + Real.log (moment q f) := by
  have hc : ∀ a, p a * (Real.log (p a) - Real.log (tilt q f a)) =
      p a * (Real.log (p a) - Real.log (q a)) - p a * f a +
        p a * Real.log (moment q f) := by
    intro a
    by_cases hpa : p a = 0
    · simp [hpa]
    rw [tilt, Real.log_div (mul_ne_zero (hs a hpa) (ne_of_gt (Real.exp_pos _)))
      (ne_of_gt hz), Real.log_mul (hs a hpa) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    ring
  simp only [kl, hc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hp.2, one_mul, expectation]

/-- Gibbs' bound also applies to a nonnormalized nonnegative reference,
provided its actual exponential moment is positive. -/
theorem gibbs_lower_of_moment_pos (p q f : A → ℝ) (hp : IsProb p)
    (hq : ∀ a, 0 ≤ q a) (hz : 0 < moment q f) (hs : Supports p q) :
    expectation p f - Real.log (moment q f) ≤ kl p q := by
  have h := kl_nonneg p (tilt q f) hp (tilt_isProb_of_moment_pos q f hq hz)
    (supports_tilt_of_moment_pos p q f hz hs)
  rw [kl_tilt_of_moment_pos p q f hp hz hs] at h
  linarith

/-- Gibbs' variational lower bound for literal finite probability vectors. -/
theorem gibbs_lower (p q f : A → ℝ) (hp : IsProb p) (hq : IsProb q)
    (hs : Supports p q) : expectation p f - Real.log (moment q f) ≤ kl p q := by
  have h := kl_nonneg p (tilt q f) hp (tilt_isProb q f hq) (supports_tilt p q f hq hs)
  rw [kl_tilt p q f hp hq hs] at h
  linarith

theorem kl_smul_right (p q : A → ℝ) (hp : IsProb p)
    (hs : Supports p q) (c : ℝ) (hc : 0 < c) :
    kl p (fun a => c * q a) = kl p q - Real.log c := by
  have he (a : A) : p a * (Real.log (p a) - Real.log (c * q a)) =
      p a * (Real.log (p a) - Real.log (q a)) - p a * Real.log c := by
    by_cases hz : p a = 0
    · simp [hz]
    rw [Real.log_mul (ne_of_gt hc) (hs a hz)]
    ring
  simp only [kl, he, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]

/-- A positive mixture weight costs at most its negative logarithm. -/
theorem kl_comparison_weight (p q q' : A → ℝ) (hp : IsProb p)
    (hq : ∀ a, 0 ≤ q a) (hs : Supports p q)
    (c : ℝ) (hc : 0 < c) (hle : ∀ a, c * q a ≤ q' a) :
    kl p q' ≤ kl p q - Real.log c := by
  rw [← kl_smul_right p q hp hs c hc]
  exact kl_mono_right p (fun a => c * q a) q' hp.1
    (fun a => mul_nonneg hc.le (hq a))
    (fun a ha => mul_ne_zero (ne_of_gt hc) (hs a ha)) hle

section SufficientStatistic
variable [Fintype B]

omit [Fintype B] in
theorem supports_fiberMass (p q : A → ℝ) (b : A → B)
    (hq : ∀ a, 0 ≤ q a) (hs : Supports p q) :
    Supports (fiberMass p b) (fiberMass q b) := by
  intro t hpz hqz
  apply hpz
  apply Finset.sum_eq_zero
  intro a ha
  have hqa := weight_eq_zero_of_fiberMass_eq_zero q b hq t hqz a
    (Finset.mem_filter.mp ha).2
  by_contra hp
  exact hs a hp hqa

/-- Exact relative-entropy reduction for a sufficient finite statistic,
including empty fibers and zero target masses. -/
theorem kl_sufficient_statistic (p q : A → ℝ) (b : A → B)
    (hs : Supports p q)
    (hpconst : ∀ x y, b x = b y → p x = p y)
    (hqconst : ∀ x y, b x = b y → q x = q y) :
    kl p q = kl (fiberMass p b) (fiberMass q b) := by
  have hmass (w : A → ℝ) (hw : ∀ x y, b x = b y → w x = w y) (a : A) :
      fiberMass w b (b a) = ((univ.filter (fun x => b x = b a)).card : ℝ) * w a := by
    unfold fiberMass
    calc
      _ = ∑ _x ∈ univ.filter (fun x => b x = b a), w a := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hw x a (Finset.mem_filter.mp hx).2
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hcell (a : A) : p a * (Real.log (p a) - Real.log (q a)) =
      p a * (Real.log (fiberMass p b (b a)) - Real.log (fiberMass q b (b a))) := by
    by_cases hz : p a = 0
    · simp [hz]
    have hc : ((univ.filter (fun x => b x = b a)).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr ⟨a, by simp⟩)
    rw [hmass p hpconst, hmass q hqconst, Real.log_mul hc hz,
      Real.log_mul hc (hs a hz)]
    ring
  unfold kl
  simp only [hcell]
  rw [← Finset.sum_fiberwise univ b]
  apply Finset.sum_congr rfl
  intro t _
  unfold fiberMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

end SufficientStatistic

end Extensions.RepetitionRelativeEntropy
