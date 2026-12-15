import Extensions.BellMeanRegularity

/-!
# Actual exponential tilting of Bell-sign subprobabilities

The normalizer and tilted law are finite sums on the original Boolean
words. Fourier control comes from the proved affine-character product
bound. The low-mean branch uses the exponential tangent inequality and
the original mass bound, including missing mass.
-/

noncomputable section

namespace Extensions.BellExponentialTilt

open Finset BellWalsh BellFourierFilter BellAsymptotic BellMeanCorrection

def tiltedWeight {n : ℕ} (q : Word n → ℝ) (x : ℝ) (s : Word n) : ℝ :=
  q s * Real.exp (x * (plusCount s : ℝ))

def tiltNormalizer {n : ℕ} (q : Word n → ℝ) (x : ℝ) : ℝ :=
  ∑ s, tiltedWeight q x s

def tiltedLaw {n : ℕ} (q : Word n → ℝ) (x : ℝ) (s : Word n) : ℝ :=
  tiltedWeight q x s / tiltNormalizer q x

def upperTail {n : ℕ} (q : Word n → ℝ) (t : ℝ) : ℝ :=
  ∑ s ∈ univ.filter (fun s => (n : ℝ) * t ≤ (plusCount s : ℝ)), q s

theorem upperTail_eq_sum_ite {n : ℕ} (q : Word n → ℝ) (t : ℝ) :
    upperTail q t = ∑ s, if (n : ℝ) * t ≤ (plusCount s : ℝ) then q s else 0 := by
  simp only [upperTail, Finset.sum_filter]

theorem fourierBudget_affine_product_le {n : ℕ} {ι : Type*} (S : Finset ι)
    (a b : ι → ℝ) (v : ι → Word n) (q : Word n → ℝ) :
    fourierBudget (fun s => (∏ i ∈ S, (a i + b i * character s (v i))) * q s) ≤
      (∏ i ∈ S, (|a i| + |b i|)) * fourierBudget q := by
  have h := complexBudget_affine_product_le S
    (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) v (realLift q)
  have he : (fun s => (∏ i ∈ S, ((a i : ℂ) + (b i : ℂ) * (character s (v i) : ℂ))) *
      realLift q s) =
      realLift (fun s => (∏ i ∈ S, (a i + b i * character s (v i))) * q s) := by
    funext s
    simp only [realLift, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_add]
  rw [he, complexBudget_realLift, complexBudget_realLift] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

theorem exp_count_eq_product {n : ℕ} (x : ℝ) (s : Word n) :
    Real.exp (x * (plusCount s : ℝ)) = ∏ i, if s i then 1 else Real.exp x := by
  simp only [plusCount, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  cases s i <;> simp

theorem exp_bit_affine (x : ℝ) (b : Bool) :
    (if b then 1 else Real.exp x) =
      (Real.exp x + 1)/2 + (Real.exp x - 1)/2 * bitCharacter b true := by
  cases b <;> simp [bitCharacter] <;> ring

/-- Multiplication by the actual exponential count weight costs at most
`exp(n*x)` in the literal Walsh budget. -/
theorem tiltedWeight_budget {n : ℕ} (q : Word n → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    fourierBudget (tiltedWeight q x) ≤ Real.exp ((n : ℝ) * x) * fourierBudget q := by
  have hex : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr hx
  have h := fourierBudget_affine_product_le (univ : Finset (Fin n))
    (fun _ => (Real.exp x + 1)/2) (fun _ => (Real.exp x - 1)/2) singleBit q
  have he : tiltedWeight q x = fun s =>
      (∏ i : Fin n, ((Real.exp x + 1)/2 +
        (Real.exp x - 1)/2 * character s (singleBit i))) * q s := by
    funext s
    simp only [tiltedWeight, exp_count_eq_product, character_singleBit, ← exp_bit_affine,
      mul_comm]
  rw [← he] at h
  have ha : 0 ≤ (Real.exp x + 1)/2 := by positivity
  have hb : 0 ≤ (Real.exp x - 1)/2 := by linarith
  simp only [abs_of_nonneg ha, abs_of_nonneg hb] at h
  have hadd : (Real.exp x + 1)/2 + (Real.exp x - 1)/2 = Real.exp x := by ring
  rw [hadd] at h
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul] using h

theorem tiltedWeight_nonneg {n : ℕ} {q : Word n → ℝ}
    (hq : ∀ s, 0 ≤ q s) (x : ℝ) (s : Word n) : 0 ≤ tiltedWeight q x s :=
  mul_nonneg (hq s) (Real.exp_pos _).le

theorem tiltNormalizer_nonneg {n : ℕ} {q : Word n → ℝ}
    (hq : ∀ s, 0 ≤ q s) (x : ℝ) : 0 ≤ tiltNormalizer q x :=
  Finset.sum_nonneg fun s _ => tiltedWeight_nonneg hq x s

theorem eq_zero_of_tiltNormalizer_eq_zero {n : ℕ} {q : Word n → ℝ}
    (hq : ∀ s, 0 ≤ q s) {x : ℝ} (hQ : tiltNormalizer q x = 0) : q = 0 := by
  funext s
  have hi := Finset.single_le_sum (fun t (_ : t ∈ (univ : Finset (Word n))) =>
    tiltedWeight_nonneg hq x t) (Finset.mem_univ s)
  change tiltedWeight q x s ≤ tiltNormalizer q x at hi
  rw [hQ] at hi
  have hz : tiltedWeight q x s = 0 := le_antisymm hi (tiltedWeight_nonneg hq x s)
  exact (mul_eq_zero.mp hz).resolve_right (Real.exp_ne_zero _)

theorem tiltedLaw_isLaw {n : ℕ} {q : Word n → ℝ}
    (hq : ∀ s, 0 ≤ q s) {x : ℝ} (hQ : 0 < tiltNormalizer q x) :
    IsLaw (tiltedLaw q x) := by
  refine ⟨fun s => div_nonneg (tiltedWeight_nonneg hq x s) hQ.le, ?_⟩
  simp only [tiltedLaw, ← Finset.sum_div]
  change tiltNormalizer q x / tiltNormalizer q x = 1
  exact div_self hQ.ne'

theorem tiltedLaw_budget {n : ℕ} {q : Word n → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hQ : 0 < tiltNormalizer q x) :
    fourierBudget (tiltedLaw q x) ≤
      Real.exp ((n : ℝ) * x) * fourierBudget q / tiltNormalizer q x := by
  change fourierBudget (fun s => tiltedWeight q x s / tiltNormalizer q x) ≤ _
  rw [fourierBudget_div_pos _ hQ]
  exact div_le_div_of_nonneg_right (tiltedWeight_budget q hx) hQ.le

/-- Finite Jensen for the exponential, derived from its tangent bound. -/
theorem exp_weighted_mean_le {ι : Type*} [Fintype ι] (w X : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (mw : ∑ i, w i = 1) :
    Real.exp (∑ i, w i * X i) ≤ ∑ i, w i * Real.exp (X i) := by
  let M := ∑ i, w i * X i
  have hp (i : ι) : w i * (Real.exp M * (1 + (X i - M))) ≤ w i * Real.exp (X i) := by
    apply mul_le_mul_of_nonneg_left _ (hw i)
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (X i - M)) (Real.exp_pos M).le
    rw [← Real.exp_add, add_sub_cancel] at h
    simpa only [add_comm] using h
  calc
    _ = ∑ i, w i * (Real.exp M * (1 + (X i - M))) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hsum : (∑ i, w i * (Real.exp M * X i)) = Real.exp M * M := by
        simp only [M, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsum]
      simp only [mul_one, ← Finset.sum_mul, mw, one_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => hp i

theorem tiltedLaw_inverse_exponential {n : ℕ} (q : Word n → ℝ) (x : ℝ) :
    (∑ s, tiltedLaw q x s * Real.exp (-(x * (plusCount s : ℝ)))) =
      (∑ s, q s) / tiltNormalizer q x := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  simp only [tiltedLaw, tiltedWeight, div_mul_eq_mul_div, mul_assoc,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem tiltNormalizer_le_exp_mean {n : ℕ} {q : Word n → ℝ}
    (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, q s ≤ 1) {x : ℝ}
    (hQ : 0 < tiltNormalizer q x) :
    tiltNormalizer q x ≤ Real.exp (x * countMean (tiltedLaw q x)) := by
  have hμ := tiltedLaw_isLaw hq hQ
  have hj := exp_weighted_mean_le (tiltedLaw q x)
    (fun s => -(x * (plusCount s : ℝ))) hμ.1 hμ.2
  have hm : (∑ s, tiltedLaw q x s * -(x * (plusCount s : ℝ))) =
      -(x * countMean (tiltedLaw q x)) := by
    simp only [countMean, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [hm, tiltedLaw_inverse_exponential] at hj
  have hmul := (le_div_iff₀ hQ).mp hj
  have h := mul_le_mul_of_nonneg_right (hmul.trans hmass)
    (Real.exp_pos (x * countMean (tiltedLaw q x))).le
  have he : Real.exp (-(x * countMean (tiltedLaw q x))) *
      Real.exp (x * countMean (tiltedLaw q x)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [he]

theorem upperTail_le_normalizer {n : ℕ} {q : Word n → ℝ}
    (hq : ∀ s, 0 ≤ q s) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    upperTail q t ≤ tiltNormalizer q x * Real.exp (-((n : ℝ) * x * t)) := by
  have hpoint (s : Word n) :
      (if (n : ℝ) * t ≤ (plusCount s : ℝ) then q s else 0) ≤
        tiltedWeight q x s * Real.exp (-((n : ℝ) * x * t)) := by
    by_cases hs : (n : ℝ) * t ≤ (plusCount s : ℝ)
    · rw [if_pos hs]
      have hex : 1 ≤ Real.exp (x * (plusCount s : ℝ) - (n : ℝ) * x * t) := by
        apply Real.one_le_exp_iff.mpr
        nlinarith [mul_le_mul_of_nonneg_left hs hx]
      have h := mul_le_mul_of_nonneg_left hex (hq s)
      simpa only [mul_one, tiltedWeight, mul_assoc, ← Real.exp_add, sub_eq_add_neg] using h
    · rw [if_neg hs]
      exact mul_nonneg (tiltedWeight_nonneg hq x s) (Real.exp_pos _).le
  rw [upperTail_eq_sum_ite, tiltNormalizer, Finset.sum_mul]
  exact Finset.sum_le_sum fun s _ => hpoint s

theorem tiltNormalizer_le_of_mean_le {n : ℕ} {q : Word n → ℝ}
    (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, q s ≤ 1) {x u : ℝ}
    (hx : 0 ≤ x) (hQ : 0 < tiltNormalizer q x)
    (hmean : countMean (tiltedLaw q x) ≤ (n : ℝ) * u) :
    tiltNormalizer q x ≤ Real.exp ((n : ℝ) * x * u) := by
  refine (tiltNormalizer_le_exp_mean hq hmass hQ).trans ?_
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hmean hx]

theorem upperTail_le_of_mean_le {n : ℕ} {q : Word n → ℝ}
    (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, q s ≤ 1) {x u : ℝ}
    (hx : 0 ≤ x) (hQ : 0 < tiltNormalizer q x)
    (hmean : countMean (tiltedLaw q x) ≤ (n : ℝ) * u) (t : ℝ) :
    upperTail q t ≤ Real.exp (-((n : ℝ) * x * (t - u))) := by
  calc
    _ ≤ tiltNormalizer q x * Real.exp (-((n : ℝ) * x * t)) :=
      upperTail_le_normalizer hq hx t
    _ ≤ Real.exp ((n : ℝ) * x * u) * Real.exp (-((n : ℝ) * x * t)) :=
      mul_le_mul_of_nonneg_right (tiltNormalizer_le_of_mean_le hq hmass hx hQ hmean)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem tiltNormalizer_le_of_mean_ge {n : ℕ} (hn : 0 < n)
    {q : Word n → ℝ} (hq : ∀ s, 0 ≤ q s) {x u c : ℝ}
    (hx : 0 ≤ x) (hQ : 0 < tiltNormalizer q x) (hu : 1/2 ≤ u)
    (hmean : (n : ℝ) * u ≤ countMean (tiltedLaw q x))
    (hc : (c : EReal) ≤ meanCost u) :
    tiltNormalizer q x ≤ fourierBudget q * Real.exp ((n : ℝ) * (x - c)) := by
  have hl := BellMeanRegularity.exp_meanCost_lower hn (tiltedLaw q x)
    (tiltedLaw_isLaw hq hQ) hu hmean hc
  have hb := tiltedLaw_budget hx hQ
  have hmul := (le_div_iff₀ hQ).mp (hl.trans hb)
  calc
    _ = (Real.exp ((n : ℝ) * c) * tiltNormalizer q x) /
        Real.exp ((n : ℝ) * c) := by field_simp
    _ ≤ (Real.exp ((n : ℝ) * x) * fourierBudget q) /
        Real.exp ((n : ℝ) * c) :=
      div_le_div_of_nonneg_right hmul (Real.exp_pos _).le
    _ = _ := by rw [mul_sub, Real.exp_sub]; ring

theorem upperTail_le_of_mean_ge {n : ℕ} (hn : 0 < n)
    {q : Word n → ℝ} (hq : ∀ s, 0 ≤ q s) {x u c : ℝ}
    (hx : 0 ≤ x) (hQ : 0 < tiltNormalizer q x) (hu : 1/2 ≤ u)
    (hmean : (n : ℝ) * u ≤ countMean (tiltedLaw q x))
    (hc : (c : EReal) ≤ meanCost u) (t : ℝ) :
    upperTail q t ≤
      fourierBudget q * Real.exp (-((n : ℝ) * (c - x * (1 - t)))) := by
  calc
    _ ≤ tiltNormalizer q x * Real.exp (-((n : ℝ) * x * t)) :=
      upperTail_le_normalizer hq hx t
    _ ≤ (fourierBudget q * Real.exp ((n : ℝ) * (x - c))) *
        Real.exp (-((n : ℝ) * x * t)) :=
      mul_le_mul_of_nonneg_right
        (tiltNormalizer_le_of_mean_ge hn hq hx hQ hu hmean hc) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- A subprobability with a bounded Fourier budget has an exponentially
small high-count tail. The zero-normalizer case is included. The finite
bound holds for every real threshold; decay uses `u < t` downstream. -/
theorem upperTail_le_max {n : ℕ} (hn : 0 < n) {q : Word n → ℝ}
    (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, q s ≤ 1) {x u c : ℝ}
    (hx : 0 < x) (hu : 1/2 ≤ u) (hc : (c : EReal) ≤ meanCost u) (t : ℝ) :
    upperTail q t ≤ max (Real.exp (-((n : ℝ) * x * (t - u))))
      (fourierBudget q * Real.exp (-((n : ℝ) * (c - x * (1 - t))))) := by
  by_cases hQ : 0 < tiltNormalizer q x
  · by_cases hmean : countMean (tiltedLaw q x) ≤ (n : ℝ) * u
    · exact (upperTail_le_of_mean_le hq hmass hx.le hQ hmean t).trans (le_max_left _ _)
    · have hge : (n : ℝ) * u ≤ countMean (tiltedLaw q x) := le_of_lt (lt_of_not_ge hmean)
      exact (upperTail_le_of_mean_ge hn hq hx.le hQ hu hge hc t).trans (le_max_right _ _)
  · have hzero : tiltNormalizer q x = 0 :=
      le_antisymm (le_of_not_gt hQ) (tiltNormalizer_nonneg hq x)
    have hqzero := eq_zero_of_tiltNormalizer_eq_zero hq hzero
    have htail : upperTail q t = 0 := by simp [upperTail, hqzero]
    rw [htail]
    exact (Real.exp_pos _).le.trans (le_max_left _ _)

theorem upperTail_le_max_of_budget {n : ℕ} (hn : 0 < n) {q : Word n → ℝ}
    (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, q s ≤ 1) {x u c R : ℝ}
    (hx : 0 < x) (hu : 1/2 ≤ u) (hc : (c : EReal) ≤ meanCost u)
    (hB : fourierBudget q ≤ Real.exp ((n : ℝ) * R)) (t : ℝ) :
    upperTail q t ≤ max (Real.exp (-((n : ℝ) * x * (t - u))))
      (Real.exp (-((n : ℝ) * (c - R - x * (1 - t))))) := by
  refine (upperTail_le_max hn hq hmass hx hu hc t).trans ?_
  apply max_le_max le_rfl
  calc
    _ ≤ Real.exp ((n : ℝ) * R) * Real.exp (-((n : ℝ) * (c - x * (1 - t)))) :=
      mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Extensions.BellExponentialTilt
