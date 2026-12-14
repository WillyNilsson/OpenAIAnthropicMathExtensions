import Extensions.BellMeanCorrection

/-!
# Deterministic endpoints of the Bell mean-cost identity

An endpoint mean fixes the actual word law to a single Boolean word.
Any vanishing-total-variation approximation to such a law retains Fourier
budget at least half the full dimension eventually. The fixed factor two
has zero asymptotic rate.
-/

noncomputable section

namespace Extensions.BellMeanEndpoints

open Finset Filter BellWalsh BellFourierFilter BellBlockLaws BellAsymptotic BellMeanCorrection
open scoped Topology

def oneWord (n : ℕ) : Word n := fun _ => true

def pointLaw {n : ℕ} (a : Word n) (s : Word n) : ℝ := if s = a then 1 else 0

theorem pointLaw_isLaw {n : ℕ} (a : Word n) : IsLaw (pointLaw a) := by
  constructor
  · intro s
    simp only [pointLaw]
    split_ifs <;> norm_num
  · simp [pointLaw]

theorem transform_pointLaw {n : ℕ} (a u : Word n) :
    transform (pointLaw a) u = character a u := by
  simp [transform, pointLaw]

theorem budget_pointLaw {n : ℕ} (a : Word n) :
    fourierBudget (pointLaw a) = (2 : ℝ)^n := by
  simp [fourierBudget, transform_pointLaw, character_abs]

theorem plusCount_eq_zero_iff {n : ℕ} (s : Word n) :
    plusCount s = 0 ↔ s = oneWord n := by
  constructor
  · intro h
    funext i
    have hi := Finset.single_le_sum
      (fun j (_ : j ∈ (univ : Finset (Fin n))) =>
        Nat.zero_le (if s j then 0 else 1)) (Finset.mem_univ i)
    change (if s i then 0 else 1) ≤ plusCount s at hi
    rw [h] at hi
    cases hs : s i <;> simp [hs, oneWord] at hi ⊢
  · intro h
    simp [h, plusCount, oneWord]

theorem plusCount_eq_size_iff {n : ℕ} (s : Word n) :
    plusCount s = n ↔ s = zeroWord n := by
  constructor
  · intro h
    have hw : BellSymmetry.hammingWeight s = 0 := by
      have ha := plusCount_add_hammingWeight s
      omega
    funext i
    have hi := Finset.single_le_sum
      (fun j (_ : j ∈ (univ : Finset (Fin n))) =>
        Nat.zero_le (if s j = true then 1 else 0)) (Finset.mem_univ i)
    rw [← BellSymmetry.hammingWeight_sum, hw] at hi
    cases hs : s i <;> simp [hs, zeroWord] at hi ⊢
  · intro h
    simp [h, plusCount, zeroWord]

theorem law_eq_pointLaw_of_support {n : ℕ} (μ : Word n → ℝ) (a : Word n)
    (mμ : ∑ s, μ s = 1) (hsupp : ∀ s, s ≠ a → μ s = 0) :
    μ = pointLaw a := by
  have hmass : (∑ s, μ s) = μ a :=
    Finset.sum_eq_single a (fun s _ hs => hsupp s hs)
      (fun ha => (ha (Finset.mem_univ a)).elim)
  have ha : μ a = 1 := hmass.symm.trans mμ
  funext s
  by_cases hs : s = a
  · simp [pointLaw, hs, ha]
  · simp [pointLaw, hs, hsupp s hs]

theorem law_eq_pointLaw_of_mean_zero {n : ℕ} (μ : Word n → ℝ)
    (hμ : IsLaw μ) (hmean : ∑ s, μ s * (plusCount s : ℝ) = 0) :
    μ = pointLaw (oneWord n) := by
  apply law_eq_pointLaw_of_support μ (oneWord n) hμ.2
  intro s hs
  have hc : 0 < (plusCount s : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun hz => hs ((plusCount_eq_zero_iff s).mp hz))
  have hi := Finset.single_le_sum
    (fun t (_ : t ∈ (univ : Finset (Word n))) =>
      mul_nonneg (hμ.1 t) (Nat.cast_nonneg (plusCount t))) (Finset.mem_univ s)
  rw [hmean] at hi
  nlinarith [hμ.1 s]

theorem law_eq_pointLaw_of_mean_size {n : ℕ} (μ : Word n → ℝ)
    (hμ : IsLaw μ) (hmean : ∑ s, μ s * (plusCount s : ℝ) = n) :
    μ = pointLaw (zeroWord n) := by
  have hdefect : ∑ s, μ s * ((n : ℝ) - (plusCount s : ℝ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.2, one_mul, hmean,
      sub_self]
  apply law_eq_pointLaw_of_support μ (zeroWord n) hμ.2
  intro s hs
  have hc : 0 < (n : ℝ) - (plusCount s : ℝ) := by
    have hle := plusCount_le s
    have hne : plusCount s ≠ n := fun he => hs ((plusCount_eq_size_iff s).mp he)
    exact sub_pos.mpr (Nat.cast_lt.mpr (lt_of_le_of_ne hle hne))
  have hi := Finset.single_le_sum
    (fun t (_ : t ∈ (univ : Finset (Word n))) => mul_nonneg (hμ.1 t)
      (sub_nonneg.mpr (Nat.cast_le.mpr (plusCount_le t)))) (Finset.mem_univ s)
  rw [hdefect] at hi
  nlinarith [hμ.1 s]

theorem productLaw_zero (n : ℕ) :
    BellTensorPower.productLaw 0 n = pointLaw (oneWord n) := by
  funext s
  by_cases hs : s = oneWord n
  · simp [hs, BellTensorPower.productLaw, BellTensorPower.bitLaw, oneWord, pointLaw]
  · have hi : ∃ i, s i ≠ true := by
      by_contra hn
      push Not at hn
      exact hs (funext hn)
    obtain ⟨i, hi⟩ := hi
    have hz : BellTensorPower.productLaw 0 n s = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hb : s i <;> simp [BellTensorPower.bitLaw, hb] at hi ⊢
    simp [pointLaw, hs, hz]

theorem productLaw_one (n : ℕ) :
    BellTensorPower.productLaw 1 n = pointLaw (zeroWord n) := by
  funext s
  by_cases hs : s = zeroWord n
  · simp [hs, BellTensorPower.productLaw, BellTensorPower.bitLaw, zeroWord, pointLaw]
  · have hi : ∃ i, s i ≠ false := by
      by_contra hn
      push Not at hn
      exact hs (funext hn)
    obtain ⟨i, hi⟩ := hi
    have hz : BellTensorPower.productLaw 1 n s = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hb : s i <;> simp [BellTensorPower.bitLaw, hb] at hi ⊢
    simp [pointLaw, hs, hz]

theorem transform_difference_le {n : ℕ} (μ ν : Word n → ℝ) (u : Word n) :
    |transform μ u - transform ν u| ≤ 2 * totalVariation μ ν := by
  calc
    _ = |∑ s, (μ s - ν s) * character s u| := by
      simp only [sub_mul, Finset.sum_sub_distrib, transform]
    _ ≤ ∑ s, |(μ s - ν s) * character s u| := Finset.abs_sum_le_sum_abs _ _
    _ = 2 * totalVariation μ ν := by
      simp only [abs_mul, character_abs, mul_one, totalVariation]
      ring

theorem transform_abs_lower_of_pointLaw {n : ℕ} (a : Word n) (μ : Word n → ℝ)
    (u : Word n) :
    1 - 2 * totalVariation (pointLaw a) μ ≤ |transform μ u| := by
  have hd := transform_difference_le (pointLaw a) μ u
  rw [transform_pointLaw] at hd
  have ha := abs_sub_abs_le_abs_sub (transform (pointLaw a) u) (transform μ u)
  rw [transform_pointLaw, character_abs] at ha
  linarith

theorem budget_lower_of_pointLaw {n : ℕ} (a : Word n) (μ : Word n → ℝ) :
    (2 : ℝ)^n * (1 - 2 * totalVariation (pointLaw a) μ) ≤ fourierBudget μ := by
  have h := Finset.sum_le_sum
    (fun u (_ : u ∈ (univ : Finset (Word n))) => transform_abs_lower_of_pointLaw a μ u)
  simpa only [Finset.sum_const, Finset.card_univ, card_word, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, fourierBudget] using h

theorem upperRate_pow_two :
    upperRate (fun n : ℕ => (2 : ℝ)^(n+1)) = (Real.log 2 : EReal) := by
  have hpoint (n : ℕ) :
      Real.log ((2 : ℝ)^(n+1)) / ((n : ℝ) + 1) = Real.log 2 := by
    rw [Real.log_pow]
    push_cast
    field_simp
  simp only [upperRate, hpoint, limsup_const]

theorem pointLaw_approximation_rate (a : (n : ℕ) → Word (n+1))
    (S : FourierApproximation (fun n => pointLaw (a n))) :
    S.rate = (Real.log 2 : EReal) := by
  apply le_antisymm S.rate_le_log_two
  have hsmall : ∀ᶠ n in atTop, totalVariation (pointLaw (a n)) (S.law n) < 1/4 :=
    S.vanishing.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
  have hbudget : ∀ᶠ n in atTop, (2 : ℝ)^(n+1) ≤ 2 * fourierBudget (S.law n) := by
    filter_upwards [hsmall] with n hn
    have hb := budget_lower_of_pointLaw (a n) (S.law n)
    have hd : 0 < (2 : ℝ)^(n+1) := pow_pos (by norm_num) _
    nlinarith
  have hr := upperRate_le_of_eventually_le_twice
    (fun n => pow_pos (by norm_num : (0 : ℝ) < 2) (n+1))
    (fun n => lt_of_lt_of_le zero_lt_one (fourierBudget_ge_one (S.probability n).2))
    hbudget
  rwa [upperRate_pow_two] at hr

theorem pointLaw_fourierCost (a : (n : ℕ) → Word (n+1)) :
    fourierCost (fun n => pointLaw (a n)) = (Real.log 2 : EReal) := by
  apply le_antisymm (fourierCost_le_log_two _ (fun n => pointLaw_isLaw (a n)))
  apply le_sInf
  rintro r ⟨S, rfl⟩
  exact (pointLaw_approximation_rate a S).ge

theorem fourierCost_zero :
    fourierCost (fun n => BellTensorPower.productLaw 0 (n+1)) =
      (Real.log 2 : EReal) := by
  simp only [productLaw_zero]
  exact pointLaw_fourierCost (fun n => oneWord (n+1))

theorem fourierCost_one :
    fourierCost (fun n => BellTensorPower.productLaw 1 (n+1)) =
      (Real.log 2 : EReal) := by
  simp only [productLaw_one]
  exact pointLaw_fourierCost (fun n => zeroWord (n+1))

theorem meanBlock_zero_law (S : MeanBlock 0) :
    S.law = pointLaw (oneWord S.size) := by
  apply law_eq_pointLaw_of_mean_zero S.law S.probability
  simpa only [countMean, mul_zero] using S.mean_exact

theorem meanBlock_one_law (S : MeanBlock 1) :
    S.law = pointLaw (zeroWord S.size) := by
  apply law_eq_pointLaw_of_mean_size S.law S.probability
  simpa only [countMean, mul_one] using S.mean_exact

theorem meanBlock_zero_rate (S : MeanBlock 0) : S.rate = (Real.log 2 : EReal) := by
  unfold MeanBlock.rate
  rw [meanBlock_zero_law, budget_pointLaw, Real.log_pow]
  have hsize : (S.size : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.positive.ne'
  congr 1
  field_simp

theorem meanBlock_one_rate (S : MeanBlock 1) : S.rate = (Real.log 2 : EReal) := by
  unfold MeanBlock.rate
  rw [meanBlock_one_law, budget_pointLaw, Real.log_pow]
  have hsize : (S.size : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.positive.ne'
  congr 1
  field_simp

def unitProductBlock (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) : MeanBlock p where
  size := 1
  positive := by omega
  law := BellTensorPower.productLaw p 1
  probability := ⟨BellTensorPower.productLaw_nonneg hp hp1 1,
    BellTensorPower.productLaw_sum p 1⟩
  mean_exact := countMean_product p 1

theorem meanCost_zero : meanCost 0 = (Real.log 2 : EReal) := by
  apply le_antisymm
  · calc
      _ ≤ (unitProductBlock 0 (by norm_num) (by norm_num)).rate := meanCost_le_rate _
      _ = _ := meanBlock_zero_rate _
  · apply le_sInf
    rintro r ⟨S, rfl⟩
    exact (meanBlock_zero_rate S).ge

theorem meanCost_one : meanCost 1 = (Real.log 2 : EReal) := by
  apply le_antisymm
  · calc
      _ ≤ (unitProductBlock 1 (by norm_num) (by norm_num)).rate := meanCost_le_rate _
      _ = _ := meanBlock_one_rate _
  · apply le_sInf
    rintro r ⟨S, rfl⟩
    exact (meanBlock_one_rate S).ge

theorem meanCost_zero_eq_fourierCost :
    meanCost 0 = fourierCost (fun n => BellTensorPower.productLaw 0 (n+1)) := by
  rw [meanCost_zero, fourierCost_zero]

theorem meanCost_one_eq_fourierCost :
    meanCost 1 = fourierCost (fun n => BellTensorPower.productLaw 1 (n+1)) := by
  rw [meanCost_one, fourierCost_one]

/-- The mean-constrained block cost equals the actual vanishing-error
Fourier approximation cost for every probability, including both endpoints. -/
theorem meanCost_eq_fourierCost {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    meanCost p = fourierCost (fun n => BellTensorPower.productLaw p (n+1)) := by
  by_cases h0 : p = 0
  · subst p
    exact meanCost_zero_eq_fourierCost
  by_cases h1 : p = 1
  · subst p
    exact meanCost_one_eq_fourierCost
  exact BellMeanCorrection.meanCost_eq_fourierCost
    (lt_of_le_of_ne hp (fun h => h0 h.symm)) (lt_of_le_of_ne hp1 h1)

/-- The full mean-constrained cost identity for actual i.i.d. Bell matrices
and actual CP/TP/PPT preparations, in natural-log units. -/
theorem iid_quantumCost_eq_meanCost {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    quantumCost (fun n => BellTensorPower.groupedTensor p (n+1)) = meanCost p := by
  rw [BellAsymptotic.iid_asymptotic_fourier_cost p hp hp1]
  exact (meanCost_eq_fourierCost hp hp1).symm

end Extensions.BellMeanEndpoints
