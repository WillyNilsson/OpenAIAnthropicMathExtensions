import Extensions.BellAsymptotic
import Extensions.BellBlockLaws
import Extensions.BellMeanConstraint
import Extensions.BellMeanSufficiency

/-!
# Correcting a finite Bell-sign mean

The correction is an actual independent product reserve. Its length is the
ceiling of the mean defect divided by `min p (1-p)`, plus one to keep the
reserve nonempty even at zero defect. The extra one has vanishing rate.
The resulting inequalities concern normalized word laws and the literal
Fourier budget. They give the converse direction of the mean-constrained
asymptotic cost identity.
-/

noncomputable section

namespace Extensions.BellMeanCorrection

open Finset Filter BellWalsh BellFourierFilter BellBlockLaws BellAsymptotic
open scoped Topology

def countMean {m : ℕ} (μ : Word m → ℝ) : ℝ :=
  ∑ s, μ s * (plusCount s : ℝ)

theorem countMean_product (p : ℝ) (m : ℕ) :
    countMean (BellTensorPower.productLaw p m) = m * p := by
  have h := plusMass_expectation (BellTensorPower.productLaw p m)
    (fun j => (j.val : ℝ))
  rw [BellTensorPower.plusMass_productLaw] at h
  exact h.symm.trans (BellMeanConstraint.binomialMass_mean p m)

theorem countMean_join {m r : ℕ} (μ : Word m → ℝ) (ν : Word r → ℝ)
    (hμ : IsLaw μ) (hν : IsLaw ν) :
    countMean (joinLaw μ ν) = countMean μ + countMean ν := by
  calc
    _ = ∑ ab : Word m × Word r,
        μ ab.1 * ν ab.2 * ((plusCount ab.1 : ℝ) + (plusCount ab.2 : ℝ)) := by
      unfold countMean
      rw [← (joinEquiv m r).symm.sum_comp]
      simp only [joinLaw_symm, plusCount_join_symm, Nat.cast_add]
    _ = (∑ s, μ s * (plusCount s : ℝ)) * (∑ t, ν t) +
        (∑ s, μ s) * (∑ t, ν t * (plusCount t : ℝ)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [mul_add, Finset.sum_add_distrib]
      simp only [Finset.sum_mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro s _ <;>
        apply Finset.sum_congr rfl <;> intro t _ <;> ring
    _ = countMean μ + countMean ν := by rw [hμ.2, hν.2]; simp [countMean]

theorem countMean_difference_le {m : ℕ} (μ ν : Word m → ℝ) :
    |countMean μ - countMean ν| ≤ 2 * m * totalVariation μ ν := by
  calc
    _ = |∑ s, (μ s - ν s) * (plusCount s : ℝ)| := by
      simp only [sub_mul, Finset.sum_sub_distrib, countMean]
    _ ≤ ∑ s, |(μ s - ν s) * (plusCount s : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, |μ s - ν s| * (m : ℝ) := by
      apply Finset.sum_le_sum
      intro s _
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (plusCount s : ℝ) by positivity)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (plusCount_le s)) (abs_nonneg _)
    _ = 2 * m * totalVariation μ ν := by
      rw [← Finset.sum_mul]
      unfold totalVariation
      ring

/-- A normalized, nonempty block with the exact prescribed mean. -/
structure MeanBlock (p : ℝ) where
  size : ℕ
  positive : 0 < size
  law : Word size → ℝ
  probability : IsLaw law
  mean_exact : countMean law = size * p

def MeanBlock.rate {p : ℝ} (S : MeanBlock p) : EReal :=
  ((Real.log (fourierBudget S.law) / (S.size : ℝ) : ℝ) : EReal)

def meanCost (p : ℝ) : EReal :=
  sInf (Set.range (MeanBlock.rate (p := p)))

theorem meanCost_le_rate {p : ℝ} (S : MeanBlock p) : meanCost p ≤ S.rate :=
  sInf_le ⟨S, rfl⟩

theorem MeanBlock.rate_nonneg {p : ℝ} (S : MeanBlock p) : 0 ≤ S.rate := by
  apply EReal.coe_nonneg.mpr
  exact div_nonneg (Real.log_nonneg (fourierBudget_ge_one S.probability.2))
    (Nat.cast_nonneg _)

theorem meanCost_nonneg (p : ℝ) : 0 ≤ meanCost p := by
  apply le_sInf
  rintro r ⟨S, rfl⟩
  exact S.rate_nonneg

def correctionLength {m : ℕ} (p : ℝ) (μ : Word m → ℝ) : ℕ :=
  ⌈|(m : ℝ) * p - countMean μ| / min p (1-p)⌉₊ + 1

def correctionParameter {m : ℕ} (p : ℝ) (μ : Word m → ℝ) : ℝ :=
  p + ((m : ℝ) * p - countMean μ) / (correctionLength p μ : ℝ)

theorem correctionLength_pos {m : ℕ} (p : ℝ) (μ : Word m → ℝ) :
    0 < correctionLength p μ := by unfold correctionLength; omega

theorem correctionLength_bound {m : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (μ : Word m → ℝ) :
    (correctionLength p μ : ℝ) ≤
      |(m : ℝ) * p - countMean μ| / min p (1-p) + 2 := by
  have hstar : 0 < min p (1-p) := lt_min hp (by linarith)
  have h := Nat.ceil_lt_add_one
    (div_nonneg (abs_nonneg ((m : ℝ)*p-countMean μ)) hstar.le)
  unfold correctionLength
  push_cast
  linarith

theorem correctionParameter_mem {m : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (μ : Word m → ℝ) :
    0 ≤ correctionParameter p μ ∧ correctionParameter p μ ≤ 1 := by
  have hstar : 0 < min p (1-p) := lt_min hp (by linarith)
  have hr : (0 : ℝ) < correctionLength p μ := Nat.cast_pos.mpr (correctionLength_pos p μ)
  have hc : |(m : ℝ)*p-countMean μ| ≤ (correctionLength p μ : ℝ)*min p (1-p) := by
    have h := Nat.le_ceil (|(m : ℝ)*p-countMean μ| / min p (1-p))
    have hb : |(m : ℝ)*p-countMean μ| / min p (1-p) ≤ (correctionLength p μ : ℝ) := by
      unfold correctionLength
      push_cast
      linarith
    exact (div_le_iff₀ hstar).mp hb
  have hd : |((m : ℝ)*p-countMean μ) / (correctionLength p μ : ℝ)| ≤ min p (1-p) := by
    rw [abs_div, abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr (by simpa only [mul_comm] using hc)
  have hd' := abs_le.mp hd
  have hl := min_le_left p (1-p)
  have hu := min_le_right p (1-p)
  unfold correctionParameter
  constructor <;> linarith

def correctedLaw {m : ℕ} (p : ℝ) (μ : Word m → ℝ) :
    Word (m + correctionLength p μ) → ℝ :=
  joinLaw μ (BellTensorPower.productLaw (correctionParameter p μ) (correctionLength p μ))

theorem correctedLaw_isLaw {m : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {μ : Word m → ℝ} (hμ : IsLaw μ) : IsLaw (correctedLaw p μ) := by
  have ht := correctionParameter_mem hp hp1 μ
  exact ⟨joinLaw_nonneg hμ.1 (BellTensorPower.productLaw_nonneg ht.1 ht.2 _),
    joinLaw_normalized hμ.2 (BellTensorPower.productLaw_sum _ _)⟩

theorem correctedLaw_mean {m : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {μ : Word m → ℝ} (hμ : IsLaw μ) :
    countMean (correctedLaw p μ) = (m + correctionLength p μ : ℕ) * p := by
  have ht := correctionParameter_mem hp hp1 μ
  have hr : (correctionLength p μ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (correctionLength_pos p μ).ne'
  rw [correctedLaw, countMean_join _ _ hμ
    ⟨BellTensorPower.productLaw_nonneg ht.1 ht.2 _, BellTensorPower.productLaw_sum _ _⟩,
    countMean_product]
  unfold correctionParameter
  push_cast
  field_simp
  ring

theorem correctedLaw_budget {m : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {μ : Word m → ℝ} (hμ : IsLaw μ) :
    fourierBudget (correctedLaw p μ) ≤
      fourierBudget μ * (2 : ℝ) ^ correctionLength p μ := by
  have ht := correctionParameter_mem hp hp1 μ
  rw [correctedLaw, budget_joinLaw]
  apply mul_le_mul_of_nonneg_left (fourierBudget_le_dimension
    ⟨BellTensorPower.productLaw_nonneg ht.1 ht.2 _, BellTensorPower.productLaw_sum _ _⟩)
  exact (zero_le_one.trans (fourierBudget_ge_one hμ.2))

def correctedBlock {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (μ : Word m → ℝ) (hμ : IsLaw μ) : MeanBlock p where
  size := m + correctionLength p μ
  positive := by omega
  law := correctedLaw p μ
  probability := correctedLaw_isLaw hp hp1 hμ
  mean_exact := correctedLaw_mean hp hp1 hμ

theorem correctedBlock_rate_bound {m : ℕ} (hm : 0 < m) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (μ : Word m → ℝ) (hμ : IsLaw μ) :
    (correctedBlock hm hp hp1 μ hμ).rate ≤
      (((Real.log (fourierBudget μ) + (correctionLength p μ : ℝ) * Real.log 2) /
        (m : ℝ) : ℝ) : EReal) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hB : 0 < fourierBudget μ := zero_lt_one.trans_le (fourierBudget_ge_one hμ.2)
  have hC : 0 < fourierBudget (correctedLaw p μ) :=
    zero_lt_one.trans_le (fourierBudget_ge_one (correctedLaw_isLaw hp hp1 hμ).2)
  have hlog := Real.log_le_log hC (correctedLaw_budget hp hp1 hμ)
  rw [Real.log_mul hB.ne' (pow_ne_zero _ (by norm_num)), Real.log_pow] at hlog
  have hnum : 0 ≤ Real.log (fourierBudget μ) +
      (correctionLength p μ : ℝ) * Real.log 2 := by
    exact add_nonneg (Real.log_nonneg (fourierBudget_ge_one hμ.2))
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  apply EReal.coe_le_coe_iff.mpr
  change Real.log (fourierBudget (correctedLaw p μ)) /
    ((m + correctionLength p μ : ℕ) : ℝ) ≤ _
  calc
    _ ≤ (Real.log (fourierBudget μ) +
        (correctionLength p μ : ℝ) * Real.log 2) /
        ((m + correctionLength p μ : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left hnum hm' (by
      push_cast
      exact le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- A finite robust converse. Every normalized block can be corrected to
the exact mean, with a fully bounded preparation overhead. -/
theorem meanCost_le_approx_block {m : ℕ} (hm : 0 < m) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (μ : Word m → ℝ) (hμ : IsLaw μ) :
    meanCost p ≤ ((Real.log (fourierBudget μ) / (m : ℝ) +
      (2 * totalVariation (BellTensorPower.productLaw p m) μ / min p (1-p) +
        2 / (m : ℝ)) * Real.log 2 : ℝ) : EReal) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hstar : 0 < min p (1-p) := lt_min hp (by linarith)
  have hd := countMean_difference_le (BellTensorPower.productLaw p m) μ
  rw [countMean_product] at hd
  have hr := (correctionLength_bound hp hp1 μ).trans
    (add_le_add (div_le_div_of_nonneg_right hd hstar.le) le_rfl)
  calc
    meanCost p ≤ (correctedBlock hm hp hp1 μ hμ).rate := meanCost_le_rate _
    _ ≤ _ := (correctedBlock_rate_bound hm hp hp1 μ hμ).trans (by
      apply EReal.coe_le_coe_iff.mpr
      calc
        _ ≤ (Real.log (fourierBudget μ) +
            (2 * m * totalVariation (BellTensorPower.productLaw p m) μ /
              min p (1-p) + 2) * Real.log 2) / (m : ℝ) := by
          exact div_le_div_of_nonneg_right
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr
              (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))) hm'.le
        _ = _ := by field_simp)

/-- No concentration hypothesis on the approximating laws is needed in
the converse: total variation controls the bounded mean observable. -/
theorem meanCost_le_approximation_rate {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (S : FourierApproximation (fun n => BellTensorPower.productLaw p (n+1))) :
    meanCost p ≤ S.rate := by
  let e : ℕ → ℝ := fun n =>
    (2 * totalVariation (BellTensorPower.productLaw p (n+1)) (S.law n) /
      min p (1-p) + 2 / ((n : ℝ)+1)) * Real.log 2
  have he : Tendsto e atTop (𝓝 0) := by
    have ht := ((tendsto_const_nhds (x := (2 : ℝ))).mul S.vanishing).div_const
      (min p (1-p))
    have hn : Tendsto (fun n : ℕ => 2 / ((n : ℝ)+1)) atTop (𝓝 0) := by
      simpa only [mul_zero, mul_one_div] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [e, mul_zero, zero_div, zero_add, zero_mul] using
      (ht.add hn).mul_const (Real.log 2)
  calc
    meanCost p ≤ limsup (fun n =>
        ((Real.log (fourierBudget (S.law n)) / ((n : ℝ)+1) + e n : ℝ) : EReal)) atTop := by
      have h := limsup_le_limsup (f := atTop)
        (Filter.Eventually.of_forall (fun n : ℕ =>
          meanCost_le_approx_block (Nat.succ_pos n) hp hp1 (S.law n) (S.probability n)))
        (by isBoundedDefault) (by isBoundedDefault)
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, Nat.succ_eq_add_one,
        limsup_const, e] using h
    _ ≤ S.rate := limsup_le_of_vanishing_add he (Filter.Eventually.of_forall fun _ => le_rfl)

theorem meanCost_le_fourierCost {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    meanCost p ≤ fourierCost (fun n => BellTensorPower.productLaw p (n+1)) := by
  apply le_sInf
  rintro r ⟨S, rfl⟩
  exact meanCost_le_approximation_rate hp hp1 S

theorem fourierCost_le_meanCost {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    fourierCost (fun n => BellTensorPower.productLaw p (n+1)) ≤ meanCost p := by
  apply le_sInf
  rintro r ⟨S, rfl⟩
  exact BellMeanSufficiency.mean_block_sufficient S.positive hp hp1
    S.law S.probability S.mean_exact

/-- Exact equality of the literal mean-constrained finite-block infimum
and the vanishing-total-variation product-law preparation cost. -/
theorem meanCost_eq_fourierCost {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    meanCost p = fourierCost (fun n => BellTensorPower.productLaw p (n+1)) :=
  le_antisymm (meanCost_le_fourierCost hp hp1) (fourierCost_le_meanCost hp hp1)

/-- The mean-constrained infimum equals the infimum of actual CP/TP/PPT
channel preparation rates for the actual i.i.d. Bell tensor states. -/
theorem iid_quantumCost_eq_meanCost {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    quantumCost (fun n => BellTensorPower.groupedTensor p (n+1)) = meanCost p := by
  rw [BellAsymptotic.iid_asymptotic_fourier_cost p hp.le hp1.le,
    ← meanCost_eq_fourierCost hp hp1]

end Extensions.BellMeanCorrection
