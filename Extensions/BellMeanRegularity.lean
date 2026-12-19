import Extensions.BellMeanAttainment

/-!
# Regularity of the actual finite-block mean cost

Mixing with the uniform sign law lowers a mean above one half without
increasing the literal Fourier budget. Repeating an actual finite block
before applying the existing mean correction removes its integer-rounding
overhead. These constructions give the interior threshold separation
needed for a direct strong converse, independently of potential theory.
-/

noncomputable section

namespace Extensions.BellMeanRegularity

open Finset Filter BellWalsh BellFourierFilter BellBlockLaws BellAsymptotic
open BellMeanCorrection BellBlockConcentration
open scoped Topology

variable {n : ℕ}

def uniformMix (t : ℝ) (μ : Word n → ℝ) : Word n → ℝ :=
  fun s => t*μ s + (1-t)*BellTensorPower.productLaw (1/2) n s

theorem uniformLaw_budget (n : ℕ) :
    fourierBudget (BellTensorPower.productLaw (1/2) n) = 1 := by
  rw [BellTensorPower.productLaw_budget]
  norm_num

theorem uniformMix_isLaw {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {μ : Word n → ℝ} (hμ : IsLaw μ) : IsLaw (uniformMix t μ) := by
  constructor
  · intro s
    exact add_nonneg (mul_nonneg ht (hμ.1 s))
      (mul_nonneg (sub_nonneg.mpr ht1)
        (BellTensorPower.productLaw_nonneg (by norm_num) (by norm_num) n s))
  · simp only [uniformMix, Finset.sum_add_distrib, ← Finset.mul_sum,
      hμ.2, BellTensorPower.productLaw_sum]
    ring

theorem countMean_uniformMix (t : ℝ) (μ : Word n → ℝ) :
    countMean (uniformMix t μ) = t*countMean μ + (1-t)*(n : ℝ)/2 := by
  unfold uniformMix countMean
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h := countMean_product (1/2) n
  change (∑ s, BellTensorPower.productLaw (1/2) n s * (plusCount s : ℝ)) = _ at h
  rw [h]
  ring

theorem uniformMix_budget_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {μ : Word n → ℝ} (hμ : IsLaw μ) :
    fourierBudget (uniformMix t μ) ≤ fourierBudget μ := by
  have htransform (u : Word n) :
      transform (uniformMix t μ) u = t*transform μ u +
        (1-t)*transform (BellTensorPower.productLaw (1/2) n) u := by
    simp [transform, uniformMix, add_mul, mul_assoc, Finset.sum_add_distrib,
      Finset.mul_sum]
  have hB := fourierBudget_ge_one hμ.2
  calc
    fourierBudget (uniformMix t μ) ≤
        ∑ u, (|t*transform μ u| +
          |(1-t)*transform (BellTensorPower.productLaw (1/2) n) u|) := by
      simp only [fourierBudget, htransform]
      exact Finset.sum_le_sum fun u _ => abs_add_le _ _
    _ = t*fourierBudget μ + (1-t) := by
      simp only [abs_mul, abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr ht1),
        Finset.sum_add_distrib, ← Finset.mul_sum]
      change t*fourierBudget μ + (1-t)*fourierBudget (BellTensorPower.productLaw (1/2) n) = _
      rw [uniformLaw_budget, mul_one]
    _ ≤ fourierBudget μ := by nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hB)]

/-- An actual uniform mixture lowers every mean above one half to the
specified intermediate mean without increasing its Fourier budget. -/
theorem exists_lower_mean_law (hn : 0 < n) (μ : Word n → ℝ) (hμ : IsLaw μ)
    {u : ℝ} (hu : 1/2 ≤ u) (hmean : (n : ℝ)*u ≤ countMean μ) :
    ∃ ν : Word n → ℝ, IsLaw ν ∧ countMean ν = (n : ℝ)*u ∧
      fourierBudget ν ≤ fourierBudget μ := by
  by_cases hu0 : u = 1/2
  · refine ⟨BellTensorPower.productLaw (1/2) n,
      ⟨BellTensorPower.productLaw_nonneg (by norm_num) (by norm_num) n,
        BellTensorPower.productLaw_sum (1/2) n⟩, ?_, ?_⟩
    · simpa only [hu0] using countMean_product (1/2) n
    · rw [uniformLaw_budget]
      exact fourierBudget_ge_one hμ.2
  · have hu' : 1/2 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hd : 0 < countMean μ-(n : ℝ)/2 := by nlinarith
    let t := ((n : ℝ)*(u-1/2))/(countMean μ-(n : ℝ)/2)
    have ht : 0 ≤ t := div_nonneg (mul_nonneg hn'.le (by linarith)) hd.le
    have ht1 : t ≤ 1 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith
    refine ⟨uniformMix t μ, uniformMix_isLaw ht ht1 hμ, ?_, uniformMix_budget_le ht ht1 hμ⟩
    rw [countMean_uniformMix]
    have htD : t*(countMean μ-(n : ℝ)/2) = (n : ℝ)*(u-1/2) := div_mul_cancel₀ _ hd.ne'
    nlinarith

theorem meanCost_le_rate_of_mean_ge (hn : 0 < n) (μ : Word n → ℝ) (hμ : IsLaw μ)
    {u : ℝ} (hu : 1/2 ≤ u) (hmean : (n : ℝ)*u ≤ countMean μ) :
    meanCost u ≤ ((Real.log (fourierBudget μ)/(n : ℝ) : ℝ) : EReal) := by
  obtain ⟨ν, hν, hνmean, hB⟩ := exists_lower_mean_law hn μ hμ hu hmean
  let S : MeanBlock u := ⟨n, hn, ν, hν, hνmean⟩
  refine (meanCost_le_rate S).trans ?_
  apply EReal.coe_le_coe_iff.mpr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact Real.log_le_log (zero_lt_one.trans_le (fourierBudget_ge_one hν.2)) hB

/-- A real lower threshold for the mean cost gives a finite exponential
budget bound for every normalized law whose mean is above that threshold. -/
theorem exp_meanCost_lower (hn : 0 < n) (μ : Word n → ℝ) (hμ : IsLaw μ)
    {u c : ℝ} (hu : 1/2 ≤ u) (hmean : (n : ℝ)*u ≤ countMean μ)
    (hc : (c : EReal) ≤ meanCost u) :
    Real.exp ((n : ℝ)*c) ≤ fourierBudget μ := by
  have h := EReal.coe_le_coe_iff.mp
    (hc.trans (meanCost_le_rate_of_mean_ge hn μ hμ hu hmean))
  have hlog : (n : ℝ)*c ≤ Real.log (fourierBudget μ) := by
    have hd := (le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp h
    nlinarith
  have hB : 0 < fourierBudget μ := zero_lt_one.trans_le (fourierBudget_ge_one hμ.2)
  simpa only [Real.exp_log hB] using Real.exp_le_exp.mpr hlog

theorem meanCost_mono_above_half {p u : ℝ} (hp : 1/2 ≤ p) (hpu : p ≤ u) :
    meanCost p ≤ meanCost u := by
  unfold meanCost
  apply le_sInf
  rintro r ⟨S, rfl⟩
  apply meanCost_le_rate_of_mean_ge S.positive S.law S.probability hp
  rw [S.mean_exact]
  exact mul_le_mul_of_nonneg_left hpu (Nat.cast_nonneg S.size)

theorem meanCost_half : meanCost (1/2) = 0 := by
  let S : MeanBlock (1/2) := {
    size := 1
    positive := by decide
    law := BellTensorPower.productLaw (1/2) 1
    probability := ⟨BellTensorPower.productLaw_nonneg (by norm_num) (by norm_num) 1,
      BellTensorPower.productLaw_sum (1/2) 1⟩
    mean_exact := countMean_product (1/2) 1
  }
  apply le_antisymm
  · simpa only [MeanBlock.rate, S, uniformLaw_budget, Real.log_one, zero_div,
      EReal.coe_zero] using meanCost_le_rate S
  · exact meanCost_nonneg (1/2)

theorem meanCost_le_block_with_mean_rounding (hn : 0 < n)
    {p u : ℝ} (hp : 0 < p) (hp1 : p < 1) (μ : Word n → ℝ) (hμ : IsLaw μ)
    (hmean : countMean μ = (n : ℝ)*u) :
    meanCost p ≤ ((Real.log (fourierBudget μ)/(n : ℝ) +
      (|p-u|/min p (1-p) + 2/(n : ℝ))*Real.log 2 : ℝ) : EReal) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr := correctionLength_bound hp hp1 μ
  rw [hmean, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hr
  refine (meanCost_le_rate (correctedBlock hn hp hp1 μ hμ)).trans
    ((correctedBlock_rate_bound hn hp hp1 μ hμ).trans ?_)
  apply EReal.coe_le_coe_iff.mpr
  calc
    (Real.log (fourierBudget μ)+(correctionLength p μ : ℝ)*Real.log 2)/(n : ℝ) ≤
        (Real.log (fourierBudget μ)+
          ((n : ℝ)*|p-u|/min p (1-p)+2)*Real.log 2)/(n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hn'.le
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hr
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
    _ = _ := by field_simp

/-- Repetition of the actual block removes the rounding term in the
finite correction bound. No continuity of the cost is assumed. -/
theorem meanCost_le_block_with_mean (hn : 0 < n)
    {p u : ℝ} (hp : 0 < p) (hp1 : p < 1) (μ : Word n → ℝ) (hμ : IsLaw μ)
    (hmean : countMean μ = (n : ℝ)*u) :
    meanCost p ≤ ((Real.log (fourierBudget μ)/(n : ℝ) +
      (|p-u|/min p (1-p))*Real.log 2 : ℝ) : EReal) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrep (k : ℕ) :
      meanCost p ≤ ((Real.log (fourierBudget μ)/(n : ℝ) +
        (|p-u|/min p (1-p)+2/(((k+1 : ℕ) : ℝ)*(n : ℝ)))*Real.log 2 : ℝ) : EReal) := by
    have hprob : IsLaw (repeatLaw μ (k+1)) :=
      ⟨repeatLaw_nonneg hμ.1 _, repeatLaw_normalized hμ.2 _⟩
    have hrepmean : countMean (repeatLaw μ (k+1)) = (((k+1)*n : ℕ) : ℝ)*u := by
      have h := mean_repeatLaw μ (k+1) hμ.2
      change countMean (repeatLaw μ (k+1)) = ((k+1 : ℕ) : ℝ)*countMean μ at h
      rw [h, hmean, Nat.cast_mul]
      ring
    have h := meanCost_le_block_with_mean_rounding
      (Nat.mul_pos (Nat.zero_lt_succ k) hn) hp hp1 (repeatLaw μ (k+1)) hprob hrepmean
    rw [budget_repeatLaw, Real.log_pow, Nat.cast_mul] at h
    have heq : (((k+1 : ℕ) : ℝ)*Real.log (fourierBudget μ)) /
        (((k+1 : ℕ) : ℝ)*(n : ℝ)) = Real.log (fourierBudget μ)/(n : ℝ) := by
      field_simp
    simpa only [heq] using h
  have hlen : Tendsto (fun k : ℕ => (((k+1 : ℕ) : ℝ)*(n : ℝ))) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hn' BellMeanSufficiency.length_tendsto
  have he := hlen.const_div_atTop (2 : ℝ)
  have hreal := (tendsto_const_nhds (x := Real.log (fourierBudget μ)/(n : ℝ))).add
    (((tendsto_const_nhds (x := |p-u|/min p (1-p))).add he).mul_const (Real.log 2))
  have hlim : Tendsto (fun k : ℕ =>
      ((Real.log (fourierBudget μ)/(n : ℝ) +
        (|p-u|/min p (1-p)+2/(((k+1 : ℕ) : ℝ)*(n : ℝ)))*Real.log 2 : ℝ) : EReal))
      atTop (𝓝 ((Real.log (fourierBudget μ)/(n : ℝ) +
        (|p-u|/min p (1-p))*Real.log 2 : ℝ) : EReal)) := by
    simpa only [Function.comp_def, add_zero] using
      continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
  exact ge_of_tendsto' hlim hrep

theorem meanCost_le_log_two {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    meanCost p ≤ (Real.log 2 : EReal) := by
  rw [BellMeanEndpoints.meanCost_eq_fourierCost hp hp1]
  exact fourierCost_le_log_two _ (fun n =>
    ⟨BellTensorPower.productLaw_nonneg hp hp1 (n+1), BellTensorPower.productLaw_sum p (n+1)⟩)

theorem meanCost_ne_top {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : meanCost p ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (meanCost_le_log_two hp hp1)

theorem meanCost_ne_bot (p : ℝ) : meanCost p ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (meanCost_nonneg p)

def meanCostReal (p : ℝ) : ℝ := (meanCost p).toReal

theorem coe_meanCostReal {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (meanCostReal p : EReal) = meanCost p :=
  EReal.coe_toReal (meanCost_ne_top hp hp1) (meanCost_ne_bot p)

theorem meanCostReal_nonneg (p : ℝ) : 0 ≤ meanCostReal p :=
  EReal.toReal_nonneg (meanCost_nonneg p)

theorem meanCostReal_half : meanCostReal (1/2) = 0 := by
  change (meanCost (1/2)).toReal = 0
  rw [meanCost_half]
  rfl

/-- A quantitative interior continuity estimate obtained by correcting
actual repeated blocks. The source mean may include either endpoint. -/
theorem meanCostReal_correction {p u : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    meanCostReal p ≤ meanCostReal u + (|p-u|/min p (1-p))*Real.log 2 := by
  let d := (|p-u|/min p (1-p))*Real.log 2
  have hlow : ((meanCostReal p-d : ℝ) : EReal) ≤ meanCost u := by
    unfold meanCost
    apply le_sInf
    rintro r ⟨S, rfl⟩
    have h := meanCost_le_block_with_mean S.positive hp hp1 S.law S.probability S.mean_exact
    rw [← coe_meanCostReal hp.le hp1.le] at h
    apply EReal.coe_le_coe_iff.mpr
    have h' := EReal.coe_le_coe_iff.mp h
    change meanCostReal p-d ≤ Real.log (fourierBudget S.law)/(S.size : ℝ)
    dsimp [d]
    linarith
  rw [← coe_meanCostReal hu hu1] at hlow
  have h := EReal.coe_le_coe_iff.mp hlow
  dsimp [d] at h
  linarith

/-- Every strict rate gap at an interior mean above one half persists
at a strictly smaller mean. This is the exact threshold needed by the
exponential-tilt strong converse. -/
theorem exists_lower_mean_threshold {p R : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hR : (R : EReal) < meanCost p) :
    ∃ u : ℝ, 1/2 < u ∧ u < p ∧ (R : EReal) < meanCost u := by
  have hp0 : 0 < p := by linarith
  have hstar : 0 < min p (1-p) := lt_min hp0 (by linarith)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap : 0 < meanCostReal p-R := by
    rw [← coe_meanCostReal hp0.le hp1.le] at hR
    exact sub_pos.mpr (EReal.coe_lt_coe_iff.mp hR)
  let δ := min ((p-1/2)/2) ((meanCostReal p-R)*min p (1-p)/(2*Real.log 2))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδp : δ ≤ (p-1/2)/2 := min_le_left _ _
  have hδR : δ ≤ (meanCostReal p-R)*min p (1-p)/(2*Real.log 2) := min_le_right _ _
  have hu : 1/2 < p-δ := by linarith
  have hup : p-δ < p := by linarith
  have herr : δ/min p (1-p)*Real.log 2 ≤ (meanCostReal p-R)/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*Real.log 2)).mp hδR
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hstar).mpr
    nlinarith
  have hc := meanCostReal_correction hp0 hp1 (u := p-δ) (by linarith) (by linarith)
  have hd : |p-(p-δ)| = δ := by rw [sub_sub_cancel, abs_of_pos hδ]
  rw [hd] at hc
  refine ⟨p-δ, hu, hup, ?_⟩
  rw [← coe_meanCostReal (by linarith : 0 ≤ p-δ) (by linarith : p-δ ≤ 1)]
  apply EReal.coe_lt_coe_iff.mpr
  linarith

end Extensions.BellMeanRegularity
