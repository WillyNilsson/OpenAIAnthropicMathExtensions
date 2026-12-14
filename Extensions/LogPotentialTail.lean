import Extensions.LogPotentialKernel
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Quantitative logarithmic tails from actual local mass bounds

The small-ball hypothesis bounds the mass of actual metric balls.  Layer cake
is applied to a difference of two finite continuous kernels; the singular point
therefore retains its correct cutoff value throughout the proof.

Willy Nilsson directed the research. ChatGPT performed the formalization.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Extensions.LogPotentialTail

open Extensions.LogPotentialKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Quantitative local mass control at the normalization anchor. -/
def SmallBall (μ : ProbabilityMeasure X) (a : X) (C α r0 : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < r0 →
    (μ : Measure X) (Metric.ball a t) ≤ ENNReal.ofReal (C * t ^ α)

/-- Open-set Portmanteau preserves the same local constants in a weak limit. -/
theorem SmallBall.of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {a : X} {C α r0 : ℝ} (hμ : Tendsto μs L (𝓝 μ))
    (hball : ∀ᶠ i in L, SmallBall (μs i) a C α r0) :
    SmallBall μ a C α r0 := by
  intro t ht ht0
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ
    Metric.isOpen_ball).trans ?_
  exact liminf_le_of_frequently_le' ((hball.mono fun i hi => hi t ht ht0).frequently)

omit [MeasurableSpace X] [BorelSpace X] in
/-- A positive superlevel of a cutoff difference lies in an exponentially small ball. -/
theorem logKernel_sub_superlevel_subset_ball (a : X) {M N t : ℝ}
    (hMN : M ≤ N) (ht : 0 < t) :
    {z : X | t < logKernel M a z - logKernel N a z} ⊆
      Metric.ball a (Real.exp (-(M + t))) := by
  intro z hz
  change t < logKernel M a z - logKernel N a z at hz
  have he : Real.exp (-N) ≤ Real.exp (-M) :=
    Real.exp_le_exp.mpr (neg_le_neg hMN)
  have hd : dist a z < Real.exp (-M) := by
    by_contra h
    have hM : Real.exp (-M) ≤ dist a z := le_of_not_gt h
    have hN : Real.exp (-N) ≤ dist a z := he.trans hM
    simp only [logKernel, max_eq_left hM, max_eq_left hN, sub_self] at hz
    exact (not_lt_of_ge ht.le) hz
  have hKM : logKernel M a z = -M := by
    rw [logKernel, max_eq_right hd.le, Real.log_exp]
  have hlog : Real.log (max (dist a z) (Real.exp (-N))) < -(M + t) := by
    change t < logKernel M a z - Real.log (max (dist a z) (Real.exp (-N))) at hz
    rw [hKM] at hz
    linarith
  have hpos : 0 < max (dist a z) (Real.exp (-N)) :=
    lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hmax := (Real.log_lt_iff_lt_exp hpos).mp hlog
  change dist z a < Real.exp (-(M + t))
  rw [dist_comm]
  exact (le_max_left _ _).trans_lt hmax

variable [CompactSpace X]

/-- The two finite truncations differ by at most the exact local-mass tail bound. -/
theorem SmallBall.truncated_sub_le {μ : ProbabilityMeasure X} {a : X} {C α r0 M N : ℝ}
    (hball : SmallBall μ a C α r0) (hC : 0 ≤ C) (hα : 0 < α)
    (hMN : M ≤ N) (hr : Real.exp (-M) < r0) :
    0 ≤ truncated μ M a - truncated μ N a ∧
      truncated μ M a - truncated μ N a ≤ (C / α) * Real.exp (-α * M) := by
  have hnonneg : ∀ z : X, 0 ≤ logKernel M a z - logKernel N a z :=
    fun z => sub_nonneg.mpr (logKernel_antitone a z hMN)
  have hint : Integrable (fun z => logKernel M a z - logKernel N a z) (μ : Measure X) :=
    (integrable_logKernel μ M a).sub (integrable_logKernel μ N a)
  have htail : IntegrableOn
      (fun t : ℝ => (C * Real.exp (-α * M)) * Real.exp (-α * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0).const_mul _
  have htailIntegral :
      (∫ t : ℝ in Ioi 0, (C * Real.exp (-α * M)) * Real.exp (-α * t)) =
        (C / α) * Real.exp (-α * M) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hα) 0]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    ring
  have hlin : ENNReal.ofReal (truncated μ M a - truncated μ N a) ≤
      ENNReal.ofReal ((C / α) * Real.exp (-α * M)) := by
    calc
      ENNReal.ofReal (truncated μ M a - truncated μ N a) =
          ∫⁻ z, ENNReal.ofReal (logKernel M a z - logKernel N a z) ∂(μ : Measure X) := by
        rw [truncated, truncated, ← integral_sub (integrable_logKernel μ M a)
          (integrable_logKernel μ N a)]
        exact ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg)
      _ = ∫⁻ t : ℝ in Ioi 0,
          (μ : Measure X) {z | t < logKernel M a z - logKernel N a z} :=
        lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hnonneg) hint.aemeasurable
      _ ≤ ∫⁻ t : ℝ in Ioi 0,
          ENNReal.ofReal ((C * Real.exp (-α * M)) * Real.exp (-α * t)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := ht
        have hrad : Real.exp (-(M + t)) < r0 :=
          (Real.exp_lt_exp.mpr (by linarith)).trans hr
        calc
          (μ : Measure X) {z | t < logKernel M a z - logKernel N a z} ≤
              (μ : Measure X) (Metric.ball a (Real.exp (-(M + t)))) :=
            measure_mono (logKernel_sub_superlevel_subset_ball a hMN ht)
          _ ≤ ENNReal.ofReal (C * (Real.exp (-(M + t))) ^ α) :=
            hball _ (Real.exp_pos _) hrad
          _ = ENNReal.ofReal ((C * Real.exp (-α * M)) * Real.exp (-α * t)) := by
            congr 1
            rw [Real.rpow_def_of_pos (Real.exp_pos _) α, Real.log_exp, mul_assoc,
              ← Real.exp_add]
            congr 2
            ring
      _ = ENNReal.ofReal ((C / α) * Real.exp (-α * M)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal htail
          (Eventually.of_forall (fun t => by positivity)), htailIntegral]
  exact ⟨sub_nonneg.mpr (truncated_antitone μ a hMN),
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlin⟩

/-- The same finite tail estimate gives a real lower bound on the infimum potential. -/
theorem SmallBall.truncated_lower_potential
    {μ : ProbabilityMeasure X} {a : X} {C α r0 M : ℝ}
    (hball : SmallBall μ a C α r0) (hC : 0 ≤ C) (hα : 0 < α)
    (hr : Real.exp (-M) < r0) :
    ((truncated μ M a - (C / α) * Real.exp (-α * M) : ℝ) : EReal) ≤
      potential μ a := by
  change _ ≤ ⨅ n : ℕ, (truncated μ (n : ℝ) a : EReal)
  refine le_iInf fun n => EReal.coe_le_coe ?_
  by_cases hn : M ≤ (n : ℝ)
  · have htail := (hball.truncated_sub_le hC hα hn hr).2
    linarith
  · have hmono := truncated_antitone μ a (le_of_not_ge hn)
    have hnonneg : 0 ≤ (C / α) * Real.exp (-α * M) := by positivity
    linarith

/-- Local power decay rules out negative infinity, identifying the potential with a real number. -/
theorem SmallBall.potential_eq_coe_toReal
    {μ : ProbabilityMeasure X} {a : X} {C α r0 : ℝ}
    (hball : SmallBall μ a C α r0) (hC : 0 ≤ C) (hα : 0 < α) (hr0 : 0 < r0) :
    potential μ a = ((potential μ a).toReal : EReal) := by
  have hr : Real.exp (-(-Real.log (r0 / 2))) < r0 := by
    rw [neg_neg, Real.exp_log (by linarith : 0 < r0 / 2)]
    linarith
  have hlower := hball.truncated_lower_potential hC hα hr
  have hbot : potential μ a ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlower
  have htop : potential μ a ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (potential_le_truncated_nat μ a 0)
  exact (EReal.coe_toReal htop hbot).symm

/-- The quantitative approximation holds for every real cutoff in the small-ball regime. -/
theorem SmallBall.truncated_sub_toReal
    {μ : ProbabilityMeasure X} {a : X} {C α r0 M : ℝ}
    (hball : SmallBall μ a C α r0) (hC : 0 ≤ C) (hα : 0 < α)
    (hr : Real.exp (-M) < r0) :
    0 ≤ truncated μ M a - (potential μ a).toReal ∧
      truncated μ M a - (potential μ a).toReal ≤ (C / α) * Real.exp (-α * M) := by
  have hfinite := hball.potential_eq_coe_toReal hC hα ((Real.exp_pos _).trans hr)
  have hlower := hball.truncated_lower_potential hC hα hr
  rw [hfinite, EReal.coe_le_coe_iff] at hlower
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hupper : potential μ a ≤ (truncated μ M a : EReal) :=
    (potential_le_truncated_nat μ a n).trans
      (EReal.coe_le_coe (truncated_antitone μ a hn.le))
  rw [hfinite, EReal.coe_le_coe_iff] at hupper
  constructor <;> linarith

/-- A finite real anchor and the uniform quantitative error for all natural cutoffs. -/
theorem SmallBall.exists_finite_potential
    {μ : ProbabilityMeasure X} {a : X} {C α r0 : ℝ}
    (hball : SmallBall μ a C α r0) (hC : 0 ≤ C) (hα : 0 < α) (hr0 : 0 < r0) :
    ∃ A : ℝ, potential μ a = (A : EReal) ∧
      ∀ m : ℕ, Real.exp (-(m : ℝ)) < r0 →
        0 ≤ truncated μ (m : ℝ) a - A ∧
          truncated μ (m : ℝ) a - A ≤ (C / α) * Real.exp (-α * (m : ℝ)) := by
  exact ⟨(potential μ a).toReal, hball.potential_eq_coe_toReal hC hα hr0,
    fun _ hr => hball.truncated_sub_toReal hC hα hr⟩

end Extensions.LogPotentialTail
