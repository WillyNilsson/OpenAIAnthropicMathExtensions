import Extensions.LogPotentialWeak
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Identification with the ordinary logarithmic integral

A local power bound first rules out an atom at the anchor.  Cutoff kernels
then converge almost everywhere to the ordinary real logarithm of distance.
Fatou's lemma and the established finite cutoff bound prove integrability;
antitone convergence identifies the cutoff-defined potential with the actual
Bochner integral.  Thus the totalized value `Real.log 0 = 0` is used only on
a set whose measure has been proved to be zero.

Willy Nilsson directed the research. ChatGPT performed the formalization.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Extensions.LogPotentialIntegral

open Extensions.LogPotentialKernel Extensions.LogPotentialTail Extensions.LogPotentialWeak

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A local power bound with positive exponent excludes an atom at its center. -/
theorem SmallBall.measure_singleton_eq_zero
    {μ : ProbabilityMeasure X} {a : X} {C α r0 : ℝ}
    (hball : SmallBall μ a C α r0) (hα : 0 < α) (hr0 : 0 < r0) :
    (μ : Measure X) {a} = 0 := by
  have hneg : Tendsto (fun m : ℕ => -α * (m : ℝ)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hα)).mpr
      tendsto_natCast_atTop_atTop
  have hdecay : Tendsto (fun m : ℕ => C * Real.exp (-α * (m : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul C
  have hbound : ∀ᶠ m : ℕ in atTop,
      (μ : Measure X) {a} ≤ ENNReal.ofReal (C * Real.exp (-α * (m : ℝ))) := by
    filter_upwards [eventually_exp_neg_nat_lt hr0] with m hm
    calc
      (μ : Measure X) {a} ≤ (μ : Measure X) (Metric.ball a (Real.exp (-(m : ℝ)))) :=
        measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self (Real.exp_pos _)))
      _ ≤ ENNReal.ofReal (C * (Real.exp (-(m : ℝ))) ^ α) :=
        hball _ (Real.exp_pos _) hm
      _ = ENNReal.ofReal (C * Real.exp (-α * (m : ℝ))) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _) α, Real.log_exp]
        congr 3
        ring
  have hzero : (μ : Measure X) {a} ≤ 0 := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hdecay
    simpa only [ENNReal.ofReal_zero] using ge_of_tendsto h hbound
  exact le_antisymm hzero bot_le

/-- The singular center is absent almost everywhere under the local power bound. -/
theorem SmallBall.ae_ne_anchor
    {μ : ProbabilityMeasure X} {a : X} {C α r0 : ℝ}
    (hball : SmallBall μ a C α r0) (hα : 0 < α) (hr0 : 0 < r0) :
    ∀ᵐ z ∂(μ : Measure X), z ≠ a := by
  simpa [ae_iff] using (SmallBall.measure_singleton_eq_zero hball hα hr0)

omit [MeasurableSpace X] in
/-- Away from its center, a natural cutoff is eventually exactly the real logarithm. -/
theorem tendsto_logKernel_nat_of_ne {a z : X} (haz : a ≠ z) :
    Tendsto (fun m : ℕ => logKernel (m : ℝ) a z) atTop (𝓝 (Real.log (dist a z))) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_exp_neg_nat_lt (dist_pos.mpr haz)] with m hm
  simp only [logKernel, max_eq_left hm.le]

/-- Almost-everywhere convergence is established before using the ordinary real logarithm. -/
theorem SmallBall.ae_tendsto_logKernel
    {μ : ProbabilityMeasure X} {a : X} {C α r0 : ℝ}
    (hball : SmallBall μ a C α r0) (hα : 0 < α) (hr0 : 0 < r0) :
    ∀ᵐ z ∂(μ : Measure X),
      Tendsto (fun m : ℕ => logKernel (m : ℝ) a z) atTop (𝓝 (Real.log (dist a z))) := by
  filter_upwards [(SmallBall.ae_ne_anchor hball hα hr0)] with z hz
  exact tendsto_logKernel_nat_of_ne hz.symm

variable [BorelSpace X] [CompactSpace X]

/-- Fatou's lemma turns the finite cutoff bound into actual logarithmic integrability. -/
theorem SmallBall.integrable_log_dist
    (hdist : ∀ x z : X, dist x z ≤ 1)
    {μ : ProbabilityMeasure X} {a : X} {C α r0 : ℝ}
    (hball : SmallBall μ a C α r0) (hC : 0 ≤ C) (hα : 0 < α) (hr0 : 0 < r0) :
    Integrable (fun z => Real.log (dist a z)) (μ : Measure X) := by
  have hconv := (SmallBall.ae_tendsto_logKernel hball hα hr0)
  have hfinite := hball.potential_eq_coe_toReal hC hα hr0
  have hnormBound : ∀ m : ℕ,
      ∫ z, ‖logKernel (m : ℝ) a z‖ ∂(μ : Measure X) ≤ -(potential μ a).toReal := by
    intro m
    have hpot := potential_le_truncated_nat μ a m
    rw [hfinite, EReal.coe_le_coe_iff] at hpot
    calc
      ∫ z, ‖logKernel (m : ℝ) a z‖ ∂(μ : Measure X) = -truncated μ (m : ℝ) a := by
        simp_rw [Real.norm_eq_abs,
          abs_of_nonpos (logKernel_nonpos hdist (m : ℝ) (Nat.cast_nonneg m) a _)]
        rw [integral_neg]
        rfl
      _ ≤ -(potential μ a).toReal := neg_le_neg hpot
  have hfatou :
      ∫⁻ z, ‖Real.log (dist a z)‖ₑ ∂(μ : Measure X) ≤
        liminf (fun m : ℕ => ∫⁻ z, ‖logKernel (m : ℝ) a z‖ₑ ∂(μ : Measure X)) atTop := by
    calc
      ∫⁻ z, ‖Real.log (dist a z)‖ₑ ∂(μ : Measure X) =
          ∫⁻ z, liminf (fun m : ℕ => ‖logKernel (m : ℝ) a z‖ₑ) atTop ∂(μ : Measure X) := by
        apply lintegral_congr_ae
        filter_upwards [hconv] with z hz
        exact hz.enorm.liminf_eq.symm
      _ ≤ liminf (fun m : ℕ => ∫⁻ z, ‖logKernel (m : ℝ) a z‖ₑ ∂(μ : Measure X)) atTop :=
        lintegral_liminf_le' (fun m => (integrable_logKernel μ (m : ℝ) a).aemeasurable.enorm)
  have hliminf :
      liminf (fun m : ℕ => ∫⁻ z, ‖logKernel (m : ℝ) a z‖ₑ ∂(μ : Measure X)) atTop ≤
        ENNReal.ofReal (-(potential μ a).toReal) := by
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    apply Eventually.of_forall
    intro m
    rw [← ofReal_integral_norm_eq_lintegral_enorm (integrable_logKernel μ (m : ℝ) a)]
    exact ENNReal.ofReal_le_ofReal (hnormBound m)
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun m : ℕ => (integrable_logKernel μ (m : ℝ) a).aestronglyMeasurable) hconv, ?_⟩
  exact lt_of_le_of_lt (hfatou.trans hliminf) ENNReal.ofReal_lt_top

/-- The actual cutoff integrals converge to the ordinary logarithmic integral. -/
theorem SmallBall.tendsto_truncated_integral
    (hdist : ∀ x z : X, dist x z ≤ 1)
    {μ : ProbabilityMeasure X} {a : X} {C α r0 : ℝ}
    (hball : SmallBall μ a C α r0) (hC : 0 ≤ C) (hα : 0 < α) (hr0 : 0 < r0) :
    Tendsto (fun m : ℕ => truncated μ (m : ℝ) a) atTop
      (𝓝 (∫ z, Real.log (dist a z) ∂(μ : Measure X))) := by
  apply integral_tendsto_of_tendsto_of_antitone
    (fun m => integrable_logKernel μ (m : ℝ) a)
    (SmallBall.integrable_log_dist hdist hball hC hα hr0) ?_
    ((SmallBall.ae_tendsto_logKernel hball hα hr0))
  apply Eventually.of_forall
  intro z m n hmn
  exact logKernel_antitone a z (show (m : ℝ) ≤ (n : ℝ) by exact_mod_cast hmn)

/-- The cutoff-defined extended-real potential equals the actual finite logarithmic integral. -/
theorem SmallBall.potential_eq_integral_log_dist
    (hdist : ∀ x z : X, dist x z ≤ 1)
    {μ : ProbabilityMeasure X} {a : X} {C α r0 : ℝ}
    (hball : SmallBall μ a C α r0) (hC : 0 ≤ C) (hα : 0 < α) (hr0 : 0 < r0) :
    potential μ a = ((∫ z, Real.log (dist a z) ∂(μ : Measure X) : ℝ) : EReal) := by
  exact tendsto_nhds_unique (tendsto_truncated_nat μ a)
    (EReal.tendsto_coe.mpr (SmallBall.tendsto_truncated_integral hdist hball hC hα hr0))

end Extensions.LogPotentialIntegral
