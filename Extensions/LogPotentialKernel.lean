import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Truncated logarithmic kernels and actual probability integrals

The logarithmic cutoff stays strictly positive before applying `Real.log`.
The untruncated potential is an extended-real infimum, so a singularity is
not replaced by the totalized value of the real logarithm at zero.

Willy Nilsson directed the research. ChatGPT performed the formalization.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace Extensions.LogPotentialKernel

variable {X : Type*} [MetricSpace X]

/-- A real logarithmic kernel with an exponential lower cutoff. -/
def logKernel (M : ℝ) (x z : X) : ℝ :=
  Real.log (max (dist x z) (Real.exp (-M)))

/-- The kernel is jointly continuous in its two spatial arguments. -/
theorem logKernel_continuous (M : ℝ) :
    Continuous (fun p : X × X => logKernel M p.1 p.2) := by
  unfold logKernel
  exact ((continuous_fst.dist continuous_snd).max continuous_const).log
    (fun _ => ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)))

/-- Every cutoff has the asserted lower bound, even for a negative level. -/
theorem neg_le_logKernel (M : ℝ) (x z : X) : -M ≤ logKernel M x z := by
  unfold logKernel
  calc
    -M = Real.log (Real.exp (-M)) := (Real.log_exp _).symm
    _ ≤ Real.log (max (dist x z) (Real.exp (-M))) :=
      Real.log_le_log (Real.exp_pos _) (le_max_right _ _)

/-- On a space of diameter at most one, a nonnegative cutoff is nonpositive. -/
theorem logKernel_nonpos (hdist : ∀ x z : X, dist x z ≤ 1)
    (M : ℝ) (hM : 0 ≤ M) (x z : X) : logKernel M x z ≤ 0 := by
  unfold logKernel
  apply Real.log_nonpos
  · exact le_trans (dist_nonneg : 0 ≤ dist x z) (le_max_left _ _)
  · exact max_le (hdist x z) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hM))

/-- Increasing the truncation level decreases the logarithmic kernel. -/
theorem logKernel_antitone (x z : X) : Antitone (fun M : ℝ => logKernel M x z) := by
  intro M N hMN
  unfold logKernel
  apply Real.log_le_log
  · exact lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  · exact max_le_max_left _ (Real.exp_le_exp.mpr (neg_le_neg hMN))

/-- The kernel has its actual singular-point cutoff value. -/
@[simp] theorem logKernel_self (M : ℝ) (x : X) : logKernel M x x = -M := by
  simp [logKernel, le_of_lt (Real.exp_pos (-M))]

@[simp] theorem logKernel_zero (hdist : ∀ x z : X, dist x z ≤ 1) (x z : X) :
    logKernel 0 x z = 0 := by
  simp only [logKernel, neg_zero, Real.exp_zero, max_eq_right (hdist x z), Real.log_one]

variable [MeasurableSpace X]

/-- The cutoff potential is the actual Bochner integral against the probability measure. -/
def truncated (μ : ProbabilityMeasure X) (M : ℝ) (x : X) : ℝ :=
  ∫ z, logKernel M x z ∂(μ : Measure X)

/-- The extended-real potential preserves a possible value of negative infinity. -/
def potential (μ : ProbabilityMeasure X) (x : X) : EReal :=
  ⨅ m : ℕ, (truncated μ (m : ℝ) x : EReal)

/-- Each natural cutoff bounds the actual infimum potential from above. -/
theorem potential_le_truncated_nat (μ : ProbabilityMeasure X) (x : X) (m : ℕ) :
    potential μ x ≤ (truncated μ (m : ℝ) x : EReal) :=
  iInf_le _ m

variable [CompactSpace X] [BorelSpace X]

/-- A cutoff kernel regarded as a continuous test function. -/
def kernelMap (M : ℝ) (x : X) : C(X, ℝ) :=
  ⟨logKernel M x, (logKernel_continuous M).comp (continuous_const.prodMk continuous_id)⟩

/-- The same actual test function in the bounded-continuous weak-convergence API. -/
def kernelBCF (M : ℝ) (x : X) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact (kernelMap M x)

omit [MeasurableSpace X] [CompactSpace X] [BorelSpace X] in
@[simp] theorem kernelMap_apply (M : ℝ) (x z : X) :
    kernelMap M x z = logKernel M x z := rfl

omit [MeasurableSpace X] [BorelSpace X] in
@[simp] theorem kernelBCF_apply (M : ℝ) (x z : X) :
    kernelBCF M x z = logKernel M x z := rfl

/-- All the displayed real integrals exist; this is not an implicit integrability premise. -/
theorem integrable_logKernel (μ : ProbabilityMeasure X) (M : ℝ) (x : X) :
    Integrable (logKernel M x) (μ : Measure X) :=
  (kernelBCF M x).integrable _

/-- The integral inherits the antitone cutoff order. -/
theorem truncated_antitone (μ : ProbabilityMeasure X) (x : X) :
    Antitone (fun M : ℝ => truncated μ M x) := by
  intro M N hMN
  exact integral_mono (integrable_logKernel μ N x) (integrable_logKernel μ M x)
    (fun z => logKernel_antitone x z hMN)

/-- The probability normalization gives the lower bound without a mass factor. -/
theorem neg_le_truncated (μ : ProbabilityMeasure X) (M : ℝ) (x : X) :
    -M ≤ truncated μ M x := by
  have h := integral_mono (integrable_const (-M)) (integrable_logKernel μ M x)
    (fun z => neg_le_logKernel M x z)
  simpa [truncated] using h

omit [CompactSpace X] [BorelSpace X] in
/-- The cutoff integrals are nonpositive when the space has diameter at most one. -/
theorem truncated_nonpos (hdist : ∀ x z : X, dist x z ≤ 1)
    (μ : ProbabilityMeasure X) (M : ℝ) (hM : 0 ≤ M) (x : X) :
    truncated μ M x ≤ 0 := by
  exact integral_nonpos (fun z => logKernel_nonpos hdist M hM x z)

omit [CompactSpace X] [BorelSpace X] in
@[simp] theorem truncated_zero (hdist : ∀ x z : X, dist x z ≤ 1)
    (μ : ProbabilityMeasure X) (x : X) : truncated μ 0 x = 0 := by
  simp [truncated, logKernel_zero hdist]

omit [CompactSpace X] [BorelSpace X] in
/-- In particular, the infimum cannot be positive infinity. -/
theorem potential_le_zero (hdist : ∀ x z : X, dist x z ≤ 1)
    (μ : ProbabilityMeasure X) (x : X) : potential μ x ≤ 0 := by
  calc
    potential μ x ≤ (truncated μ (0 : ℝ) x : EReal) := by
      simpa using potential_le_truncated_nat μ x 0
    _ = 0 := by simp [truncated_zero hdist]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Spatial continuity of the cutoff kernel holds in the actual supremum norm. -/
theorem continuous_kernelBCF (M : ℝ) :
    Continuous (kernelBCF M : X → X →ᵇ ℝ) := by
  have h : Continuous (kernelMap M : X → C(X, ℝ)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (logKernel_continuous M)
  exact (ContinuousMap.isometryEquivBoundedOfCompact X ℝ).continuous.comp h

omit [CompactSpace X] in
/-- A weakly convergent probability measure can be paired with a test function
converging in the supremum norm. Both entries are allowed to move. -/
theorem tendsto_integral_bcf {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {fs : ι → X →ᵇ ℝ} {f : X →ᵇ ℝ}
    (hμ : Tendsto μs l (𝓝 μ)) (hf : Tendsto fs l (𝓝 f)) :
    Tendsto (fun i => ∫ z, fs i z ∂(μs i : Measure X)) l
      (𝓝 (∫ z, f z ∂(μ : Measure X))) := by
  have hfixed := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f
  have hsmall : Tendsto
      (fun i => ∫ z, (fs i - f) z ∂(μs i : Measure X)) l (𝓝 0) := by
    apply squeeze_zero_norm (fun i => (fs i - f).norm_integral_le_norm (μs i : Measure X))
    have hc : Tendsto (fun _ : ι => f) l (𝓝 f) := tendsto_const_nhds
    simpa using (hf.sub hc).norm
  have heq :
      (fun i => (∫ z, (fs i - f) z ∂(μs i : Measure X)) +
        ∫ z, f z ∂(μs i : Measure X)) =
      (fun i => ∫ z, fs i z ∂(μs i : Measure X)) := by
    funext i
    change (∫ z, fs i z - f z ∂(μs i : Measure X)) + _ = _
    rw [integral_sub ((fs i).integrable _) (f.integrable _), sub_add_cancel]
  simpa only [heq, zero_add] using hsmall.add hfixed

/-- Joint convergence of the actual cutoff integrals under weak convergence
of probability measures and convergence of the spatial point. -/
theorem tendsto_truncated (M : ℝ) {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {xs : ι → X} {x : X}
    (hμ : Tendsto μs l (𝓝 μ)) (hx : Tendsto xs l (𝓝 x)) :
    Tendsto (fun i => truncated (μs i) M (xs i)) l (𝓝 (truncated μ M x)) := by
  exact tendsto_integral_bcf hμ ((continuous_kernelBCF M).tendsto x |>.comp hx)

/-- The weak measure topology and the spatial topology give a jointly
continuous actual cutoff integral. No diameter assumption is needed. -/
theorem continuous_truncated (M : ℝ) :
    Continuous (fun p : ProbabilityMeasure X × X => truncated p.1 M p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact tendsto_truncated M (continuous_fst.tendsto p) (continuous_snd.tendsto p)

/-- With the measure fixed, the actual cutoff integral is a continuous function. -/
theorem continuous_truncated_point (μ : ProbabilityMeasure X) (M : ℝ) :
    Continuous (truncated μ M) :=
  (continuous_truncated M).comp (continuous_const.prodMk continuous_id)

/-- The cutoff integral as a continuous spatial function. -/
def truncatedMap (M : ℝ) (μ : ProbabilityMeasure X) : C(X, ℝ) :=
  ⟨truncated μ M, continuous_truncated_point μ M⟩

/-- Weak convergence gives convergence of the cutoff integrals in the
compact-open topology, which on this compact space is uniform convergence. -/
theorem continuous_truncatedMap (M : ℝ) :
    Continuous (truncatedMap M : ProbabilityMeasure X → C(X, ℝ)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_truncated M)

/-- Uniform spatial convergence of a fixed cutoff under weak convergence. -/
theorem tendstoUniformly_truncated (M : ℝ) {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) :
    TendstoUniformly (fun i x => truncated (μs i) M x) (truncated μ M) l := by
  have h : Tendsto
      (fun i => BoundedContinuousFunction.mkOfCompact (truncatedMap M (μs i))) l
      (𝓝 (BoundedContinuousFunction.mkOfCompact (truncatedMap M μ))) :=
    ((ContinuousMap.isometryEquivBoundedOfCompact X ℝ).continuous.comp
      (continuous_truncatedMap M)).tendsto μ |>.comp hμ
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h

end Extensions.LogPotentialKernel
