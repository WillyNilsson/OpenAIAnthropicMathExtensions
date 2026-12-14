import Extensions.LogPotentialTail
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Weak limits of normalized logarithmic potentials

The numerator is an extended-real potential and may equal negative infinity.
Only the normalization anchor receives a local small-ball hypothesis.  That
hypothesis supplies a finite, convergent anchor; it is not assumed as a
conclusion-shaped premise.

Willy Nilsson directed the research. ChatGPT performed the formalization.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Extensions.LogPotentialWeak

open Extensions.LogPotentialKernel Extensions.LogPotentialTail

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X]

/-- Normalization retains extended-real singularities of the numerator. -/
def normalizedPotential (μ : ProbabilityMeasure X) (a x : X) : EReal :=
  potential μ x - potential μ a

/-- The natural cutoffs converge to the defining extended-real infimum. -/
theorem tendsto_truncated_nat (μ : ProbabilityMeasure X) (x : X) :
    Tendsto (fun m : ℕ => (truncated μ (m : ℝ) x : EReal)) atTop
      (𝓝 (potential μ x)) := by
  apply tendsto_atTop_iInf
  intro m n hmn
  change (truncated μ (n : ℝ) x : EReal) ≤ (truncated μ (m : ℝ) x : EReal)
  exact_mod_cast truncated_antitone μ x (show (m : ℝ) ≤ (n : ℝ) by exact_mod_cast hmn)

/-- Adding a convergent finite real term is continuous even at either infinity. -/
theorem tendsto_ereal_add_real {ι : Type*} {L : Filter ι}
    {u : ι → EReal} {v : ι → ℝ} {a : EReal} {b : ℝ}
    (hu : Tendsto u L (𝓝 a)) (hv : Tendsto v L (𝓝 b)) :
    Tendsto (fun i => u i + (v i : EReal)) L (𝓝 (a + (b : EReal))) := by
  exact (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot b))
    (Or.inr (EReal.coe_ne_top b))).tendsto.comp
      (hu.prodMk_nhds (EReal.tendsto_coe.mpr hv))

/-- The quantitative tail appearing in the small-ball estimate tends to zero. -/
theorem tendsto_truncation_error (C : ℝ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun m : ℕ => (C / α) * Real.exp (-α * (m : ℝ))) atTop (𝓝 0) := by
  have hneg : Tendsto (fun m : ℕ => -α * (m : ℝ)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hα)).mpr
      tendsto_natCast_atTop_atTop
  simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (C / α)

/-- Every positive radius eventually contains the exponentially small cutoff radius. -/
theorem eventually_exp_neg_nat_lt {r0 : ℝ} (hr0 : 0 < r0) :
    ∀ᶠ m : ℕ in atTop, Real.exp (-(m : ℝ)) < r0 := by
  have h := tendsto_truncation_error 1 (α := 1) zero_lt_one
  have h' : Tendsto (fun m : ℕ => Real.exp (-(m : ℝ))) atTop (𝓝 0) := by
    simpa using h
  exact h'.eventually (gt_mem_nhds hr0)

/-- Moving points require no local integrability hypothesis for the upper inequality. -/
theorem limsup_potential_le {ι : Type*} {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {xs : ι → X} {x : X}
    (hμ : Tendsto μs L (𝓝 μ)) (hx : Tendsto xs L (𝓝 x)) :
    limsup (fun i => potential (μs i) (xs i)) L ≤ potential μ x := by
  apply le_iInf
  intro m
  calc
    limsup (fun i => potential (μs i) (xs i)) L ≤
        limsup (fun i => (truncated (μs i) (m : ℝ) (xs i) : EReal)) L :=
      limsup_le_limsup (Eventually.of_forall (fun i =>
        potential_le_truncated_nat (μs i) (xs i) m))
    _ = (truncated μ (m : ℝ) x : EReal) :=
      (EReal.tendsto_coe.mpr (tendsto_truncated (m : ℝ) hμ hx)).limsup_eq

/-- Explicit uniform cutoff errors turn the upper inequality into anchor convergence.

This assembly lemma is instantiated below with the error proved from actual
small-ball bounds.  The estimates need hold only eventually in both indices.
-/
theorem tendsto_potential_of_uniform_truncation_error
    {ι : Type*} {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} {a : X}
    {error : ℕ → ℝ} (hμ : Tendsto μs L (𝓝 μ))
    (herror : Tendsto error atTop (𝓝 0))
    (hlower : ∀ᶠ m : ℕ in atTop, ∀ᶠ i in L,
      ((truncated (μs i) (m : ℝ) a - error m : ℝ) : EReal) ≤
        potential (μs i) a) :
    Tendsto (fun i => potential (μs i) a) L (𝓝 (potential μ a)) := by
  apply tendsto_of_le_liminf_of_limsup_le ?_
    (limsup_potential_le hμ tendsto_const_nhds)
  have hcutoff : Tendsto
      (fun m : ℕ => ((truncated μ (m : ℝ) a - error m : ℝ) : EReal))
      atTop (𝓝 (potential μ a)) := by
    simpa only [EReal.coe_sub, EReal.coe_add, EReal.coe_neg, sub_eq_add_neg, neg_zero,
      EReal.coe_zero, add_zero] using
      tendsto_ereal_add_real (tendsto_truncated_nat μ a) herror.neg
  apply le_of_tendsto hcutoff
  filter_upwards [hlower] with m hm
  calc
    ((truncated μ (m : ℝ) a - error m : ℝ) : EReal) =
        liminf (fun i => ((truncated (μs i) (m : ℝ) a - error m : ℝ) : EReal)) L :=
      (EReal.tendsto_coe.mpr
        ((tendsto_truncated (m : ℝ) hμ tendsto_const_nhds).sub
          tendsto_const_nhds)).liminf_eq.symm
    _ ≤ liminf (fun i => potential (μs i) a) L := liminf_le_liminf hm

/-- Uniform local mass control proves convergence of the actual anchor potentials. -/
theorem tendsto_potential_anchor {ι : Type*} {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {a : X} {C α r0 : ℝ}
    (hμ : Tendsto μs L (𝓝 μ))
    (hball : ∀ᶠ i in L, SmallBall (μs i) a C α r0)
    (hC : 0 ≤ C) (hα : 0 < α) (hr0 : 0 < r0) :
    Tendsto (fun i => potential (μs i) a) L (𝓝 (potential μ a)) := by
  apply tendsto_potential_of_uniform_truncation_error hμ (tendsto_truncation_error C hα)
  filter_upwards [eventually_exp_neg_nat_lt hr0] with m hm
  filter_upwards [hball] with i hi
  exact hi.truncated_lower_potential hC hα hm

/-- The anchor limit is finite, so its real values converge as real numbers. -/
theorem tendsto_potential_anchor_toReal {ι : Type*} {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {a : X} {C α r0 : ℝ}
    (hμ : Tendsto μs L (𝓝 μ))
    (hball : ∀ᶠ i in L, SmallBall (μs i) a C α r0)
    (hC : 0 ≤ C) (hα : 0 < α) (hr0 : 0 < r0) :
    Tendsto (fun i => (potential (μs i) a).toReal) L (𝓝 (potential μ a).toReal) := by
  have hfinite := (SmallBall.of_tendsto hμ hball).potential_eq_coe_toReal hC hα hr0
  have htop : potential μ a ≠ ⊤ := by rw [hfinite]; exact EReal.coe_ne_top _
  have hbot : potential μ a ≠ ⊥ := by rw [hfinite]; exact EReal.coe_ne_bot _
  exact (EReal.tendsto_toReal htop hbot).comp
    (tendsto_potential_anchor hμ hball hC hα hr0)

/-- Weak convergence and local mass control at the anchor imply the normalized
moving-point upper bound, including a negative-infinite limiting numerator. -/
theorem limsup_normalizedPotential_le {ι : Type*} {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {xs : ι → X} {x a : X} {C α r0 : ℝ}
    (hμ : Tendsto μs L (𝓝 μ)) (hx : Tendsto xs L (𝓝 x))
    (hball : ∀ᶠ i in L, SmallBall (μs i) a C α r0)
    (hC : 0 ≤ C) (hα : 0 < α) (hr0 : 0 < r0) :
    limsup (fun i => normalizedPotential (μs i) a (xs i)) L ≤
      normalizedPotential μ a x := by
  have hanchor := tendsto_potential_anchor hμ hball hC hα hr0
  have hnegative := hanchor.neg
  have hfinite := (SmallBall.of_tendsto hμ hball).potential_eq_coe_toReal hC hα hr0
  have htop : -potential μ a ≠ ⊤ := by
    rw [hfinite, ← EReal.coe_neg]
    exact EReal.coe_ne_top _
  have hbot : -potential μ a ≠ ⊥ := by
    rw [hfinite, ← EReal.coe_neg]
    exact EReal.coe_ne_bot _
  simp only [normalizedPotential, sub_eq_add_neg]
  calc
    limsup (fun i => potential (μs i) (xs i) + -potential (μs i) a) L ≤
        limsup (fun i => potential (μs i) (xs i)) L +
          limsup (fun i => -potential (μs i) a) L :=
      EReal.limsup_add_le (Or.inr (by rwa [hnegative.limsup_eq]))
        (Or.inr (by rwa [hnegative.limsup_eq]))
    _ = limsup (fun i => potential (μs i) (xs i)) L + -potential μ a := by
      rw [hnegative.limsup_eq]
    _ ≤ potential μ x + -potential μ a :=
      add_le_add (limsup_potential_le hμ hx) le_rfl

/-- At a negative-infinite limiting numerator, the normalized values actually
converge to negative infinity.  No finite-value interpretation is substituted. -/
theorem tendsto_normalizedPotential_bot {ι : Type*} {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {xs : ι → X} {x a : X} {C α r0 : ℝ}
    (hμ : Tendsto μs L (𝓝 μ)) (hx : Tendsto xs L (𝓝 x))
    (hball : ∀ᶠ i in L, SmallBall (μs i) a C α r0)
    (hC : 0 ≤ C) (hα : 0 < α) (hr0 : 0 < r0)
    (hsingular : potential μ x = ⊥) :
    Tendsto (fun i => normalizedPotential (μs i) a (xs i)) L (𝓝 ⊥) := by
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  simpa only [normalizedPotential, hsingular, EReal.bot_sub] using
    limsup_normalizedPotential_le hμ hx hball hC hα hr0

end Extensions.LogPotentialWeak
