import Extensions.LogPotentialWeak
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Compact upper envelopes for logarithmic-potential limits

The compactness argument is stated in the extended reals, including the case
where the limiting envelope is negative infinity.  A later endpoint applies
it to the actual normalized potentials from this packet.

Willy Nilsson directed the research. ChatGPT performed the formalization.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Extensions.LogPotentialEnvelope

open Extensions.LogPotentialKernel Extensions.LogPotentialTail Extensions.LogPotentialWeak

section CompactEnvelope

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]

/-- Moving-point upper control along subsequences controls a compact upper envelope.
No finite lower bound on the limiting potential or its supremum is assumed. -/
theorem compact_limsup_sup_le {K : Set X} (hK : IsCompact K)
    (F : ℕ → X → EReal) (g : X → EReal)
    (hmove : ∀ (u : ℕ → ℕ), Tendsto u atTop atTop →
      ∀ (xs : ℕ → X) (x : X), Tendsto xs atTop (𝓝 x) →
        limsup (fun n => F (u n) (xs n)) atTop ≤ g x) :
    limsup (fun n => ⨆ x ∈ K, F n x) atTop ≤ ⨆ x ∈ K, g x := by
  by_contra h
  have hlt : (⨆ x ∈ K, g x) < limsup (fun n => ⨆ x ∈ K, F n x) atTop :=
    lt_of_not_ge h
  obtain ⟨b, hb, hbl⟩ := exists_between hlt
  have hfreq : ∃ᶠ n in atTop, b < ⨆ x ∈ K, F n x :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) hbl
  obtain ⟨u, hu, hbu⟩ := subseq_forall_of_frequently
    (x := fun n : ℕ => n) (p := fun n => b < ⨆ x ∈ K, F n x) tendsto_id hfreq
  have hchoose : ∀ n : ℕ, ∃ x ∈ K, b < F (u n) x := by
    intro n
    obtain ⟨x, hx⟩ := lt_iSup_iff.mp (hbu n)
    obtain ⟨hxK, hbx⟩ := lt_iSup_iff.mp hx
    exact ⟨x, hxK, hbx⟩
  choose xs hxs hbxs using hchoose
  obtain ⟨x, hx, v, hv, hlim⟩ := hK.tendsto_subseq hxs
  have hbound := hmove (u ∘ v) (hu.comp hv.tendsto_atTop) (xs ∘ v) x hlim
  have hbelow : b ≤ limsup (fun n => F ((u ∘ v) n) ((xs ∘ v) n)) atTop :=
    le_limsup_of_frequently_le' (Filter.Eventually.frequently
      (Filter.Eventually.of_forall (fun n => (hbxs (v n)).le)))
  have hg : g x ≤ ⨆ y ∈ K, g y := le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  exact (not_le_of_gt hb) (hbelow.trans (hbound.trans hg))

end CompactEnvelope

section Potentials

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X]

/-- The actual normalized potentials satisfy the upper-envelope bound on
every compact set, with the same single finite normalization anchor. -/
theorem limsup_sup_normalizedPotential_le {K : Set X} (hK : IsCompact K)
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {a : X} {C α r0 : ℝ}
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hball : ∀ᶠ i in atTop, SmallBall (μs i) a C α r0)
    (hC : 0 ≤ C) (hα : 0 < α) (hr0 : 0 < r0) :
    limsup (fun n => ⨆ x ∈ K, normalizedPotential (μs n) a x) atTop ≤
      ⨆ x ∈ K, normalizedPotential μ a x := by
  apply compact_limsup_sup_le hK
  intro u hu xs x hx
  exact limsup_normalizedPotential_le (hμ.comp hu) hx (hu.eventually hball)
    hC hα hr0

/-- Uniform local mass constants yield uniform real-potential convergence on
the entire controlled set. Compactness of that set is not an extra premise. -/
theorem tendstoUniformlyOn_potential_toReal {ι : Type*} {L : Filter ι} [L.NeBot]
    {K : Set X} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {C α r0 : ℝ} (hμ : Tendsto μs L (𝓝 μ))
    (hball : ∀ᶠ i in L, ∀ x ∈ K, SmallBall (μs i) x C α r0)
    (hC : 0 ≤ C) (hα : 0 < α) (hr0 : 0 < r0) :
    TendstoUniformlyOn (fun i x => (potential (μs i) x).toReal)
      (fun x => (potential μ x).toReal) L K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hsmall : ∀ᶠ m : ℕ in atTop, (C / α) * Real.exp (-α * (m : ℝ)) < ε / 3 :=
    (tendsto_truncation_error C hα).eventually (gt_mem_nhds (by linarith))
  obtain ⟨m, hm, he⟩ := ((eventually_exp_neg_nat_lt hr0).and hsmall).exists
  have ht := Metric.tendstoUniformly_iff.mp (tendstoUniformly_truncated (m : ℝ) hμ)
    (ε / 3) (by linarith)
  filter_upwards [hball, ht] with i hi hti
  intro x hx
  have hlimit : SmallBall μ x C α r0 :=
    SmallBall.of_tendsto hμ (hball.mono fun j hj => hj x hx)
  have heq := (hi x hx).truncated_sub_toReal hC hα hm
  have helim := hlimit.truncated_sub_toReal hC hα hm
  have hl : dist (potential μ x).toReal (truncated μ (m : ℝ) x) ≤
      (C / α) * Real.exp (-α * (m : ℝ)) := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith [helim.1])]
    linarith [helim.2]
  have hr : dist (truncated (μs i) (m : ℝ) x) (potential (μs i) x).toReal ≤
      (C / α) * Real.exp (-α * (m : ℝ)) := by
    rw [Real.dist_eq, abs_of_nonneg heq.1]
    exact heq.2
  calc
    dist (potential μ x).toReal (potential (μs i) x).toReal ≤
        dist (potential μ x).toReal (truncated μ (m : ℝ) x) +
          dist (truncated μ (m : ℝ) x) (potential (μs i) x).toReal :=
      dist_triangle _ _ _
    _ ≤ dist (potential μ x).toReal (truncated μ (m : ℝ) x) +
        (dist (truncated μ (m : ℝ) x) (truncated (μs i) (m : ℝ) x) +
          dist (truncated (μs i) (m : ℝ) x) (potential (μs i) x).toReal) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ ≤ (C / α) * Real.exp (-α * (m : ℝ)) +
        (dist (truncated μ (m : ℝ) x) (truncated (μs i) (m : ℝ) x) +
          (C / α) * Real.exp (-α * (m : ℝ))) :=
      add_le_add hl (add_le_add le_rfl hr)
    _ < ε := by linarith [hti x]

/-- When both evaluation and normalization points have local mass control,
normalization is literally subtraction of their finite real values. -/
theorem normalizedPotential_toReal {μ : ProbabilityMeasure X} {a x : X}
    {C α r0 : ℝ} (hx : SmallBall μ x C α r0) (ha : SmallBall μ a C α r0)
    (hC : 0 ≤ C) (hα : 0 < α) (hr0 : 0 < r0) :
    (normalizedPotential μ a x).toReal =
      (potential μ x).toReal - (potential μ a).toReal := by
  rw [normalizedPotential, hx.potential_eq_coe_toReal hC hα hr0,
    ha.potential_eq_coe_toReal hC hα hr0]
  rw [EReal.toReal_sub (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
    (EReal.coe_ne_top _) (EReal.coe_ne_bot _)]

/-- Uniform local control on the evaluation set and its normalization point
gives uniform convergence of the actual finite normalized potentials. -/
theorem tendstoUniformlyOn_normalizedPotential_toReal
    {ι : Type*} {L : Filter ι} [L.NeBot] {K : Set X}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {a : X} {C α r0 : ℝ} (hμ : Tendsto μs L (𝓝 μ))
    (hball : ∀ᶠ i in L, ∀ x ∈ insert a K, SmallBall (μs i) x C α r0)
    (hC : 0 ≤ C) (hα : 0 < α) (hr0 : 0 < r0) :
    TendstoUniformlyOn (fun i x => (normalizedPotential (μs i) a x).toReal)
      (fun x => (normalizedPotential μ a x).toReal) L K := by
  have hK : ∀ᶠ i in L, ∀ x ∈ K, SmallBall (μs i) x C α r0 :=
    hball.mono fun i hi x hx => hi x (mem_insert_of_mem a hx)
  have ha : ∀ᶠ i in L, SmallBall (μs i) a C α r0 :=
    hball.mono fun i hi => hi a (by simp)
  have htarget := tendstoUniformlyOn_potential_toReal hμ hK hC hα hr0
  have hanchor := tendsto_potential_anchor_toReal hμ ha hC hα hr0
  have hlimit (x : X) (hx : x ∈ insert a K) : SmallBall μ x C α r0 :=
    SmallBall.of_tendsto hμ (hball.mono fun i hi => hi x hx)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hp := Metric.tendstoUniformlyOn_iff.mp htarget (ε / 2) (by linarith)
  have hapos : 0 < ε / 2 := by linarith
  have hap : ∀ᶠ i in L,
      dist (potential μ a).toReal (potential (μs i) a).toReal < ε / 2 := by
    have h := (Metric.tendsto_nhds.mp hanchor) (ε / 2) hapos
    simpa only [dist_comm] using h
  filter_upwards [hball, hp, hap] with i hi hpi hai
  intro x hx
  rw [normalizedPotential_toReal (hlimit x (mem_insert_of_mem a hx))
        (hlimit a (by simp)) hC hα hr0,
      normalizedPotential_toReal (hi x (mem_insert_of_mem a hx))
        (hi a (by simp)) hC hα hr0]
  exact (dist_sub_sub_le _ _ _ _).trans_lt (by linarith [hpi x hx])

end Potentials

end Extensions.LogPotentialEnvelope
