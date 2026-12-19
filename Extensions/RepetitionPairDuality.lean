import Extensions.RepetitionPairOptimizer
import Extensions.RepetitionRelativeEntropy

/-!
# Finite two-column duality and an attained relative-entropy minimum

The exponential tilt constructed by `RepetitionPairOptimizer` realizes the
convex-dual rate.  The comparison is the literal finite relative entropy,
with its support condition retained.  A separate lower-bound theorem also
applies to pair laws outside the positive Gram family whenever their actual
exponential moment has the same upper bound.
-/

noncomputable section
namespace Extensions.RepetitionPairDuality

open Finset Set Matrix RepetitionClassical RepetitionPairOptimizer RepetitionRelativeEntropy
open scoped Classical

variable {B : Type*} [Fintype B]

/-- Read an array as the probability vector on the actual ordered pair alphabet. -/
def asLaw (Q : Matrix B B ℝ) : B × B → ℝ := fun z => Q z.1 z.2

/-- The two-column score uses the same score on both outcome coordinates. -/
def pairScore (v : B → ℝ) : B × B → ℝ := fun z => v z.1 + v z.2

/-- The mean of the two, possibly different, pair marginals. -/
def averageMarginal (P : Matrix B B ℝ) (i : B) : ℝ :=
  ((∑ j, P i j) + ∑ j, P j i) / 2

theorem asLaw_isProb {Q : Matrix B B ℝ} (hQ : IsPairProb Q) : IsProb (asLaw Q) := by
  refine ⟨fun z => hQ.1 z.1 z.2, ?_⟩
  simpa only [asLaw, Fintype.sum_prod_type] using hQ.2

theorem moment_asLaw (Q : Matrix B B ℝ) (v : B → ℝ) :
    moment (asLaw Q) (pairScore v) = pairMoment Q v := by
  simp only [moment, asLaw, pairScore, Fintype.sum_prod_type, pairMoment]

theorem pairMoment_pos (Q : Matrix B B ℝ) (hQ : IsPairProb Q) (v : B → ℝ) :
    0 < pairMoment Q v := by
  rw [← moment_asLaw]
  exact moment_pos _ _ (asLaw_isProb hQ)

theorem expectation_pairScore (P : Matrix B B ℝ) (r v : B → ℝ)
    (hmarg : ∀ i, averageMarginal P i = r i) :
    expectation (asLaw P) (pairScore v) = 2 * targetScore r v := by
  have hcol : (∑ i, ∑ j, P i j * v j) = ∑ j, (∑ i, P i j) * v j := by
    rw [sum_comm]
    simp only [sum_mul]
  have hrow : (∑ i, ∑ j, P i j * v i) = ∑ i, (∑ j, P i j) * v i := by
    simp only [sum_mul]
  calc
    _ = (∑ i, ∑ j, P i j * v i) + ∑ i, ∑ j, P i j * v j := by
      simp only [expectation, asLaw, pairScore, Fintype.sum_prod_type,
        mul_add, sum_add_distrib]
    _ = ∑ i, ((∑ j, P i j) + ∑ j, P j i) * v i := by
      rw [hcol, hrow, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = ∑ i, 2 * (r i * v i) := by
      apply sum_congr rfl
      intro i _
      have h := hmarg i
      dsimp only [averageMarginal] at h
      have he : (∑ j, P i j) + ∑ j, P j i = 2 * r i := by linarith
      rw [he]
      ring
    _ = _ := by rw [← mul_sum]; rfl

theorem symmetric_averageMarginal (P : Matrix B B ℝ)
    (hP : ∀ i j, P i j = P j i) (r : B → ℝ) (hmarg : ∀ i, ∑ j, P i j = r i) :
    ∀ i, averageMarginal P i = r i := by
  intro i
  dsimp only [averageMarginal]
  have hcol : (∑ j, P j i) = r i := by simpa only [hP _ i] using hmarg i
  rw [hmarg, hcol]
  ring

omit [Fintype B] in
theorem supports_tilted (Q : Matrix B B ℝ) (v : B → ℝ) :
    Supports (asLaw (tilted Q v)) (asLaw Q) := by
  intro z hz hzero
  apply hz
  simp only [asLaw, tilted, show Q z.1 z.2 = 0 from hzero, zero_mul]

/-- The exact tilt cost is twice the target score when its normalization is one. -/
theorem kl_tilted (r v : B → ℝ) (hr : IsProb r) (Q : Matrix B B ℝ)
    (hQ : IsPairProb Q) (hQsymm : ∀ i j, Q i j = Q j i)
    (hmarg : ∀ i, ∑ j, tilted Q v i j = r i) :
    kl (asLaw (tilted Q v)) (asLaw Q) = 2 * targetScore r v := by
  have hμ := tilted_isPairProb r v hr Q hQ.1 hmarg
  have hnorm : pairMoment Q v = 1 := by
    change (∑ i, ∑ j, tilted Q v i j) = 1
    exact hμ.2
  have htilt : tilt (asLaw Q) (pairScore v) = asLaw (tilted Q v) := by
    ext z
    simp only [tilt, moment_asLaw, hnorm, div_one, asLaw, pairScore, tilted]
  have h := kl_tilt (asLaw (tilted Q v)) (asLaw Q) (pairScore v)
    (asLaw_isProb hμ) (asLaw_isProb hQ) (supports_tilted Q v)
  rw [htilt, kl_self, moment_asLaw, hnorm, Real.log_one,
    expectation_pairScore _ r v
      (symmetric_averageMarginal _ (tilted_symmetric Q hQsymm v) r hmarg)] at h
  linarith

/-- Gibbs' lower bound uses the actual averaged pair marginal. -/
theorem pair_cost_lower (P Q : Matrix B B ℝ) (hP : IsPairProb P) (hQ : IsPairProb Q)
    (hs : Supports (asLaw P) (asLaw Q)) (r v : B → ℝ)
    (hmarg : ∀ i, averageMarginal P i = r i) :
    2 * targetScore r v - Real.log (pairMoment Q v) ≤ kl (asLaw P) (asLaw Q) := by
  simpa only [moment_asLaw, expectation_pairScore P r v hmarg] using
    gibbs_lower (asLaw P) (asLaw Q) (pairScore v) (asLaw_isProb hP) (asLaw_isProb hQ) hs

/-- This comparison applies to arbitrary feasible pair laws, beyond the optimizing family. -/
theorem pair_cost_lower_of_moment_le_one (P Q : Matrix B B ℝ)
    (hP : IsPairProb P) (hQ : IsPairProb Q)
    (hs : Supports (asLaw P) (asLaw Q)) (r v : B → ℝ)
    (hmarg : ∀ i, averageMarginal P i = r i) (hb : pairMoment Q v ≤ 1) :
    2 * targetScore r v ≤ kl (asLaw P) (asLaw Q) := by
  have hl : Real.log (pairMoment Q v) ≤ 0 :=
    Real.log_nonpos (pairMoment_pos Q hQ v).le hb
  have h := pair_cost_lower P Q hP hQ hs r v hmarg
  linarith

/-- The actual optimal two-column exponential moment over the specified family. -/
def optimalMoment (G : Set (Matrix B B ℝ)) (v : B → ℝ) : ℝ :=
  sSup ((fun Q => pairMoment Q v) '' G)

/-- The two-column logarithmic moment, with the per-column factor one half. -/
def logMoment (G : Set (Matrix B B ℝ)) (v : B → ℝ) : ℝ :=
  Real.log (optimalMoment G v) / 2

/-- The actual finite-dimensional convex-dual rate. -/
def rate (G : Set (Matrix B B ℝ)) (r : B → ℝ) : ℝ :=
  sSup (Set.range (fun v => targetScore r v - logMoment G v))

theorem pairMoment_le_optimalMoment (G : Set (Matrix B B ℝ))
    (hG : IsCompact G) (v : B → ℝ) {Q : Matrix B B ℝ} (hQ : Q ∈ G) :
    pairMoment Q v ≤ optimalMoment G v := by
  exact le_csSup ((hG.image (continuous_pairMoment_left v)).bddAbove) ⟨Q, hQ, rfl⟩

theorem optimalMoment_le (G : Set (Matrix B B ℝ)) (hG : G.Nonempty)
    (v : B → ℝ) (c : ℝ) (h : ∀ Q ∈ G, pairMoment Q v ≤ c) : optimalMoment G v ≤ c := by
  apply csSup_le (hG.image _)
  rintro _ ⟨Q, hQ, rfl⟩
  exact h Q hQ

theorem optimalMoment_pos (G : Set (Matrix B B ℝ)) (hGcompact : IsCompact G)
    (hG : G.Nonempty) (hprob : ∀ Q ∈ G, IsPairProb Q) (v : B → ℝ) :
    0 < optimalMoment G v := by
  obtain ⟨Q, hQ⟩ := hG
  exact (pairMoment_pos Q (hprob Q hQ) v).trans_le
    (pairMoment_le_optimalMoment G hGcompact v hQ)

theorem optimalMoment_zero (G : Set (Matrix B B ℝ)) (hGcompact : IsCompact G)
    (hG : G.Nonempty) (hprob : ∀ Q ∈ G, IsPairProb Q) : optimalMoment G 0 = 1 := by
  obtain ⟨Q, hQ⟩ := hG
  apply le_antisymm
  · exact optimalMoment_le G ⟨Q, hQ⟩ 0 1 (fun P hP => (pairMoment_zero (hprob P hP)).le)
  · simpa only [pairMoment_zero (hprob Q hQ)] using
      pairMoment_le_optimalMoment G hGcompact 0 hQ

/-- A normalized tilted optimizer attains the full dual, not merely a stationary value. -/
theorem rate_eq_of_normalized (G : Set (Matrix B B ℝ))
    (hGcompact : IsCompact G) (r v : B → ℝ) (hr : IsProb r)
    (Q : Matrix B B ℝ) (hQG : Q ∈ G) (hQ : IsPairProb Q)
    (hQsymm : ∀ i j, Q i j = Q j i)
    (hmarg : ∀ i, ∑ j, tilted Q v i j = r i)
    (hbound : ∀ R ∈ G, pairMoment R v ≤ 1) :
    logMoment G v = 0 ∧ rate G r = targetScore r v ∧
      ∀ w, targetScore r w - logMoment G w ≤ rate G r := by
  have hμ := tilted_isPairProb r v hr Q hQ.1 hmarg
  have hmarg' := symmetric_averageMarginal _ (tilted_symmetric Q hQsymm v) r hmarg
  have hnorm : pairMoment Q v = 1 := hμ.2
  have hopt : optimalMoment G v = 1 := le_antisymm
    (optimalMoment_le G ⟨Q, hQG⟩ v 1 hbound)
    (by simpa only [hnorm] using pairMoment_le_optimalMoment G hGcompact v hQG)
  have hlog : logMoment G v = 0 := by simp only [logMoment, hopt, Real.log_one, zero_div]
  have hkl := kl_tilted r v hr Q hQ hQsymm hmarg
  have hupper (w : B → ℝ) : targetScore r w - logMoment G w ≤ targetScore r v := by
    have hg := pair_cost_lower (tilted Q v) Q hμ hQ (supports_tilted Q v) r w hmarg'
    rw [hkl] at hg
    have hl := Real.log_le_log (pairMoment_pos Q hQ w)
      (pairMoment_le_optimalMoment G hGcompact w hQG)
    dsimp only [logMoment]
    linarith
  have hb : BddAbove (Set.range (fun w => targetScore r w - logMoment G w)) :=
    ⟨targetScore r v, by rintro _ ⟨w, rfl⟩; exact hupper w⟩
  have hrate : rate G r = targetScore r v := by
    apply le_antisymm
    · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨w, rfl⟩; exact hupper w)
    · have h := le_csSup hb (Set.mem_range_self v)
      simpa only [hlog, sub_zero, rate] using h
  exact ⟨hlog, hrate, fun w => (hupper w).trans_eq hrate.symm⟩

/-- Positive target probabilities and positive diagonal accessibility imply
attainment of the actual dual rate by a finite pair law. -/
theorem exists_rate_optimizer (r : B → ℝ) (hr : IsProb r)
    (hrpos : ∀ i, 0 < r i) (G : Set (Matrix B B ℝ))
    (hGcompact : IsCompact G) (hGconvex : Convex ℝ G)
    (hGprob : ∀ Q ∈ G, IsPairProb Q)
    (hGsymm : ∀ Q ∈ G, ∀ i j, Q i j = Q j i)
    (hGdiag : ∃ Q ∈ G, ∀ i, 0 < Q i i) :
    ∃ v : B → ℝ, ∃ Q ∈ G,
      (∀ i, ∑ j, tilted Q v i j = r i) ∧
      (∀ R ∈ G, pairMoment R v ≤ 1) ∧
      logMoment G v = 0 ∧ rate G r = targetScore r v ∧
      kl (asLaw (tilted Q v)) (asLaw Q) = 2 * rate G r := by
  obtain ⟨v, Q, hQ, hmarg, hbound⟩ := exists_normalized_optimizer
    r hr hrpos G hGcompact hGconvex hGprob hGsymm hGdiag
  obtain ⟨hlog, hrate, _⟩ := rate_eq_of_normalized G hGcompact r v hr Q hQ
    (hGprob Q hQ) (hGsymm Q hQ) hmarg hbound
  refine ⟨v, Q, hQ, hmarg, hbound, hlog, hrate, ?_⟩
  rw [hrate]
  exact kl_tilted r v hr Q (hGprob Q hQ) (hGsymm Q hQ) hmarg

/-- The finite pair cost is attained, and its minimum is the dual rate. -/
theorem exists_attained_pair_minimum (r : B → ℝ) (hr : IsProb r)
    (hrpos : ∀ i, 0 < r i) (G : Set (Matrix B B ℝ))
    (hGcompact : IsCompact G) (hGconvex : Convex ℝ G)
    (hGprob : ∀ Q ∈ G, IsPairProb Q)
    (hGsymm : ∀ Q ∈ G, ∀ i j, Q i j = Q j i)
    (hGdiag : ∃ Q ∈ G, ∀ i, 0 < Q i i) :
    ∃ P Q : Matrix B B ℝ, IsPairProb P ∧ Q ∈ G ∧
      (∀ i, averageMarginal P i = r i) ∧ Supports (asLaw P) (asLaw Q) ∧
      kl (asLaw P) (asLaw Q) / 2 = rate G r ∧
      ∀ P' Q', IsPairProb P' → Q' ∈ G →
        (∀ i, averageMarginal P' i = r i) → Supports (asLaw P') (asLaw Q') →
        rate G r ≤ kl (asLaw P') (asLaw Q') / 2 := by
  obtain ⟨v, Q, hQ, hmarg, hbound, _, hrate, hkl⟩ :=
    exists_rate_optimizer r hr hrpos G hGcompact hGconvex hGprob hGsymm hGdiag
  refine ⟨tilted Q v, Q, tilted_isPairProb r v hr Q (hGprob Q hQ).1 hmarg, hQ,
    symmetric_averageMarginal _ (tilted_symmetric Q (hGsymm Q hQ) v) r hmarg,
    supports_tilted Q v, by linarith, ?_⟩
  intro P' Q' hP' hQ' hmarg' hs'
  have h := pair_cost_lower_of_moment_le_one P' Q' hP' (hGprob Q' hQ') hs'
    r v hmarg' (hbound Q' hQ')
  rw [hrate]
  linarith

/-- Finite costs with their actual support and averaged-marginal constraints. -/
def pairCosts (G : Set (Matrix B B ℝ)) (r : B → ℝ) : Set ℝ :=
  {c | ∃ P Q : Matrix B B ℝ, IsPairProb P ∧ Q ∈ G ∧
    (∀ i, averageMarginal P i = r i) ∧ Supports (asLaw P) (asLaw Q) ∧
      kl (asLaw P) (asLaw Q) / 2 = c}

theorem rate_eq_sInf_pairCosts (r : B → ℝ) (hr : IsProb r)
    (hrpos : ∀ i, 0 < r i) (G : Set (Matrix B B ℝ))
    (hGcompact : IsCompact G) (hGconvex : Convex ℝ G)
    (hGprob : ∀ Q ∈ G, IsPairProb Q)
    (hGsymm : ∀ Q ∈ G, ∀ i j, Q i j = Q j i)
    (hGdiag : ∃ Q ∈ G, ∀ i, 0 < Q i i) : rate G r = sInf (pairCosts G r) := by
  obtain ⟨P,Q,hP,hQ,hmarg,hs,hcost,hmin⟩ := exists_attained_pair_minimum
    r hr hrpos G hGcompact hGconvex hGprob hGsymm hGdiag
  have hmem : rate G r ∈ pairCosts G r := ⟨P,Q,hP,hQ,hmarg,hs,hcost⟩
  have hlower : ∀ c ∈ pairCosts G r, rate G r ≤ c := by
    rintro c ⟨P',Q',hP',hQ',hmarg',hs',rfl⟩
    exact hmin P' Q' hP' hQ' hmarg' hs'
  exact le_antisymm (le_csInf ⟨_,hmem⟩ hlower) (csInf_le ⟨_,hlower⟩ hmem)

theorem rate_nonneg (r : B → ℝ) (hr : IsProb r)
    (hrpos : ∀ i, 0 < r i) (G : Set (Matrix B B ℝ))
    (hGcompact : IsCompact G) (hGconvex : Convex ℝ G)
    (hGprob : ∀ Q ∈ G, IsPairProb Q)
    (hGsymm : ∀ Q ∈ G, ∀ i j, Q i j = Q j i)
    (hGdiag : ∃ Q ∈ G, ∀ i, 0 < Q i i) : 0 ≤ rate G r := by
  obtain ⟨P,Q,hP,hQ,_,hs,hcost,_⟩ := exists_attained_pair_minimum
    r hr hrpos G hGcompact hGconvex hGprob hGsymm hGdiag
  rw [← hcost]
  exact div_nonneg (kl_nonneg _ _ (asLaw_isProb hP) (asLaw_isProb (hGprob Q hQ)) hs)
    (by norm_num)

/-- A comparison supported on a probability law has positive exponential moment,
even when its own total mass is below one. -/
theorem pairMoment_pos_of_support (P Q : Matrix B B ℝ) (hP : IsPairProb P)
    (hQ : ∀ i j, 0 ≤ Q i j) (hs : Supports (asLaw P) (asLaw Q)) (v : B → ℝ) :
    0 < pairMoment Q v := by
  have hp := asLaw_isProb hP
  have hsum : 0 < ∑ z, asLaw P z := by rw [hp.2]; norm_num
  have hex : ∃ z, 0 < asLaw P z := by
    by_contra hn
    push Not at hn
    have hle : (∑ z, asLaw P z) ≤ 0 := Finset.sum_nonpos fun z _ => hn z
    linarith
  obtain ⟨z,hz⟩ := hex
  have hqz : 0 < asLaw Q z := lt_of_le_of_ne (hQ z.1 z.2) (Ne.symm (hs z hz.ne'))
  rw [← moment_asLaw]
  exact Finset.sum_pos' (fun y _ => mul_nonneg (hQ y.1 y.2) (Real.exp_pos _).le)
    ⟨z,Finset.mem_univ _,mul_pos hqz (Real.exp_pos _)⟩

theorem pair_cost_lower_subprob (P Q : Matrix B B ℝ) (hP : IsPairProb P)
    (hQ : ∀ i j, 0 ≤ Q i j) (hs : Supports (asLaw P) (asLaw Q)) (r v : B → ℝ)
    (hmarg : ∀ i, averageMarginal P i = r i) :
    2 * targetScore r v - Real.log (pairMoment Q v) ≤ kl (asLaw P) (asLaw Q) := by
  have hz : 0 < moment (asLaw Q) (pairScore v) := by
    rw [moment_asLaw]
    exact pairMoment_pos_of_support P Q hP hQ hs v
  simpa only [moment_asLaw, expectation_pairScore P r v hmarg] using
    gibbs_lower_of_moment_pos (asLaw P) (asLaw Q) (pairScore v)
      (asLaw_isProb hP) (fun z => hQ z.1 z.2) hz hs

theorem pair_cost_lower_subprob_of_moment_le_one (P Q : Matrix B B ℝ)
    (hP : IsPairProb P) (hQ : ∀ i j, 0 ≤ Q i j)
    (hs : Supports (asLaw P) (asLaw Q)) (r v : B → ℝ)
    (hmarg : ∀ i, averageMarginal P i = r i) (hb : pairMoment Q v ≤ 1) :
    2 * targetScore r v ≤ kl (asLaw P) (asLaw Q) := by
  have hl : Real.log (pairMoment Q v) ≤ 0 :=
    Real.log_nonpos (pairMoment_pos_of_support P Q hP hQ hs v).le hb
  have h := pair_cost_lower_subprob P Q hP hQ hs r v hmarg
  linarith

theorem kl_tilted_subprob (r v : B → ℝ) (hr : IsProb r) (Q : Matrix B B ℝ)
    (hQ : ∀ i j, 0 ≤ Q i j) (hQsymm : ∀ i j, Q i j = Q j i)
    (hmarg : ∀ i, ∑ j, tilted Q v i j = r i) :
    kl (asLaw (tilted Q v)) (asLaw Q) = 2 * targetScore r v := by
  have hμ := tilted_isPairProb r v hr Q hQ hmarg
  have hnorm : pairMoment Q v = 1 := hμ.2
  have hz : 0 < moment (asLaw Q) (pairScore v) := by rw [moment_asLaw,hnorm]; norm_num
  have htilt : tilt (asLaw Q) (pairScore v) = asLaw (tilted Q v) := by
    ext z
    simp only [tilt, moment_asLaw, hnorm, div_one, asLaw, pairScore, tilted]
  have h := kl_tilt_of_moment_pos (asLaw (tilted Q v)) (asLaw Q) (pairScore v)
    (asLaw_isProb hμ) hz (supports_tilted Q v)
  rw [htilt, kl_self, moment_asLaw, hnorm, Real.log_one,
    expectation_pairScore _ r v
      (symmetric_averageMarginal _ (tilted_symmetric Q hQsymm v) r hmarg)] at h
  linarith

theorem rate_eq_of_normalized_subprob (G : Set (Matrix B B ℝ))
    (hGcompact : IsCompact G) (r v : B → ℝ) (hr : IsProb r)
    (Q : Matrix B B ℝ) (hQG : Q ∈ G) (hQ : ∀ i j, 0 ≤ Q i j)
    (hQsymm : ∀ i j, Q i j = Q j i)
    (hmarg : ∀ i, ∑ j, tilted Q v i j = r i)
    (hbound : ∀ R ∈ G, pairMoment R v ≤ 1) :
    logMoment G v = 0 ∧ rate G r = targetScore r v ∧
      ∀ w, targetScore r w - logMoment G w ≤ rate G r := by
  have hμ := tilted_isPairProb r v hr Q hQ hmarg
  have hmarg' := symmetric_averageMarginal _ (tilted_symmetric Q hQsymm v) r hmarg
  have hnorm : pairMoment Q v = 1 := hμ.2
  have hopt : optimalMoment G v = 1 := le_antisymm
    (optimalMoment_le G ⟨Q, hQG⟩ v 1 hbound)
    (by simpa only [hnorm] using pairMoment_le_optimalMoment G hGcompact v hQG)
  have hlog : logMoment G v = 0 := by simp only [logMoment, hopt, Real.log_one, zero_div]
  have hkl := kl_tilted_subprob r v hr Q hQ hQsymm hmarg
  have hupper (w : B → ℝ) : targetScore r w - logMoment G w ≤ targetScore r v := by
    have hg := pair_cost_lower_subprob (tilted Q v) Q hμ hQ (supports_tilted Q v) r w hmarg'
    rw [hkl] at hg
    have hl := Real.log_le_log (pairMoment_pos_of_support _ Q hμ hQ (supports_tilted Q v) w)
      (pairMoment_le_optimalMoment G hGcompact w hQG)
    dsimp only [logMoment]
    linarith
  have hb : BddAbove (Set.range (fun w => targetScore r w - logMoment G w)) :=
    ⟨targetScore r v, by rintro _ ⟨w, rfl⟩; exact hupper w⟩
  have hrate : rate G r = targetScore r v := by
    apply le_antisymm
    · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨w, rfl⟩; exact hupper w)
    · have h := le_csSup hb (Set.mem_range_self v)
      simpa only [hlog, sub_zero, rate] using h
  exact ⟨hlog, hrate, fun w => (hupper w).trans_eq hrate.symm⟩

/-- Support-restricted effects give subprobability pair arrays. The same dual
attainment theorem holds, with normalization generated by the optimizing tilt. -/
theorem exists_rate_optimizer_subprob (r : B → ℝ) (hr : IsProb r)
    (hrpos : ∀ i, 0 < r i) (G : Set (Matrix B B ℝ))
    (hGcompact : IsCompact G) (hGconvex : Convex ℝ G)
    (hGnonneg : ∀ Q ∈ G, ∀ i j, 0 ≤ Q i j)
    (hGmass : ∀ Q ∈ G, (∑ i, ∑ j, Q i j) ≤ 1)
    (hGsymm : ∀ Q ∈ G, ∀ i j, Q i j = Q j i)
    (hGdiag : ∃ Q ∈ G, ∀ i, 0 < Q i i) :
    ∃ v : B → ℝ, ∃ Q ∈ G,
      (∀ i, ∑ j, tilted Q v i j = r i) ∧
      (∀ R ∈ G, pairMoment R v ≤ 1) ∧
      logMoment G v = 0 ∧ rate G r = targetScore r v ∧
      kl (asLaw (tilted Q v)) (asLaw Q) = 2 * rate G r := by
  obtain ⟨v,Q,hQ,hmarg,hbound⟩ := exists_normalized_optimizer_of_subprob
    r hr hrpos G hGcompact hGconvex hGnonneg hGmass hGsymm hGdiag
  obtain ⟨hlog,hrate,_⟩ := rate_eq_of_normalized_subprob G hGcompact r v hr Q hQ
    (hGnonneg Q hQ) (hGsymm Q hQ) hmarg hbound
  refine ⟨v,Q,hQ,hmarg,hbound,hlog,hrate,?_⟩
  rw [hrate]
  exact kl_tilted_subprob r v hr Q (hGnonneg Q hQ) (hGsymm Q hQ) hmarg

theorem rate_eq_sInf_pairCosts_subprob (r : B → ℝ) (hr : IsProb r)
    (hrpos : ∀ i, 0 < r i) (G : Set (Matrix B B ℝ))
    (hGcompact : IsCompact G) (hGconvex : Convex ℝ G)
    (hGnonneg : ∀ Q ∈ G, ∀ i j, 0 ≤ Q i j)
    (hGmass : ∀ Q ∈ G, (∑ i, ∑ j, Q i j) ≤ 1)
    (hGsymm : ∀ Q ∈ G, ∀ i j, Q i j = Q j i)
    (hGdiag : ∃ Q ∈ G, ∀ i, 0 < Q i i) : rate G r = sInf (pairCosts G r) := by
  obtain ⟨v,Q,hQ,hmarg,hbound,_,hrate,hkl⟩ := exists_rate_optimizer_subprob
    r hr hrpos G hGcompact hGconvex hGnonneg hGmass hGsymm hGdiag
  have hmem : rate G r ∈ pairCosts G r :=
    ⟨tilted Q v,Q,tilted_isPairProb r v hr Q (hGnonneg Q hQ) hmarg,hQ,
      symmetric_averageMarginal _ (tilted_symmetric Q (hGsymm Q hQ) v) r hmarg,
      supports_tilted Q v,by linarith⟩
  have hlower : ∀ c ∈ pairCosts G r, rate G r ≤ c := by
    rintro c ⟨P',Q',hP',hQ',hmarg',hs',rfl⟩
    have h := pair_cost_lower_subprob_of_moment_le_one P' Q' hP' (hGnonneg Q' hQ') hs'
      r v hmarg' (hbound Q' hQ')
    rw [hrate]
    linarith
  exact le_antisymm (le_csInf ⟨_,hmem⟩ hlower) (csInf_le ⟨_,hlower⟩ hmem)

#print axioms exists_rate_optimizer
#print axioms rate_eq_sInf_pairCosts
#print axioms exists_rate_optimizer_subprob
#print axioms rate_eq_sInf_pairCosts_subprob

end Extensions.RepetitionPairDuality
