import Extensions.RepetitionPairFamily
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exact support-face reduction for the finite physical pair rate

Zero target coordinates are removed only during optimization. The optimizing
face law is lifted back to an actual full-alphabet physical Gram law, and the
original all-score Legendre rate is recovered by finite score approximations.
-/

noncomputable section
namespace Extensions.RepetitionPairFace

open Matrix Finset RepetitionPairOptimizer RepetitionPairDuality
open RepetitionPairFamily RepetitionRelativeEntropy RepetitionClassical
open scoped Classical MatrixOrder ComplexOrder Topology

variable {B : Type} [Fintype B]

/-- Restriction of an actual full-alphabet pair array to a label face. -/
def restriction (s : Set B) : Matrix B B ℝ →ₗ[ℝ] Matrix s s ℝ where
  toFun Q := fun i j => Q i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extend a pair law by zero outside its label face. -/
def liftPair (s : Set B) (P : Matrix s s ℝ) : Matrix B B ℝ :=
  fun i j => if hi : i ∈ s then if hj : j ∈ s then P ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

/-- Finite score approximation to a score that is minus infinity off its face. -/
def extendScore (s : Set B) (v : s → ℝ) (t : ℝ) : B → ℝ :=
  fun i => if hi : i ∈ s then v ⟨i,hi⟩ else Real.log t

/-- Labels with strictly positive target probability. -/
def positiveSupport (r : B → ℝ) : Set B := {i | 0 < r i}

/-- The optimizing finite face tilt, extended to the full outcome alphabet. -/
def faceTilt (r : B → ℝ) (Q : Matrix B B ℝ) (v : positiveSupport r → ℝ) : Matrix B B ℝ :=
  liftPair (positiveSupport r) (tilted (restriction (positiveSupport r) Q) v)

theorem zero_off_positiveSupport (r : B → ℝ) (hr : IsProb r) (i : B)
    (hi : i ∉ positiveSupport r) : r i = 0 :=
  le_antisymm (le_of_not_gt hi) (hr.1 i)

theorem sum_zero_extend (s : Set B) (f : s → ℝ) :
    (∑ i, if hi : i ∈ s then f ⟨i,hi⟩ else 0) = ∑ i, f i := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ s)
    (fun i => if hi : i ∈ s then f ⟨i,hi⟩ else 0)
  have hp : (∑ i : s, if hi : (i : B) ∈ s then f ⟨i,hi⟩ else 0) = ∑ i, f i := by
    apply sum_congr rfl
    intro i _
    simp only [dif_pos i.property]
  have hn : (∑ i : {i : B // i ∉ s}, if hi : (i : B) ∈ s then f ⟨i,hi⟩ else 0) = 0 := by
    apply sum_eq_zero
    intro i _
    exact dif_neg i.property
  rw [hp, hn, add_zero] at h
  exact h.symm

theorem sum_of_zero_off_face (s : Set B) (f : B → ℝ)
    (hf : ∀ i, i ∉ s → f i = 0) : (∑ i, f i) = ∑ i : s, f i := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ s) f
  have hn : (∑ i : {i : B // i ∉ s}, f i) = 0 :=
    sum_eq_zero fun i _ => hf i i.property
  rw [hn, add_zero] at h
  exact h.symm

theorem isProb_positiveSupport (r : B → ℝ) (hr : IsProb r) :
    IsProb (fun i : positiveSupport r => r i) := by
  refine ⟨fun i => hr.1 i, ?_⟩
  rw [← sum_of_zero_off_face (positiveSupport r) r (zero_off_positiveSupport r hr)]
  exact hr.2

theorem liftPair_row (s : Set B) (P : Matrix s s ℝ) (i : B) :
    (∑ j, liftPair s P i j) = if hi : i ∈ s then ∑ j, P ⟨i,hi⟩ j else 0 := by
  by_cases hi : i ∈ s
  · simp only [liftPair, dif_pos hi]
    exact sum_zero_extend s _
  · simp only [liftPair, dif_neg hi, sum_const_zero]

theorem liftPair_sum (s : Set B) (P : Matrix s s ℝ) :
    (∑ i, ∑ j, liftPair s P i j) = ∑ i, ∑ j, P i j := by
  simp only [liftPair_row]
  exact sum_zero_extend s (fun i => ∑ j, P i j)

theorem liftPair_isPairProb (s : Set B) (P : Matrix s s ℝ) (hP : IsPairProb P) :
    IsPairProb (liftPair s P) := by
  refine ⟨?_,by rw [liftPair_sum, hP.2]⟩
  intro i j
  dsimp only [liftPair]
  split_ifs <;> first | exact hP.1 _ _ | exact le_rfl

omit [Fintype B] in
theorem liftPair_symmetric (s : Set B) (P : Matrix s s ℝ)
    (hP : ∀ i j, P i j = P j i) (i j : B) : liftPair s P i j = liftPair s P j i := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [liftPair, hi, hj, hP]

theorem liftPair_marginal (s : Set B) (P : Matrix s s ℝ)
    (r : B → ℝ) (hr : ∀ i, i ∉ s → r i = 0)
    (hmarg : ∀ i : s, ∑ j, P i j = r i) (i : B) :
    (∑ j, liftPair s P i j) = r i := by
  rw [liftPair_row]
  split_ifs with hi
  · exact hmarg ⟨i,hi⟩
  · exact (hr i hi).symm

omit [Fintype B] in
theorem liftPair_supports (s : Set B) (P : Matrix s s ℝ) (Q : Matrix B B ℝ)
    (hs : Supports (asLaw P) (asLaw (restriction s Q))) :
    Supports (asLaw (liftPair s P)) (asLaw Q) := by
  intro z hz
  by_cases hi : z.1 ∈ s
  · by_cases hj : z.2 ∈ s
    · exact hs (⟨z.1,hi⟩,⟨z.2,hj⟩) (by simpa only [asLaw, liftPair, dif_pos hi, dif_pos hj] using hz)
    · simp only [asLaw, liftPair, dif_pos hi, dif_neg hj, ne_eq, not_true_eq_false] at hz
  · simp only [asLaw, liftPair, dif_neg hi, ne_eq, not_true_eq_false] at hz

theorem kl_liftPair (s : Set B) (P : Matrix s s ℝ) (Q : Matrix B B ℝ) :
    kl (asLaw (liftPair s P)) (asLaw Q) = kl (asLaw P) (asLaw (restriction s Q)) := by
  simp only [kl, asLaw, Fintype.sum_prod_type]
  rw [sum_of_zero_off_face s (fun i => ∑ j,
    liftPair s P i j * (Real.log (liftPair s P i j) - Real.log (Q i j)))
    (fun i hi => by simp only [liftPair, dif_neg hi, zero_mul, sum_const_zero])]
  apply sum_congr rfl
  intro i _
  rw [sum_of_zero_off_face s (fun j =>
    liftPair s P i j * (Real.log (liftPair s P i j) - Real.log (Q i j)))
    (fun j hj => by simp only [liftPair, dif_pos i.property, dif_neg hj, zero_mul])]
  apply sum_congr rfl
  intro j _
  simp only [liftPair, dif_pos i.property, dif_pos j.property]
  rfl

theorem targetScore_extend (s : Set B) (r : B → ℝ)
    (hr : ∀ i, i ∉ s → r i = 0) (v : s → ℝ) (t : ℝ) :
    targetScore r (extendScore s v t) = targetScore (fun i : s => r i) v := by
  unfold targetScore
  rw [sum_of_zero_off_face s (fun i => r i * extendScore s v t i)
    (fun i hi => by rw [hr i hi, zero_mul])]
  simp only [extendScore, dif_pos (Subtype.property _)]

/-- A uniform moment estimate, including every off-face event. -/
theorem pairMoment_extend_le (s : Set B) (Q : Matrix B B ℝ)
    (hQ : ∀ i j, 0 ≤ Q i j) (hmass : (∑ i, ∑ j, Q i j) ≤ 1)
    (v : s → ℝ) (A : ℝ) (hA : 0 ≤ A) (hv : ∀ i, Real.exp (v i) ≤ A)
    (t : ℝ) (ht : 0 < t) :
    pairMoment Q (extendScore s v t) ≤ pairMoment (restriction s Q) v + (2*A*t+t^2) := by
  let W : Matrix s s ℝ := fun i j => Q i j * Real.exp (v i + v j)
  let δ := 2*A*t+t^2
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hpoint (i j : B) : Q i j * Real.exp (extendScore s v t i + extendScore s v t j) ≤
      liftPair s W i j + Q i j * δ := by
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · simp only [extendScore, dif_pos hi, dif_pos hj, liftPair, W]
        exact le_add_of_nonneg_right (mul_nonneg (hQ i j) hδ)
      · have hb : Real.exp (v ⟨i,hi⟩) * t ≤ δ := by
          have he := mul_le_mul_of_nonneg_right (hv ⟨i,hi⟩) ht.le
          have hp := mul_nonneg hA ht.le
          dsimp only [δ]
          nlinarith [sq_nonneg t]
        simpa only [extendScore, dif_pos hi, dif_neg hj, liftPair,
          Real.exp_add, Real.exp_log ht, zero_add] using
          mul_le_mul_of_nonneg_left hb (hQ i j)
    · by_cases hj : j ∈ s
      · have hb : t * Real.exp (v ⟨j,hj⟩) ≤ δ := by
          have he := mul_le_mul_of_nonneg_left (hv ⟨j,hj⟩) ht.le
          have hp := mul_nonneg hA ht.le
          dsimp only [δ]
          nlinarith [sq_nonneg t]
        simpa only [extendScore, dif_neg hi, dif_pos hj, liftPair,
          Real.exp_add, Real.exp_log ht, zero_add] using
          mul_le_mul_of_nonneg_left hb (hQ i j)
      · have hb : t * t ≤ δ := by
          have hp := mul_nonneg hA ht.le
          dsimp only [δ]
          nlinarith
        simpa only [extendScore, dif_neg hi, dif_neg hj, liftPair,
          Real.exp_add, Real.exp_log ht, zero_add] using
          mul_le_mul_of_nonneg_left hb (hQ i j)
  calc
    pairMoment Q (extendScore s v t) ≤ ∑ i, ∑ j, (liftPair s W i j + Q i j * δ) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hpoint i j
    _ = pairMoment (restriction s Q) v + (∑ i, ∑ j, Q i j) * δ := by
      simp only [sum_add_distrib, ← sum_mul, liftPair_sum]
      rfl
    _ ≤ pairMoment (restriction s Q) v + δ :=
      add_le_add le_rfl (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmass hδ)

theorem dualScore_le_pair_cost (G : Set (Matrix B B ℝ)) (hG : IsCompact G)
    (P Q : Matrix B B ℝ) (hP : IsPairProb P) (hQG : Q ∈ G)
    (hQ : ∀ i j, 0 ≤ Q i j) (hs : Supports (asLaw P) (asLaw Q))
    (r : B → ℝ) (hmarg : ∀ i, averageMarginal P i = r i) (w : B → ℝ) :
    targetScore r w - logMoment G w ≤ kl (asLaw P) (asLaw Q)/2 := by
  have hg := pair_cost_lower_subprob P Q hP hQ hs r w hmarg
  have hl := Real.log_le_log (pairMoment_pos_of_support P Q hP hQ hs w)
    (pairMoment_le_optimalMoment G hG w hQG)
  dsimp only [logMoment]
  linarith

/-- The original all-score Legendre rate equals the attained face value.
The off-face scores remain finite throughout the limiting argument. -/
theorem rate_eq_of_face_optimizer (s : Set B) (r : B → ℝ)
    (hr : ∀ i, i ∉ s → r i = 0)
    (G : Set (Matrix B B ℝ)) (hGcompact : IsCompact G)
    (hGnonneg : ∀ Q ∈ G, ∀ i j, 0 ≤ Q i j)
    (hGmass : ∀ Q ∈ G, (∑ i, ∑ j, Q i j) ≤ 1)
    (v : s → ℝ) (P : Matrix s s ℝ) (hP : IsPairProb P)
    (hPsymm : ∀ i j, P i j = P j i)
    (hmarg : ∀ i : s, ∑ j, P i j = r i)
    (Q : Matrix B B ℝ) (hQ : Q ∈ G)
    (hs : Supports (asLaw P) (asLaw (restriction s Q)))
    (hkl : kl (asLaw P) (asLaw (restriction s Q)) = 2*targetScore (fun i : s => r i) v)
    (hbound : ∀ R ∈ G, pairMoment (restriction s R) v ≤ 1) :
    rate G r = targetScore (fun i : s => r i) v := by
  let c := targetScore (fun i : s => r i) v
  let μ := liftPair s P
  have hμ : IsPairProb μ := liftPair_isPairProb s P hP
  have hμs : Supports (asLaw μ) (asLaw Q) := liftPair_supports s P Q hs
  have hμm : ∀ i, averageMarginal μ i = r i :=
    symmetric_averageMarginal _ (liftPair_symmetric s P hPsymm) r
      (liftPair_marginal s P r hr hmarg)
  have hμkl : kl (asLaw μ) (asLaw Q) = 2*c := (kl_liftPair s P Q).trans hkl
  have hupper (w : B → ℝ) : targetScore r w - logMoment G w ≤ c := by
    have h := dualScore_le_pair_cost G hGcompact μ Q hμ hQ (hGnonneg Q hQ) hμs r hμm w
    rw [hμkl] at h
    linarith
  have hb : BddAbove (Set.range (fun w => targetScore r w - logMoment G w)) :=
    ⟨c, by rintro _ ⟨w,rfl⟩; exact hupper w⟩
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨w,rfl⟩; exact hupper w)
  let A := 1 + ∑ i : s, Real.exp (v i)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hAv (i : s) : Real.exp (v i) ≤ A := by
    have h := single_le_sum (fun j (_ : j ∈ univ) => (Real.exp_pos (v j)).le) (mem_univ i)
    dsimp only [A]
    linarith
  have hlower (t : ℝ) (ht : 0 < t) :
      c - Real.log (1+2*A*t+t^2)/2 ≤ rate G r := by
    let w := extendScore s v t
    have hm : optimalMoment G w ≤ 1+2*A*t+t^2 := by
      apply optimalMoment_le G ⟨Q,hQ⟩ w _
      intro R hR
      have h := pairMoment_extend_le s R (hGnonneg R hR) (hGmass R hR) v A hA hAv t ht
      have hface := hbound R hR
      dsimp only [w]
      linarith
    have hp : 0 < optimalMoment G w :=
      (pairMoment_pos_of_support μ Q hμ (hGnonneg Q hQ) hμs w).trans_le
        (pairMoment_le_optimalMoment G hGcompact w hQ)
    have hlog := Real.log_le_log hp hm
    have hc : targetScore r w = c := targetScore_extend s r hr v t
    have h := le_csSup hb (Set.mem_range_self w)
    change targetScore r w - logMoment G w ≤ rate G r at h
    rw [hc] at h
    dsimp only [logMoment] at h
    linarith
  have ht : Filter.Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hinside : ContinuousAt (fun t : ℝ => 1+2*A*t+t^2) 0 := by fun_prop
  have hlog := hinside.log (by norm_num : (1+2*A*(0:ℝ)+0^2) ≠ 0)
  have hcont : ContinuousAt (fun t : ℝ => c - Real.log (1+2*A*t+t^2)/2) 0 :=
    continuousAt_const.sub (hlog.div_const 2)
  have h := le_of_tendsto' (hcont.tendsto.comp ht) (fun n =>
    hlower (1/((n:ℝ)+1)) (by positivity))
  simpa only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), Real.log_one, zero_div,
    sub_zero] using h

section Laboratories
variable {L : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

omit [Fintype B] [∀ l, DecidableEq (H l)] in
/-- Restriction preserves the actual physical family and lifts every face member. -/
theorem restriction_family (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ) (s : Set B) :
    restriction s '' family M = family (fun i : s => M i) := by
  rw [family, LinearMap.image_convexHull]
  congr 1
  rw [Set.image_image]
  rfl

omit [DecidableEq L] [∀ l, Fintype (H l)] in
theorem restricted_effects_sum_le (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : ∀ i, 0 ≤ M i) (hsum : (∑ i, M i) ≤ 1) (s : Set B) :
    (∑ i : s, M i) ≤ 1 := by
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ s) M
  have hn : 0 ≤ ∑ i : {i : B // i ∉ s}, M i := sum_nonneg fun i _ => hM i
  calc
    (∑ i : s, M i) ≤ (∑ i : s, M i) + ∑ i : {i : B // i ∉ s}, M i :=
      le_add_of_nonneg_right hn
    _ = ∑ i, M i := hsplit
    _ ≤ 1 := hsum

/-- The exact physical optimizer for an arbitrary target distribution.
Only occupied labels must have nonzero effects. The witness Q retains the full
physical alphabet; the normalized tilt is zero on unoccupied target labels. -/
theorem exists_physical_face_optimizer [∀ l, Nonempty (H l)]
    (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ i, 0 ≤ M i)
    (hsum : (∑ i, M i) ≤ 1) (r : B → ℝ) (hr : IsProb r)
    (hactive : ∀ i, 0 < r i → M i ≠ 0) :
    ∃ v : positiveSupport r → ℝ, ∃ Q ∈ family M,
      IsPairProb (faceTilt r Q v) ∧
      (∀ i, ∑ j, faceTilt r Q v i j = r i) ∧
      (∀ i j, faceTilt r Q v i j = faceTilt r Q v j i) ∧
      (∀ i, (r i)^2 ≤ faceTilt r Q v i i) ∧
      (tilted (restriction (positiveSupport r) Q) v).PosSemidef ∧
      Supports (asLaw (faceTilt r Q v)) (asLaw Q) ∧
      rate (family M) r = targetScore (fun i : positiveSupport r => r i) v ∧
      kl (asLaw (faceTilt r Q v)) (asLaw Q) = 2*rate (family M) r ∧
      rate (family M) r = rate (family (fun i : positiveSupport r => M i))
        (fun i : positiveSupport r => r i) ∧
      (∀ R ∈ family M, pairMoment (restriction (positiveSupport r) R) v ≤ 1) := by
  let s := positiveSupport r
  have hroff := zero_off_positiveSupport r hr
  have hrface := isProb_positiveSupport r hr
  obtain ⟨v,R,hR,hP,hmarg,hpsd,hdiag,hbound,_,_,hrate,hkl⟩ :=
    exists_physical_pair_optimizer (fun i : s => M i) (fun i => hM i)
      (restricted_effects_sum_le M hM hsum s) (fun i => hactive i i.property)
      (fun i : s => r i) hrface (fun i => i.property)
  have hRimage : R ∈ restriction s '' family M := by rw [restriction_family]; exact hR
  obtain ⟨Q,hQ,hQR⟩ := hRimage
  subst R
  have hs := supports_tilted (restriction s Q) v
  have hsymm := tilted_symmetric (restriction s Q)
    (family_symmetric (fun i : s => M i) hR) v
  have hbound' (T : Matrix B B ℝ) (hT : T ∈ family M) :
      pairMoment (restriction s T) v ≤ 1 := by
    apply hbound
    rw [← restriction_family M s]
    exact ⟨T,hT,rfl⟩
  have hkl' : kl (asLaw (tilted (restriction s Q) v)) (asLaw (restriction s Q)) =
      2 * targetScore (fun i : s => r i) v := by rw [hkl, hrate]
  have hfull := rate_eq_of_face_optimizer s r hroff (family M) (family_compact M)
    (fun _ hT => family_nonneg M hM hT)
    (fun _ hT => family_subnormalized M hM hsum hT)
    v _ hP hsymm hmarg Q hQ hs hkl' hbound'
  refine ⟨v,Q,hQ,liftPair_isPairProb s _ hP,
    liftPair_marginal s _ r hroff hmarg,liftPair_symmetric s _ hsymm,?_,hpsd,
    liftPair_supports s _ Q hs,hfull,?_,hfull.trans hrate.symm,hbound'⟩
  · intro i
    change (r i)^2 ≤ liftPair s (tilted (restriction s Q) v) i i
    by_cases hi : i ∈ s
    · simpa only [liftPair, dif_pos hi] using hdiag ⟨i,hi⟩
    · simp only [liftPair, dif_neg hi, hroff i hi, zero_pow (by decide : 2 ≠ 0), le_refl]
  · exact (kl_liftPair s _ Q).trans (hkl'.trans (congrArg (fun c : ℝ => 2*c) hfull.symm))

/-- The finite pair variational formula on the original alphabet, including
zero target coordinates. All physical family hypotheses are discharged. -/
theorem rate_eq_sInf_physical_pairCosts [∀ l, Nonempty (H l)]
    (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ i, 0 ≤ M i)
    (hsum : (∑ i, M i) ≤ 1) (r : B → ℝ) (hr : IsProb r)
    (hactive : ∀ i, 0 < r i → M i ≠ 0) :
    rate (family M) r = sInf (pairCosts (family M) r) := by
  obtain ⟨v,Q,hQ,hP,hmarg,hsymm,_,_,hs,_,hkl,_,_⟩ :=
    exists_physical_face_optimizer M hM hsum r hr hactive
  have hmem : rate (family M) r ∈ pairCosts (family M) r :=
    ⟨faceTilt r Q v,Q,hP,hQ,symmetric_averageMarginal _ hsymm r hmarg,hs,by linarith⟩
  have hlower : ∀ c ∈ pairCosts (family M) r, rate (family M) r ≤ c := by
    rintro c ⟨P',Q',hP',hQ',hmarg',hs',rfl⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨w,rfl⟩
    exact dualScore_le_pair_cost (family M) (family_compact M) P' Q' hP' hQ'
      (family_nonneg M hM hQ') hs' r hmarg' w
  exact le_antisymm (le_csInf ⟨_,hmem⟩ hlower) (csInf_le ⟨_,hlower⟩ hmem)

end Laboratories

#print axioms rate_eq_of_face_optimizer
#print axioms exists_physical_face_optimizer
#print axioms rate_eq_sInf_physical_pairCosts

end Extensions.RepetitionPairFace
