import Extensions.RepetitionPOVMEntropy
import Extensions.RepetitionPOVMCompare
import Extensions.RepetitionPOVMRestriction
import Extensions.RepetitionPairFace

/-!
# Actual physical optimization endpoints

The type probability has an attained maximum over the compact physical
output set. Relative entropy is optimized over its finite supported costs;
this domain is explicitly retained, and a faithful physical iid candidate
proves it is nonempty whenever every occupied target effect is nonzero.
-/

noncomputable section

namespace Extensions.RepetitionPOVMOptima

open Matrix Finset RepetitionPolar RepetitionGram RepetitionOperational
open RepetitionPrefactor RepetitionTensorPower RepetitionClassical RepetitionRelativeEntropy
open RepetitionCountLaw RepetitionPOVM RepetitionPOVMClosure RepetitionPOVMEntropy
open RepetitionPOVMCompare RepetitionPOVMFaithful RepetitionPairFamily
open scoped Classical MatrixOrder ComplexOrder

section Classical

variable {K A : Type} [Fintype K] [DecidableEq K] [Fintype A]

omit [DecidableEq K] [Fintype A] in
/-- Coordinatewise support implies support of the literal iid records. -/
theorem supports_iid (r u : A → ℝ) (hs : Supports r u) :
    Supports (iid (I := K) r) (iid u) := by
  intro y hy
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  exact hs (y k) (Finset.prod_ne_zero_iff.mp hy k hk)

/-- KL additivity against an iid reference does not require the reference
to be normalized. It therefore applies on a support face. -/
theorem kl_iid (r u : A → ℝ) (hr : IsProb r) (hs : Supports r u) :
    kl (iid (I := K) r) (iid u) = (Fintype.card K : ℝ) * kl r u := by
  have he (y : K → A) : iid r y * (Real.log (iid r y) - Real.log (iid u y)) =
      iid r y * (∑ k, (Real.log (r (y k)) - Real.log (u (y k)))) := by
    by_cases hz : iid r y = 0
    · simp only [hz, zero_mul]
    have hr0 (k : K) (_ : k ∈ (univ : Finset K)) : r (y k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hz k (Finset.mem_univ _)
    have hu0 (k : K) (hk : k ∈ (univ : Finset K)) : u (y k) ≠ 0 := hs _ (hr0 k hk)
    rw [iid, productLaw, Real.log_prod hr0, iid, productLaw, Real.log_prod hu0,
      Finset.sum_sub_distrib]
  change (∑ y, iid r y * (Real.log (iid r y) - Real.log (iid u y))) = _
  simp only [he]
  exact expectation_iid_score r hr (fun a => Real.log (r a) - Real.log (u a))

end Classical

section Physical

variable {L K A : Type} [Fintype L] [DecidableEq L]
  [Fintype K] [DecidableEq K] [Fintype A]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- Positivity and a completeness bound make every actual restricted
physical record law a subprobability, with no renormalization. -/
theorem outputSet_mass_le_one
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) {Q : (K → A) → ℝ} (hQ : Q ∈ outputSet M) :
    ∑ y, Q y ≤ 1 := by
  obtain ⟨ρ, hρ, rfl⟩ := hQ
  let Z := RepetitionMeasurement.columnProduct (fun _ : K => ∑ a, M a)
  have hZ : Z ≤ 1 := by
    have hp := productMatrix_mono (fun _ : K => ∑ a, M a)
      (fun _ : K => (1 : Matrix (∀ l, H l) (∀ l, H l) ℂ))
      (fun _ => Finset.sum_nonneg fun a _ => hM a) (fun _ => hsum)
    have ht : Z ≤ RepetitionMeasurement.columnProduct
        (fun _ : K => (1 : Matrix (∀ l, H l) (∀ l, H l) ℂ)) :=
      Matrix.le_iff.mpr ((Matrix.le_iff.mp hp).submatrix regroupEquiv)
    simpa only [RepetitionMeasurement.columnProduct_one] using ht
  have he : (∑ y, probability M ρ y) = Third.rt (ρ * Z) := by
    simp only [probability, outcomeEffect, Third.rt, ← Complex.re_sum,
      ← Matrix.trace_sum, ← Matrix.mul_sum,
      RepetitionMeasurement.columnProduct_sum, Z]
  have h := rt_mul_nonneg ρ (1 - Z) (separableStates_density hρ).1 (sub_nonneg.mpr hZ)
  rw [Matrix.mul_sub, Matrix.mul_one, Third.rt, Matrix.trace_sub, Complex.sub_re,
    (separableStates_density hρ).2, Complex.one_re] at h
  change (∑ y, probability M ρ y) ≤ 1
  rw [he]
  exact sub_nonneg.mp h

/-- The finite supported relative-entropy costs of actual physical outputs.
Unsupported references are explicitly outside this finite-cost domain. -/
def finiteCosts (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (r : A → ℝ) : Set ℝ :=
  {c | ∃ Q : (K → A) → ℝ, Q ∈ outputSet M ∧ Supports (iid r) Q ∧ kl (iid r) Q = c}

/-- The infimum of all finite physical supported costs. -/
def minCost (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (r : A → ℝ) : ℝ :=
  sInf (finiteCosts (K := K) M r)

/-- The complete set of finite physical costs agrees exactly with its
support-face restriction, because every face input has the same full
physical extension and all omitted target terms vanish. -/
theorem finiteCosts_face_eq
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (S : Set A) (r : A → ℝ) (hz : ∀ a, a ∉ S → r a = 0) :
    finiteCosts (K := K) M r =
      finiteCosts (K := K) (fun a : S => M a.1) (fun a : S => r a.1) := by
  ext c
  constructor
  · rintro ⟨Q, hQ, hs, hc⟩
    let R : (K → S) → ℝ := fun y => Q (fun k => (y k).1)
    have hR : R ∈ outputSet (fun a : S => M a.1) := by
      change R ∈ outputSet (M ∘ (fun a : S => a.1))
      rw [RepetitionPOVMRestriction.outputSet_restrict M (fun a : S => a.1)]
      exact ⟨Q, hQ, rfl⟩
    refine ⟨R, hR, (RepetitionPOVMRestriction.supports_iid_face_iff S r hz Q).mp hs, ?_⟩
    exact (RepetitionPOVMRestriction.kl_iid_face S r hz Q).symm.trans hc
  · rintro ⟨R, hR, hs, hc⟩
    obtain ⟨Q, hQ, he⟩ :=
      RepetitionPOVMRestriction.exists_full_output M (fun a : S => a.1) hR
    have hQR : (fun y : K → S => Q (fun k => (y k).1)) = R := funext he
    refine ⟨Q, hQ, ?_, ?_⟩
    · apply (RepetitionPOVMRestriction.supports_iid_face_iff S r hz Q).mpr
      rw [hQR]
      exact hs
    · rw [RepetitionPOVMRestriction.kl_iid_face S r hz Q, hQR]
      exact hc

/-- The finite physical relative-entropy infimum is exactly unchanged by
restriction to the target's alphabet face. -/
theorem minCost_face_eq
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (S : Set A) (r : A → ℝ) (hz : ∀ a, a ∉ S → r a = 0) :
    minCost (K := K) M r =
      minCost (K := K) (fun a : S => M a.1) (fun a : S => r a.1) := by
  rw [minCost, minCost, finiteCosts_face_eq M S r hz]

omit [DecidableEq K] [Fintype A] [∀ l, DecidableEq (H l)] in
/-- Only effects occupied by the target must be nonzero to obtain a faithful
physical reference for every finite copy number. -/
theorem supports_faithful_iid [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (r : A → ℝ) (hne : ∀ a, r a ≠ 0 → M a ≠ 0) :
    Supports (iid (I := K) r) (iid (faithfulLaw M)) :=
  supports_iid r (faithfulLaw M) (fun a ha => ne_of_gt (faithfulLaw_pos M hM a (hne a ha)))

theorem finiteCosts_nonempty [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (r : A → ℝ) (hne : ∀ a, r a ≠ 0 → M a ≠ 0) :
    (finiteCosts (K := K) M r).Nonempty :=
  ⟨_, iid (I := K) (faithfulLaw M),
    iid_mem_outputSet M hM _ (faithfulLaw_mem_outputSet M),
    supports_faithful_iid M hM r hne, rfl⟩

theorem finiteCosts_nonneg
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (r : A → ℝ) (hr : IsProb r)
    {c : ℝ} (hc : c ∈ finiteCosts (K := K) M r) : 0 ≤ c := by
  obtain ⟨Q, hQ, hs, rfl⟩ := hc
  have h := kl_lower_mass (iid r) Q (iid_isProb r hr).1 (outputSet_nonneg M hM hQ) hs
  rw [(iid_isProb r hr).2] at h
  have hm := outputSet_mass_le_one M hM hsum hQ
  linarith

theorem finiteCosts_bddBelow
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (r : A → ℝ) (hr : IsProb r) :
    BddBelow (finiteCosts (K := K) M r) :=
  ⟨0, fun _ hc => finiteCosts_nonneg M hM hsum r hr hc⟩

/-- Any supplied actual supported candidate bounds the physical infimum
from above. This is the interface for the explicit count-law comparison. -/
theorem minCost_le
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (r : A → ℝ) (hr : IsProb r)
    {Q : (K → A) → ℝ} (hQ : Q ∈ outputSet M) (hs : Supports (iid r) Q) :
    minCost (K := K) M r ≤ kl (iid r) Q :=
  csInf_le (finiteCosts_bddBelow (K := K) M hM hsum r hr) ⟨Q, hQ, hs, rfl⟩

/-- A concrete linear finite-copy cost bound holds even before the sharper
pair construction is used. It also handles all small copy numbers. -/
theorem minCost_le_faithful_iid [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (r : A → ℝ) (hr : IsProb r)
    (hne : ∀ a, r a ≠ 0 → M a ≠ 0) :
    minCost (K := K) M r ≤ (Fintype.card K : ℝ) * kl r (faithfulLaw M) := by
  have hu := iid_mem_outputSet (I := K) M hM _ (faithfulLaw_mem_outputSet M)
  have hs : Supports r (faithfulLaw M) :=
    fun a ha => ne_of_gt (faithfulLaw_pos M hM a (hne a ha))
  have h := minCost_le M hM hsum r hr hu (supports_iid r (faithfulLaw M) hs)
  rwa [kl_iid r _ hr hs] at h

/-- The finite physical infimum obeys the exact all-copy dual-rate lower
bound, including positive target faces of a larger POVM. -/
theorem minCost_lower_rate [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (hne : ∀ a, M a ≠ 0)
    (r : A → ℝ) (hr : IsProb r) (hrpos : ∀ a, 0 < r a) (n : ℕ) :
    (n : ℝ) * RepetitionPairDuality.rate (family M) r ≤ minCost (K := Fin n) M r := by
  apply le_csInf (finiteCosts_nonempty M hM r (fun a _ => hne a))
  rintro c ⟨Q, hQ, hs, rfl⟩
  exact kl_lower_rate M hM hsum hne r hr hrpos n hQ hs

theorem continuous_typeProbability (k : Counts (A := A) (Fintype.card K)) :
    Continuous (fun Q : (K → A) → ℝ => countLaw Q k) := by
  unfold countLaw fiberMass
  fun_prop

/-- The greatest actual physical probability of an exact histogram. -/
def typeMaximum (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (k : Counts (A := A) (Fintype.card K)) : ℝ :=
  sSup ((fun Q : (K → A) → ℝ => countLaw Q k) '' outputSet M)

/-- Every actual physical input gives a lower bound for the type maximum. -/
theorem le_typeMaximum
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (k : Counts (A := A) (Fintype.card K))
    {Q : (K → A) → ℝ} (hQ : Q ∈ outputSet M) :
    countLaw Q k ≤ typeMaximum (K := K) M k := by
  have hc := (outputSet_compact (K := K) M).image
    (continuous_typeProbability (K := K) k)
  have hn : ((fun R : (K → A) → ℝ => countLaw R k) '' outputSet (K := K) M).Nonempty :=
    ⟨countLaw Q k, Q, hQ, rfl⟩
  exact (hc.isGreatest_sSup hn).2 ⟨Q, hQ, rfl⟩

/-- The actual type optimum is attained by a physical output law. -/
theorem typeMaximum_attained [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (k : Counts (A := A) (Fintype.card K)) :
    ∃ Q ∈ outputSet M, countLaw Q k = typeMaximum M k := by
  have hc := (outputSet_compact (K := K) M).image (continuous_typeProbability k)
  exact hc.isGreatest_sSup ((outputSet_nonempty M).image _ ) |>.1

/-- Every exact type maximum obeys any bound proved for all actual outputs. -/
theorem typeMaximum_le [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (k : Counts (A := A) (Fintype.card K)) (c : ℝ)
    (hc : ∀ Q ∈ outputSet M, countLaw Q k ≤ c) : typeMaximum M k ≤ c := by
  obtain ⟨Q, hQ, he⟩ := typeMaximum_attained M k
  rw [← he]
  exact hc Q hQ

/-- The exact-count upper bound uses the actual dual rate when the
histogram has the stated positive target proportions. -/
theorem type_probability_upper_rate [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (hne : ∀ a, M a ≠ 0)
    (r : A → ℝ) (hr : IsProb r) (hrpos : ∀ a, 0 < r a)
    (n : ℕ) {Q : (Fin n → A) → ℝ} (hQ : Q ∈ outputSet M)
    (k : Counts (A := A) (Fintype.card (Fin n)))
    (hk : ∀ a, (k.1 a : ℝ) = (n : ℝ) * r a) :
    countLaw Q k ≤ Real.exp (-(n : ℝ) * RepetitionPairDuality.rate (family M) r) := by
  obtain ⟨v, _, _, _, _, _, _, _, hv, _, hrate, _⟩ :=
    exists_physical_pair_optimizer M hM hsum hne r hr hrpos
  have h := type_probability_upper_of_pair_normalized M hM v hv n hQ k
  have he : (∑ a, (k.1 a : ℝ) * v a) =
      (n : ℝ) * RepetitionPairOptimizer.targetScore r v := by
    simp only [hk, mul_assoc, ← Finset.mul_sum, RepetitionPairOptimizer.targetScore]
  rw [he, ← hrate] at h
  simpa only [neg_mul] using h

theorem typeMaximum_upper_rate [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (hne : ∀ a, M a ≠ 0)
    (r : A → ℝ) (hr : IsProb r) (hrpos : ∀ a, 0 < r a)
    (n : ℕ) (k : Counts (A := A) (Fintype.card (Fin n)))
    (hk : ∀ a, (k.1 a : ℝ) = (n : ℝ) * r a) :
    typeMaximum M k ≤ Real.exp (-(n : ℝ) * RepetitionPairDuality.rate (family M) r) :=
  typeMaximum_le M k _ (fun _ hQ => type_probability_upper_rate M hM hsum hne r hr hrpos n hQ k hk)

/-- Exact physical histogram-probability values agree on an alphabet face
when the prescribed histogram is zero outside that face. -/
theorem typeProbabilityValues_face_eq
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (S : Set A) (k : Counts (A := A) (Fintype.card K))
    (hk : ∀ a, a ∉ S → k.1 a = 0) :
    ((fun Q : (K → A) → ℝ => countLaw Q k) '' outputSet M) =
      ((fun Q : (K → S) → ℝ => countLaw Q (RepetitionPOVMRestriction.faceCounts S k hk)) ''
        outputSet (fun a : S => M a.1)) := by
  let restrictLaw : ((K → A) → ℝ) → ((K → S) → ℝ) :=
    fun Q y => Q (fun i => (y i).1)
  have hset : outputSet (K := K) (fun a : S => M a.1) =
      restrictLaw '' outputSet (K := K) M :=
    RepetitionPOVMRestriction.outputSet_restrict M (fun a : S => a.1)
  rw [hset, Set.image_image]
  apply congrArg (fun f : ((K → A) → ℝ) → ℝ => f '' outputSet (K := K) M)
  funext Q
  exact RepetitionPOVMRestriction.countLaw_face S k hk Q

/-- Exact full-alphabet and support-face physical type optima are equal;
this transports both the attained maximum and the two-sided type estimate. -/
theorem typeMaximum_face_eq
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (S : Set A) (k : Counts (A := A) (Fintype.card K))
    (hk : ∀ a, a ∉ S → k.1 a = 0) :
    typeMaximum (K := K) M k =
      typeMaximum (K := K) (fun a : S => M a.1) (RepetitionPOVMRestriction.faceCounts S k hk) :=
  congrArg sSup (typeProbabilityValues_face_eq M S k hk)

end Physical

section FullPhysicalPairs

variable {L A : Type} [Fintype L] [DecidableEq L] [Fintype A]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- All actual two-copy output laws, in pair-array coordinates. This is the
complete physical output set, not just its positive Gram subfamily. -/
def physicalPairLaws (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) : Set (Matrix A A ℝ) :=
  {Q | RepetitionPOVMPair.pairRecordLinear Q ∈ outputSet (K := Fin 2) M}

omit [Fintype A] in
/-- The pair-array set contains exactly the coordinate transforms of every
actual length-two Born output law. -/
theorem physicalPairLaws_eq_image
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    physicalPairLaws M =
      (fun q : (Fin 2 → A) → ℝ => fun i j => q ((finTwoArrowEquiv A).symm (i, j))) ''
        outputSet M := by
  ext Q
  constructor
  · intro hQ
    exact ⟨RepetitionPOVMPair.pairRecordLinear Q, hQ, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    have he : RepetitionPOVMPair.pairRecordLinear
        (fun i j => q ((finTwoArrowEquiv A).symm (i, j))) = q := by
      ext y
      change q ((finTwoArrowEquiv A).symm ((finTwoArrowEquiv A) y)) = q y
      rw [Equiv.symm_apply_apply]
    change RepetitionPOVMPair.pairRecordLinear _ ∈ outputSet M
    rw [he]
    exact hq

omit [Fintype A] in
/-- The positive Gram family is a physically realized subset of the full
two-copy output set for real effects. -/
theorem family_subset_physicalPairLaws
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hreal : ∀ a, (M a)ᵀ = M a) : family M ⊆ physicalPairLaws M :=
  fun _ hQ => RepetitionPOVMPair.family_mem_outputSet M hreal hQ

omit [Fintype A] in
theorem physicalPairLaws_nonneg
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    {Q : Matrix A A ℝ} (hQ : Q ∈ physicalPairLaws M) : ∀ i j, 0 ≤ Q i j := by
  intro i j
  exact outputSet_nonneg M hM hQ ((finTwoArrowEquiv A).symm (i, j))

/-- Exact conversion between the two-coordinate array moment and the
literal finite-record moment. -/
theorem pairMoment_eq_recordMoment (Q : Matrix A A ℝ) (v : A → ℝ) :
    RepetitionPairOptimizer.pairMoment Q v =
      RepetitionPOVM.moment (RepetitionPOVMPair.pairRecordLinear Q) v := by
  have he : (∑ z : A × A, Q z.1 z.2 * Real.exp (v z.1 + v z.2)) =
      ∑ y : Fin 2 → A, Q (y 0) (y 1) * Real.exp (v (y 0) + v (y 1)) :=
    ((finTwoArrowEquiv A).sum_comp
      (fun z : A × A => Q z.1 z.2 * Real.exp (v z.1 + v z.2))).symm
  rw [Fintype.sum_prod_type] at he
  calc
    _ = ∑ y : Fin 2 → A, Q (y 0) (y 1) * Real.exp (v (y 0) + v (y 1)) := he
    _ = _ := by
      unfold RepetitionPOVM.moment
      simp only [Fin.sum_univ_two]
      rfl

/-- Every actual physical pair law obeys the optimizing Gram family's
moment bound. This lower-bound direction also permits complex effects. -/
theorem physical_pairMoment_le [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    {Q : Matrix A A ℝ} (hQ : Q ∈ physicalPairLaws M) (v : A → ℝ) :
    RepetitionPairOptimizer.pairMoment Q v ≤
      RepetitionPairDuality.optimalMoment (family M) v := by
  have h := moment_le_pairValue M hM v 2 hQ
  rw [← pairMoment_eq_recordMoment, RepetitionPurification.pairValue,
    Real.sq_sqrt (support_nonneg _)] at h
  rw [optimalMoment_family_eq_support M hM v]
  exact h

/-- Gibbs' lower bound for arbitrary target pair laws with the prescribed
average marginal, against every actual physical two-copy output. -/
theorem physical_pair_dualScore_le_cost [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (P Q : Matrix A A ℝ) (hP : RepetitionPairOptimizer.IsPairProb P)
    (hQ : Q ∈ physicalPairLaws M)
    (hs : Supports (RepetitionPairDuality.asLaw P) (RepetitionPairDuality.asLaw Q))
    (r v : A → ℝ) (hmarg : ∀ a, RepetitionPairDuality.averageMarginal P a = r a) :
    RepetitionPairOptimizer.targetScore r v - RepetitionPairDuality.logMoment (family M) v ≤
      kl (RepetitionPairDuality.asLaw P) (RepetitionPairDuality.asLaw Q) / 2 := by
  have hqn := physicalPairLaws_nonneg M hM hQ
  have hg := RepetitionPairDuality.pair_cost_lower_subprob P Q hP hqn hs r v hmarg
  have hl := Real.log_le_log
    (RepetitionPairDuality.pairMoment_pos_of_support P Q hP hqn hs v)
    (physical_pairMoment_le M hM hQ v)
  unfold RepetitionPairDuality.logMoment
  linarith

/-- The dual rate bounds every finite physical two-copy variational cost;
the target pair law need not be symmetric or positive semidefinite. -/
theorem physical_pair_cost_lower [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (P Q : Matrix A A ℝ) (hP : RepetitionPairOptimizer.IsPairProb P)
    (hQ : Q ∈ physicalPairLaws M)
    (hs : Supports (RepetitionPairDuality.asLaw P) (RepetitionPairDuality.asLaw Q))
    (r : A → ℝ) (hmarg : ∀ a, RepetitionPairDuality.averageMarginal P a = r a) :
    RepetitionPairDuality.rate (family M) r ≤
      kl (RepetitionPairDuality.asLaw P) (RepetitionPairDuality.asLaw Q) / 2 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨v, rfl⟩
  exact physical_pair_dualScore_le_cost M hM P Q hP hQ hs r v hmarg

/-- Finite supported costs ranging over all actual physical two-copy
outputs and all pair probability laws with the required average marginal. -/
def physicalPairCosts (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (r : A → ℝ) : Set ℝ := RepetitionPairDuality.pairCosts (physicalPairLaws M) r

/-- The manuscript's full two-copy variational minimum is attained.
Only occupied target effects must be nonzero. The lower bound ranges over
the entire physical output set, while the constructed minimizer belongs to
its positive Gram subfamily. -/
theorem physical_pair_variational_minimum [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hreal : ∀ a, (M a)ᵀ = M a) (hsum : (∑ a, M a) ≤ 1)
    (r : A → ℝ) (hr : IsProb r) (hactive : ∀ a, 0 < r a → M a ≠ 0) :
    IsLeast (physicalPairCosts M r) (RepetitionPairDuality.rate (family M) r) := by
  obtain ⟨v, Q, hQ, hP, hmarg, hsym, _, _, hs, _, hkl, _, _⟩ :=
    RepetitionPairFace.exists_physical_face_optimizer M hM hsum r hr hactive
  constructor
  · exact ⟨RepetitionPairFace.faceTilt r Q v, Q, hP,
      family_subset_physicalPairLaws M hreal hQ,
      RepetitionPairDuality.symmetric_averageMarginal _ hsym r hmarg, hs, by linarith⟩
  · rintro c ⟨P', Q', hP', hQ', hmarg', hs', rfl⟩
    exact physical_pair_cost_lower M hM P' Q' hP' hQ' hs' r hmarg'

/-- The exact infimum over the full physical two-copy output set equals
the rate, with attainment supplied by `physical_pair_variational_minimum`. -/
theorem rate_eq_sInf_full_physical_pairCosts [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hreal : ∀ a, (M a)ᵀ = M a) (hsum : (∑ a, M a) ≤ 1)
    (r : A → ℝ) (hr : IsProb r) (hactive : ∀ a, 0 < r a → M a ≠ 0) :
    RepetitionPairDuality.rate (family M) r = sInf (physicalPairCosts M r) := by
  have hm := physical_pair_variational_minimum M hM hreal hsum r hr hactive
  exact hm.csInf_eq.symm

/-- The family's logarithmic moment is exactly half the log of the actual
same-POVM two-copy physical support in the manuscript's real basis. -/
theorem logMoment_eq_physical_support [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hreal : ∀ a, (M a)ᵀ = M a) (v : A → ℝ) :
    RepetitionPairDuality.logMoment (family M) v =
      Real.log (support (copies (K := Fin 2) (RepetitionPOVM.tilted M v))) / 2 := by
  rw [RepetitionPairDuality.logMoment, optimalMoment_family_eq_support M hM v]
  change Real.log (support (localTensor (RepetitionPOVM.tilted M v)
    (RepetitionPOVM.tilted M v)ᵀ)) / 2 = _
  rw [RepetitionPOVM.tilted_transpose M hreal v, RepetitionPurification.support_copies_two]

/-- Exact identification of the formal rate with the manuscript's
supremum of `r · v - (1/2) log h(Y(v)^{⊗2})`. -/
theorem rate_eq_physical_support_dual [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hreal : ∀ a, (M a)ᵀ = M a) (r : A → ℝ) :
    RepetitionPairDuality.rate (family M) r =
      sSup (Set.range (fun v : A → ℝ => RepetitionPairOptimizer.targetScore r v -
        Real.log (support (copies (K := Fin 2) (RepetitionPOVM.tilted M v))) / 2)) := by
  unfold RepetitionPairDuality.rate
  simp only [logMoment_eq_physical_support M hM hreal]

end FullPhysicalPairs

end Extensions.RepetitionPOVMOptima
