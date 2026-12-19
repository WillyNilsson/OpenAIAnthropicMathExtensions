import Extensions.RepetitionTypeSites
import Extensions.RepetitionPOVMOptima
import Extensions.RepetitionCountTilt
import Extensions.RepetitionTypeRemainder

/-!
# Actual physical relative-entropy type law

The pair optimizer, literal pair/singleton comparison, all-copy physical moment
bound, site reindexing and support-face identities are assembled on the actual
finite-alphabet Born output sets.
-/

noncomputable section
namespace Extensions.RepetitionTypeLaw

open Matrix Finset RepetitionClassical RepetitionRelativeEntropy RepetitionCountLaw
open RepetitionPairOptimizer RepetitionPairDuality RepetitionPairFamily RepetitionPairFace
open RepetitionPOVM RepetitionPOVMClosure RepetitionPOVMCompare RepetitionPOVMFaithful
open RepetitionPOVMOptima RepetitionTypeSites
open scoped Classical MatrixOrder ComplexOrder

variable {L A : Type} [Fintype L] [DecidableEq L] [Fintype A]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]
  [∀ l, Nonempty (H l)]

/-- The literal classical comparison bound becomes an upper bound on the
actual physical optimization at every sufficiently large copy number. -/
theorem eventual_minCost_upper_of_comparison
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (hne : ∀ a, M a ≠ 0)
    (hreal : ∀ a, (M a)ᵀ = M a) (r : A → ℝ) (hr : IsProb r)
    (Q : Matrix A A ℝ) (hQ : Q ∈ family M) (v : A → ℝ) (C : ℝ) (N₀ : ℕ)
    (hcomparison : ∀ N ≥ N₀, ∀ f : ℕ, Fintype.card A ≤ f → f ≤ Fintype.card A+1 →
      kl (iid (I := PairSites (Fin N) (Fin f)) r)
        (comparison (asLaw Q) (faithfulLaw M)) ≤
      (Fintype.card (PairSites (Fin N) (Fin f)) : ℝ)*targetScore r v+C) :
    ∀ n : ℕ, 2*N₀+Fintype.card A ≤ n →
      minCost (K := Fin n) M r ≤ (n:ℝ)*targetScore r v+C := by
  intro n hn
  obtain ⟨N,f,hN,hf,hNF⟩ := exists_pair_partition (Fintype.card A) N₀ n hn
  have hlo : Fintype.card A ≤ f := by rcases hf with rfl | rfl <;> omega
  have hhi : f ≤ Fintype.card A+1 := by rcases hf with rfl | rfl <;> omega
  let e := pairSitesEquiv N f n hNF
  let q : (PairSites (Fin N) (Fin f) → A) → ℝ := comparison (asLaw Q) (faithfulLaw M)
  have hq : q ∈ outputSet M := faithful_comparison_mem_outputSet M hM hreal hQ
  have hqpos : ∀ y, 0 < q y := RepetitionCountTilt.comparison_pos_of_nonneg
    (asLaw Q) (faithfulLaw M) (fun z => family_nonneg M hM hQ z.1 z.2)
      (fun a => faithfulLaw_pos M hM a (hne a))
  have hs : Supports (iid r) q := supports_of_pos _ _ hqpos
  have hq' := outputSet_equiv e.symm M hq
  have hs' := supports_iid_reindex e r q hs
  have hbound := hcomparison N hN f hlo hhi
  have hcard : Fintype.card (PairSites (Fin N) (Fin f)) = n := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  rw [hcard] at hbound
  calc
    minCost (K := Fin n) M r ≤ kl (iid r) (fun y : Fin n → A => q (y ∘ e)) :=
      minCost_le M hM hsum r hr hq' hs'
    _ = kl (iid r) q := (kl_iid_reindex e r q).symm
    _ ≤ (n:ℝ)*targetScore r v+C := hbound

/-- Exact equality of the original physical rate and the positive-support
face rate, with all inaccessible zero-target labels retained in the source. -/
theorem physical_rate_face
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (r : A → ℝ) (hr : IsProb r)
    (hactive : ∀ a, 0 < r a → M a ≠ 0) :
    rate (family M) r = rate (family (fun a : positiveSupport r => M a))
      (fun a : positiveSupport r => r a) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hface,_⟩ :=
    exists_physical_face_optimizer M hM hsum r hr hactive
  exact hface

/-- The physical KL infimum has the exact dual lower bound for arbitrary
target laws, including targets on a proper support face. -/
theorem minCost_lower_rate_support
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (r : A → ℝ) (hr : IsProb r)
    (hactive : ∀ a, 0 < r a → M a ≠ 0) (n : ℕ) :
    (n:ℝ)*rate (family M) r ≤ minCost (K := Fin n) M r := by
  rw [physical_rate_face M hM hsum r hr hactive,
    minCost_face_eq M (positiveSupport r) r (zero_off_positiveSupport r hr)]
  exact minCost_lower_rate (fun a : positiveSupport r => M a) (fun a => hM a)
    (restricted_effects_sum_le M hM hsum (positiveSupport r))
    (fun a => hactive a a.property) (fun a : positiveSupport r => r a)
    (isProb_positiveSupport r hr) (fun a => a.property) n

/-- Once the literal comparison has its uniform bounded remainder, its
actual physical infimum has the same remainder at every copy number. -/
theorem bounded_minCost_of_comparison
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (hne : ∀ a, M a ≠ 0)
    (hreal : ∀ a, (M a)ᵀ = M a) (r : A → ℝ) (hr : IsProb r)
    (hrpos : ∀ a, 0 < r a) (Q : Matrix A A ℝ) (hQ : Q ∈ family M)
    (v : A → ℝ) (hrate : rate (family M) r = targetScore r v) (C : ℝ) (N₀ : ℕ)
    (hcomparison : ∀ N ≥ N₀, ∀ f : ℕ, Fintype.card A ≤ f → f ≤ Fintype.card A+1 →
      kl (iid (I := PairSites (Fin N) (Fin f)) r)
        (comparison (asLaw Q) (faithfulLaw M)) ≤
      (Fintype.card (PairSites (Fin N) (Fin f)) : ℝ)*targetScore r v+C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n : ℕ,
      (n:ℝ)*rate (family M) r ≤ minCost (K := Fin n) M r ∧
      minCost (K := Fin n) M r ≤ (n:ℝ)*rate (family M) r+C' := by
  have he := eventual_minCost_upper_of_comparison M hM hsum hne hreal r hr Q hQ v C N₀ hcomparison
  rw [← hrate] at he
  obtain ⟨C',hC',hbound⟩ := uniform_bound_of_eventual
    (fun n => minCost (K := Fin n) M r) (rate (family M) r) C
    (2*N₀+Fintype.card A) he
  exact ⟨C',hC',fun n => ⟨minCost_lower_rate M hM hsum hne r hr hrpos n,hbound n⟩⟩

/-- The complete bounded relative-entropy remainder for a positive target.
The comparison, optimizer, diagonal atoms and count estimates are all
constructed from the original effects; none is supplied as a premise. -/
theorem bounded_relative_entropy_of_pos
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (hne : ∀ a, M a ≠ 0)
    (hreal : ∀ a, (M a)ᵀ = M a) (r : A → ℝ) (hr : IsProb r)
    (hrpos : ∀ a, 0 < r a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (n:ℝ)*rate (family M) r ≤ minCost (K := Fin n) M r ∧
      minCost (K := Fin n) M r ≤ (n:ℝ)*rate (family M) r+C := by
  have hmass : 0 < ∑ a, r a := by rw [hr.2]; norm_num
  obtain ⟨a,_,_⟩ := (sum_pos_iff_of_nonneg (fun a _ => hr.1 a)).mp hmass
  let : Nonempty A := ⟨a⟩
  obtain ⟨v,Q,hQ,hμ,hmarg,_,hdiag,_,_,_,hrate,_⟩ :=
    exists_physical_pair_optimizer M hM hsum hne r hr hrpos
  have hsymm := tilted_symmetric Q (family_symmetric M hQ) v
  obtain ⟨C,_,N₀,hcomparison⟩ := RepetitionTypeRemainder.exists_uniform_comparison_kl_bound
    (asLaw Q) (asLaw (RepetitionPairOptimizer.tilted Q v)) r (faithfulLaw M) v
    (fun z => family_nonneg M hM hQ z.1 z.2) (asLaw_isProb hμ) hr hrpos
    (fun a => faithfulLaw_pos M hM a (hne a)) hsymm hmarg
    (fun a => (sq_pos_of_pos (hrpos a)).trans_le (hdiag a)) (fun _ => rfl)
  exact bounded_minCost_of_comparison M hM hsum hne hreal r hr hrpos Q hQ v hrate C N₀ hcomparison

/-- The actual all-copy physical type law, including arbitrary zero target
coordinates. The constant depends only on the fixed measurement and target.
Every occupied target effect must be nonzero; unsupported infinite-rate
targets are deliberately outside this finite-cost statement. -/
theorem bounded_relative_entropy
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (hreal : ∀ a, (M a)ᵀ = M a)
    (r : A → ℝ) (hr : IsProb r) (hactive : ∀ a, 0 < r a → M a ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (n:ℝ)*rate (family M) r ≤ minCost (K := Fin n) M r ∧
      minCost (K := Fin n) M r ≤ (n:ℝ)*rate (family M) r+C := by
  obtain ⟨C,hC,hbound⟩ := bounded_relative_entropy_of_pos
    (fun a : positiveSupport r => M a) (fun a => hM a)
    (restricted_effects_sum_le M hM hsum (positiveSupport r))
    (fun a => hactive a a.property) (fun a => hreal a)
    (fun a : positiveSupport r => r a) (isProb_positiveSupport r hr) (fun a => a.property)
  refine ⟨C,hC,fun n => ?_⟩
  simpa only [physical_rate_face M hM hsum r hr hactive,
    minCost_face_eq (K := Fin n) M (positiveSupport r) r (zero_off_positiveSupport r hr)] using hbound n

/-- The literal comparison's histogram lower bound is attained by an
actual physical output on the conventional first n positions. -/
theorem eventual_typeMaximum_lower_of_comparison
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hreal : ∀ a, (M a)ᵀ = M a) (r : A → ℝ)
    (Q : Matrix A A ℝ) (hQ : Q ∈ family M) (v : A → ℝ) (C : ℝ) (N₀ : ℕ)
    (hcomparison : ∀ N ≥ N₀, ∀ f : ℕ, Fintype.card A ≤ f → f ≤ Fintype.card A+1 →
      ∀ k : Counts (A := A) (Fintype.card (PairSites (Fin N) (Fin f))),
      (∀ a, (k.1 a:ℝ) = (Fintype.card (PairSites (Fin N) (Fin f)):ℝ)*r a) →
      Real.exp (-(Fintype.card (PairSites (Fin N) (Fin f)):ℝ)*targetScore r v -
        ((Fintype.card A:ℝ)-1)/2*Real.log (Fintype.card (PairSites (Fin N) (Fin f))) - C) ≤
        countLaw (comparison (P := Fin N) (S := Fin f) (asLaw Q) (faithfulLaw M)) k) :
    ∀ n : ℕ, 2*N₀+Fintype.card A ≤ n →
      ∀ k : Counts (A := A) (Fintype.card (Fin n)),
      (∀ a, (k.1 a:ℝ) = (n:ℝ)*r a) →
      Real.exp (-(n:ℝ)*targetScore r v - ((Fintype.card A:ℝ)-1)/2*Real.log n-C) ≤
        typeMaximum M k := by
  intro n hn k hk
  obtain ⟨N,f,hN,hf,hNF⟩ := exists_pair_partition (Fintype.card A) N₀ n hn
  have hlo : Fintype.card A ≤ f := by rcases hf with rfl | rfl <;> omega
  have hhi : f ≤ Fintype.card A+1 := by rcases hf with rfl | rfl <;> omega
  let e := pairSitesEquiv N f n hNF
  let q : (PairSites (Fin N) (Fin f) → A) → ℝ := comparison (asLaw Q) (faithfulLaw M)
  have hq : q ∈ outputSet M := faithful_comparison_mem_outputSet M hM hreal hQ
  have hq' := outputSet_equiv e.symm M hq
  have hcard : (Fintype.card (PairSites (Fin N) (Fin f)):ℝ) = n := by
    exact_mod_cast (Fintype.card_congr e).trans (Fintype.card_fin n)
  have hk' : ∀ a, ((reindexCounts e k).1 a:ℝ) =
      (Fintype.card (PairSites (Fin N) (Fin f)):ℝ)*r a := by
    intro a
    change (k.1 a:ℝ) = _
    rw [hcard]
    exact hk a
  have hlower := hcomparison N hN f hlo hhi (reindexCounts e k) hk'
  calc
    _ ≤ countLaw q (reindexCounts e k) := by simpa only [hcard] using hlower
    _ = countLaw (fun y : Fin n → A => q (y ∘ e)) k := countLaw_reindex e q k
    _ ≤ typeMaximum M k := le_typeMaximum M k hq'

/-- The exact empirical target type has matching exponential scale and an
explicit polynomial lower prefactor, for every sufficiently large integral type. -/
theorem type_probability_bounds_of_pos
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (hne : ∀ a, M a ≠ 0)
    (hreal : ∀ a, (M a)ᵀ = M a) (r : A → ℝ) (hr : IsProb r)
    (hrpos : ∀ a, 0 < r a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ k : Counts (A := A) (Fintype.card (Fin n)),
      (∀ a, (k.1 a:ℝ) = (n:ℝ)*r a) →
      Real.exp (-(n:ℝ)*rate (family M) r - ((Fintype.card A:ℝ)-1)/2*Real.log n-C) ≤
        typeMaximum M k ∧
      typeMaximum M k ≤ Real.exp (-(n:ℝ)*rate (family M) r) := by
  have hmass : 0 < ∑ a, r a := by rw [hr.2]; norm_num
  obtain ⟨a,_,_⟩ := (sum_pos_iff_of_nonneg (fun a _ => hr.1 a)).mp hmass
  let : Nonempty A := ⟨a⟩
  obtain ⟨v,Q,hQ,hμ,hmarg,_,hdiag,_,_,_,hrate,_⟩ :=
    exists_physical_pair_optimizer M hM hsum hne r hr hrpos
  have hsymm := tilted_symmetric Q (family_symmetric M hQ) v
  obtain ⟨C,hC,N₀,hcomparison⟩ := RepetitionTypeRemainder.exists_uniform_comparison_type_bound
    (asLaw Q) (asLaw (RepetitionPairOptimizer.tilted Q v)) r (faithfulLaw M) v
    (fun z => family_nonneg M hM hQ z.1 z.2) (asLaw_isProb hμ) hr hrpos
    (fun a => faithfulLaw_pos M hM a (hne a)) hsymm hmarg
    (fun a => (sq_pos_of_pos (hrpos a)).trans_le (hdiag a)) (fun _ => rfl)
  refine ⟨C,hC,2*N₀+Fintype.card A,?_⟩
  intro n hn k hk
  refine ⟨?_,typeMaximum_upper_rate M hM hsum hne r hr hrpos n k hk⟩
  rw [hrate]
  exact eventual_typeMaximum_lower_of_comparison M hM hreal r Q hQ v C N₀ hcomparison n hn k hk

/-- Exact empirical-type asymptotics on the original alphabet, including
proper target support faces. The polynomial dimension is the size of the
positive target support, and both bounds concern the actual physical maximum. -/
theorem type_probability_bounds
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (hreal : ∀ a, (M a)ᵀ = M a)
    (r : A → ℝ) (hr : IsProb r) (hactive : ∀ a, 0 < r a → M a ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ k : Counts (A := A) (Fintype.card (Fin n)),
      (∀ a, (k.1 a:ℝ) = (n:ℝ)*r a) →
      Real.exp (-(n:ℝ)*rate (family M) r -
        ((Fintype.card (positiveSupport r):ℝ)-1)/2*Real.log n-C) ≤ typeMaximum M k ∧
      typeMaximum M k ≤ Real.exp (-(n:ℝ)*rate (family M) r) := by
  obtain ⟨C,hC,n₀,hbound⟩ := type_probability_bounds_of_pos
    (fun a : positiveSupport r => M a) (fun a => hM a)
    (restricted_effects_sum_le M hM hsum (positiveSupport r))
    (fun a => hactive a a.property) (fun a => hreal a)
    (fun a : positiveSupport r => r a) (isProb_positiveSupport r hr) (fun a => a.property)
  refine ⟨C,hC,n₀,?_⟩
  intro n hn k hk
  have hkzero (a : A) (ha : a ∉ positiveSupport r) : k.1 a = 0 := by
    have h := hk a
    rw [zero_off_positiveSupport r hr a ha, mul_zero] at h
    exact_mod_cast h
  have hkface (a : positiveSupport r) :
      ((RepetitionPOVMRestriction.faceCounts (positiveSupport r) k hkzero).1 a:ℝ) =
        (n:ℝ)*r a := hk a
  have h := hbound n hn (RepetitionPOVMRestriction.faceCounts (positiveSupport r) k hkzero) hkface
  simpa only [physical_rate_face M hM hsum r hr hactive,
    typeMaximum_face_eq M (positiveSupport r) k hkzero] using h

#print axioms bounded_relative_entropy
#print axioms type_probability_bounds_of_pos
#print axioms type_probability_bounds

end Extensions.RepetitionTypeLaw
