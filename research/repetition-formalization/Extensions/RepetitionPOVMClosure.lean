import Extensions.RepetitionPOVMState
import Extensions.RepetitionAttainment

/-!
# Physical preparation closure for finite-alphabet output laws

Independent blocks, shared classical mixing, and copy permutations are
implemented on the actual matrix states and their Born record laws.
-/

noncomputable section

namespace Extensions.RepetitionPOVMClosure

open Matrix Finset RepetitionGram RepetitionMarginal RepetitionOperational
open RepetitionPrefactor RepetitionTensorPower RepetitionPOVM RepetitionPOVMState
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {L K R A : Type} [Fintype L] [DecidableEq L]
  [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R] [Fintype A]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- Relabel all copies locally by the same equivalence. -/
def reindexCopies (e : K ≃ R)
    (ρ : Matrix (∀ l, R → H l) (∀ l, R → H l) ℂ) :
    Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ :=
  ρ.submatrix (Equiv.piCongrRight (fun l => Equiv.arrowCongr e (Equiv.refl (H l))))
    (Equiv.piCongrRight (fun l => Equiv.arrowCongr e (Equiv.refl (H l))))

omit [DecidableEq L] [∀ l, DecidableEq (H l)] in
theorem reindexCopies_mem (e : K ≃ R)
    {ρ : Matrix (∀ l, R → H l) (∀ l, R → H l) ℂ} (hρ : ρ ∈ separableStates) :
    reindexCopies e ρ ∈ separableStates :=
  reindex_mem (fun l => Equiv.arrowCongr e (Equiv.refl (H l))) hρ

omit [Fintype L] [DecidableEq L] [DecidableEq K] [DecidableEq R] [Fintype A]
  [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)] in
theorem outcomeEffect_equiv (e : K ≃ R)
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (y : K → A) :
    outcomeEffect M y = reindexCopies e (outcomeEffect M (y ∘ e.symm)) := by
  ext x z
  change (∏ k : K, M (y k) (fun l => x l k) (fun l => z l k)) =
    ∏ r : R, M (y (e.symm r)) (fun l => x l (e.symm r)) (fun l => z l (e.symm r))
  exact (e.symm.prod_comp (fun k => M (y k) (fun l => x l k) (fun l => z l k))).symm

omit [Fintype A] [∀ l, DecidableEq (H l)] in
theorem probability_reindexCopies (e : K ≃ R)
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (ρ : Matrix (∀ l, R → H l) (∀ l, R → H l) ℂ) (y : K → A) :
    probability M (reindexCopies e ρ) y = probability M ρ (y ∘ e.symm) := by
  rw [probability, outcomeEffect_equiv e, reindexCopies, reindexCopies,
    Matrix.submatrix_mul_equiv, rt_submatrix_equiv]
  rfl

omit [Fintype A] in
/-- Every relabeled actual output law is still physically attainable. -/
theorem outputSet_equiv (e : K ≃ R)
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    {Q : (R → A) → ℝ} (hQ : Q ∈ outputSet M) :
    (fun y : K → A => Q (y ∘ e.symm)) ∈ outputSet M := by
  obtain ⟨ρ, hρ, rfl⟩ := hQ
  refine ⟨reindexCopies e ρ, reindexCopies_mem e hρ, ?_⟩
  ext y
  exact probability_reindexCopies e M ρ y

/-- Prepare two independent physical blocks and concatenate their copy labels. -/
def combineState
    (ρ : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ)
    (σ : Matrix (∀ l, R → H l) (∀ l, R → H l) ℂ) :
    Matrix (∀ l, (K ⊕ R) → H l) (∀ l, (K ⊕ R) → H l) ℂ :=
  (localTensor ρ σ).submatrix
    (Equiv.piCongrRight (fun l => Equiv.sumArrowEquivProdArrow K R (H l)))
    (Equiv.piCongrRight (fun l => Equiv.sumArrowEquivProdArrow K R (H l)))

omit [DecidableEq L] [∀ l, DecidableEq (H l)] in
theorem combineState_mem
    {ρ : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ}
    {σ : Matrix (∀ l, R → H l) (∀ l, R → H l) ℂ}
    (hρ : ρ ∈ separableStates) (hσ : σ ∈ separableStates) :
    combineState ρ σ ∈ separableStates :=
  reindex_mem _ (localTensor_mem hρ hσ)

omit [Fintype L] [DecidableEq L] [DecidableEq K] [DecidableEq R] [Fintype A]
  [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)] in
theorem outcomeEffect_disjoint
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (y : K ⊕ R → A) :
    outcomeEffect M y = combineState
      (outcomeEffect M (y ∘ Sum.inl)) (outcomeEffect M (y ∘ Sum.inr)) := by
  ext x z
  change (∏ k : K ⊕ R, M (y k) (fun l => x l k) (fun l => z l k)) =
    (∏ k : K, M (y (Sum.inl k)) (fun l => x l (Sum.inl k)) (fun l => z l (Sum.inl k))) *
    ∏ r : R, M (y (Sum.inr r)) (fun l => x l (Sum.inr r)) (fun l => z l (Sum.inr r))
  exact Fintype.prod_sum_type _

omit [Fintype A] in
/-- Independent physical states give the product of their actual Born laws. -/
theorem probability_combineState
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (ρ : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ)
    (σ : Matrix (∀ l, R → H l) (∀ l, R → H l) ℂ)
    (hρ : 0 ≤ ρ) (y : K ⊕ R → A) :
    probability M (combineState ρ σ) y =
      probability M ρ (y ∘ Sum.inl) * probability M σ (y ∘ Sum.inr) := by
  rw [probability, outcomeEffect_disjoint, combineState, combineState,
    Matrix.submatrix_mul_equiv, rt_submatrix_equiv,
    rt_localTensor_mul _ _ _ _ hρ.posSemidef.isHermitian
      (outcomeEffect_nonneg M hM _).posSemidef.isHermitian]
  rfl

omit [Fintype A] in
/-- The product of two attainable record laws is attainable by independent
physical block preparation. -/
theorem outputSet_product
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    {Q : (K → A) → ℝ} {S : (R → A) → ℝ}
    (hQ : Q ∈ outputSet M) (hS : S ∈ outputSet M) :
    (fun y : K ⊕ R → A => Q (y ∘ Sum.inl) * S (y ∘ Sum.inr)) ∈ outputSet M := by
  obtain ⟨ρ, hρ, rfl⟩ := hQ
  obtain ⟨σ, hσ, rfl⟩ := hS
  refine ⟨combineState ρ σ, combineState_mem hρ hσ, ?_⟩
  ext y
  exact probability_combineState M hM ρ σ (separableStates_density hρ).1 y

omit [Fintype A] in
/-- Finite shared randomness mixes actual record laws without leaving the
physical output set. -/
theorem outputSet_mixture {J : Type} [Fintype J]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (w : J → ℝ) (hw : RepetitionClassical.IsProb w)
    (Q : J → (K → A) → ℝ) (hQ : ∀ j, Q j ∈ outputSet M) :
    (fun y => ∑ j, w j * Q j y) ∈ outputSet M := by
  have h := (outputSet_convex (K := K) M).sum_mem
    (t := (univ : Finset J)) (fun j _ => hw.1 j) hw.2 (fun j _ => hQ j)
  convert h using 1
  ext y
  simp

omit [Fintype A] in
/-- The complete set of actual output laws is compact, including boundary
laws with zero probabilities. -/
theorem outputSet_compact
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    IsCompact (outputSet (K := K) M) :=
  RepetitionAttainment.separableStates_compact.image (continuous_probability M)

omit [Fintype A] in
/-- Every finite record space has an attainable output law in nonzero local
dimensions, including the zero-copy record. -/
theorem outputSet_nonempty [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    (outputSet (K := K) M).Nonempty := by
  obtain ⟨x, hx⟩ := RepetitionAttainment.normalizedVectors_nonempty
    (H := fun l => K → H l)
  exact ⟨_, ⟨rankOne (productVector x),
    subset_convexHull ℝ _ ⟨x, fun l => hx l (Set.mem_univ _), rfl⟩, rfl⟩⟩

end Extensions.RepetitionPOVMClosure
