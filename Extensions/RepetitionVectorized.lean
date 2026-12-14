import Extensions.RepetitionDeFinetti
import Extensions.RepetitionTraceNorm
import Extensions.RepetitionMarginal

/-!
# Actual vectorized test densities and disjoint row/column reductions

An arbitrary Hilbert--Schmidt unit local test gives a literal pure density on
paired sites. Selected paired-site approximations are then reduced by an
actual trace-preserving positive map, retaining one row block and one column
block. No positivity assumption on the test matrix is used.
-/

noncomputable section

namespace Extensions.RepetitionVectorized

open Matrix Finset ObservationPermutation
open RepetitionSelection RepetitionMarginal RepetitionPolar RepetitionUniversal
open scoped Classical MatrixOrder ComplexOrder Kronecker

section PureDensity

variable {I H : Type} [Fintype I] [DecidableEq I] [Fintype H]

/-- Literal vectorization in the paired-site basis. -/
def vectorized (X : Matrix (I → H) (I → H) ℂ) : (I → H × H) → ℂ :=
  fun w => X (fun i => (w i).1) (fun i => (w i).2)

/-- The actual rank-one density associated with a Hilbert--Schmidt unit test. -/
def vectorDensity (X : Matrix (I → H) (I → H) ℂ) :
    Matrix (I → H × H) (I → H × H) ℂ :=
  vecMulVec (vectorized X) (star (vectorized X))

omit [DecidableEq I] in
theorem vectorDensity_nonneg (X : Matrix (I → H) (I → H) ℂ) : 0 ≤ vectorDensity X :=
  (Matrix.posSemidef_vecMulVec_self_star _).nonneg

theorem vectorized_sq (X : Matrix (I → H) (I → H) ℂ) :
    RepetitionGram.vecSq (vectorized X) = hsSq X := by
  rw [RepetitionGram.vecSq, hsSq_eq_sum]
  exact (Fintype.sum_equiv pairWords _ _ (fun _ => rfl)).symm

theorem vectorDensity_mass (X : Matrix (I → H) (I → H) ℂ) :
    Third.rt (vectorDensity X) = hsSq X := by
  rw [Third.rt, vectorDensity, Matrix.trace_vecMulVec, dotProduct_comm,
    ← RepetitionGram.vecSq_eq_dot, vectorized_sq]

theorem vectorDensity_trace (X : Matrix (I → H) (I → H) ℂ) (hX : hsSq X = 1) :
    (vectorDensity X).trace = 1 := by
  have hr := RepetitionConditioning.trace_real (vectorDensity X)
    (vectorDensity_nonneg X).posSemidef.isHermitian
  change ((Third.rt (vectorDensity X) : ℝ) : ℂ) = (vectorDensity X).trace at hr
  rw [vectorDensity_mass, hX, Complex.ofReal_one] at hr
  exact hr.symm

theorem vectorDensity_density (X : Matrix (I → H) (I → H) ℂ) (hX : hsSq X = 1) :
    vectorDensity X ∈ RepetitionStateSpace.densitySet (I → H × H) :=
  ⟨vectorDensity_nonneg X, vectorDensity_trace X hX⟩

end PureDensity

section CoordinateEquivalences

variable {I R K H : Type}

/-- Exchange the middle two coordinates of a product of products. -/
def crossRegroup {A B C D : Type} : ((A × B) × (C × D)) ≃ ((A × C) × (B × D)) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Retained rows and columns, followed by their independent complements. -/
def crossSplit (e f : K ↪ I) :
    (((K → H) × (K → H)) × ((Omitted e → H) × (Omitted f → H))) ≃ (I → H × H) :=
  (crossRegroup.trans (Equiv.prodCongr (splitWords e) (splitWords f))).trans pairWords

@[simp]
theorem crossSplit_apply (e f : K ↪ I) (a b : K → H)
    (u : Omitted e → H) (v : Omitted f → H) :
    crossSplit e f ((a, b), (u, v)) =
      pairWords (splitWords e (a, u), splitWords f (b, v)) := rfl

/-- Coordinate reassembly commutes with every pointwise map. -/
theorem splitWords_map {A B : Type} (e : K ↪ I) (g : A → B)
    (x : K → A) (z : Omitted e → A) :
    (fun i => g (splitWords e (x, z) i)) =
      splitWords e ((fun k => g (x k)), (fun i => g (z i))) := by
  funext i
  obtain ⟨u, rfl⟩ := (splitIndex e).surjective i
  cases u <;> simp only [splitIndex_inl, splitIndex_inr, splitWords_apply_selected,
    splitWords_apply_omitted]

/-- The discarded coordinates in two consecutive reductions are exactly the
discarded coordinates of the composite row and column selections. -/
def crossOmittedCompose (e f : K ↪ R) (s : R ↪ I) :
    (((Omitted e → H) × (Omitted f → H)) × (Omitted s → H × H)) ≃
      ((Omitted (e.trans s) → H) × (Omitted (f.trans s) → H)) :=
  ((Equiv.prodCongr (Equiv.refl _) pairWords.symm).trans crossRegroup).trans
    (Equiv.prodCongr (omittedSplitWords e s) (omittedSplitWords f s))

theorem crossSplit_comp (e f : K ↪ R) (s : R ↪ I)
    (x : (K → H) × (K → H)) (u : (Omitted e → H) × (Omitted f → H))
    (z : Omitted s → H × H) :
    splitWords s (crossSplit e f (x, u), z) =
      crossSplit (e.trans s) (f.trans s) (x, crossOmittedCompose e f s (u, z)) := by
  apply (pairWords (I := I) (A := H) (B := H)).symm.injective
  apply Prod.ext
  · change (fun i => (splitWords s (crossSplit e f (x, u), z) i).1) = _
    rw [splitWords_map]
    exact splitWords_comp e s x.1 u.1 (fun i => (z i).1)
  · change (fun i => (splitWords s (crossSplit e f (x, u), z) i).2) = _
    rw [splitWords_map]
    exact splitWords_comp f s x.2 u.2 (fun i => (z i).2)

end CoordinateEquivalences

section CrossReduction

variable {I K H : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype H]

/-- Actual partial trace retaining the rows in `e` and the columns in `f`. -/
def crossReduction (e f : K ↪ I) (ρ : Matrix (I → H × H) (I → H × H) ℂ) :
    Matrix ((K → H) × (K → H)) ((K → H) × (K → H)) ℂ :=
  partialTrace (ρ.submatrix (crossSplit e f) (crossSplit e f))

omit [DecidableEq K] in
theorem crossReduction_entry (e f : K ↪ I)
    (ρ : Matrix (I → H × H) (I → H × H) ℂ)
    (x y : (K → H) × (K → H)) :
    crossReduction e f ρ x y =
      ∑ z : (Omitted e → H) × (Omitted f → H),
        ρ (crossSplit e f (x, z)) (crossSplit e f (y, z)) := rfl

omit [DecidableEq K] in
theorem crossReduction_nonneg (e f : K ↪ I)
    (ρ : Matrix (I → H × H) (I → H × H) ℂ) (hρ : 0 ≤ ρ) :
    0 ≤ crossReduction e f ρ :=
  partialTrace_nonneg _ (hρ.posSemidef.submatrix (crossSplit e f)).nonneg

theorem crossReduction_trace (e f : K ↪ I)
    (ρ : Matrix (I → H × H) (I → H × H) ℂ) : (crossReduction e f ρ).trace = ρ.trace := by
  rw [crossReduction, partialTrace_trace]
  exact Fintype.sum_equiv (crossSplit e f) _ _ (fun _ => rfl)

omit [DecidableEq K] in
theorem crossReduction_sum {Z : Type} [Fintype Z] (e f : K ↪ I)
    (ρ : Z → Matrix (I → H × H) (I → H × H) ℂ) :
    crossReduction e f (∑ z, ρ z) = ∑ z, crossReduction e f (ρ z) := by
  ext x y
  simp only [crossReduction_entry, Matrix.sum_apply]
  exact Finset.sum_comm

omit [DecidableEq K] in
theorem crossReduction_real_smul (e f : K ↪ I) (c : ℝ)
    (ρ : Matrix (I → H × H) (I → H × H) ℂ) :
    crossReduction e f (c • ρ) = c • crossReduction e f ρ := by
  ext x y
  simp only [crossReduction_entry, Matrix.smul_apply, Finset.smul_sum]

omit [DecidableEq K] in
theorem crossReduction_comp {R : Type} [Fintype R] [DecidableEq R]
    (e f : K ↪ R) (s : R ↪ I) (ρ : Matrix (I → H × H) (I → H × H) ℂ) :
    crossReduction e f (coordinateMarginal s ρ) = crossReduction (e.trans s) (f.trans s) ρ := by
  ext x y
  simp only [crossReduction_entry, coordinateMarginal_entry]
  calc
    _ = ∑ p : ((Omitted e → H) × (Omitted f → H)) × (Omitted s → H × H),
        ρ (splitWords s (crossSplit e f (x, p.1), p.2))
          (splitWords s (crossSplit e f (y, p.1), p.2)) :=
      (Fintype.sum_prod_type _).symm
    _ = _ := Fintype.sum_equiv (crossOmittedCompose e f s) _ _ (by
      intro p
      simp only [crossSplit_comp])

variable [DecidableEq H]

theorem traceNorm_crossReduction_sub_le (e f : K ↪ I)
    (ρ σ : Matrix (I → H × H) (I → H × H) ℂ)
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    traceNorm (crossReduction e f ρ - crossReduction e f σ) ≤ traceNorm (ρ - σ) := by
  calc
    _ ≤ traceNorm (ρ.submatrix (crossSplit e f) (crossSplit e f) -
        σ.submatrix (crossSplit e f) (crossSplit e f)) :=
      RepetitionTraceNorm.traceNorm_partialTrace_sub_le _ _ (hρ.submatrix _) (hσ.submatrix _)
    _ = _ := RepetitionTraceNorm.traceNorm_submatrix_equiv (crossSplit e f) (ρ - σ)

end CrossReduction

section LocalMarginals

variable {H : Type} [Fintype H]

/-- Actual row density of a paired-site state. -/
def rowMarginal (σ : Matrix (H × H) (H × H) ℂ) : Matrix H H ℂ := partialTrace σ

/-- Actual column density of a paired-site state. -/
def colMarginal (σ : Matrix (H × H) (H × H) ℂ) : Matrix H H ℂ :=
  partialTrace (σ.submatrix (Equiv.prodComm H H) (Equiv.prodComm H H))

theorem rowMarginal_entry (σ : Matrix (H × H) (H × H) ℂ) (a b : H) :
    rowMarginal σ a b = ∑ c, σ (a, c) (b, c) := rfl

theorem colMarginal_entry (σ : Matrix (H × H) (H × H) ℂ) (a b : H) :
    colMarginal σ a b = ∑ c, σ (c, a) (c, b) := rfl

theorem rowMarginal_nonneg (σ : Matrix (H × H) (H × H) ℂ) (hσ : 0 ≤ σ) :
    0 ≤ rowMarginal σ := partialTrace_nonneg σ hσ

theorem colMarginal_nonneg (σ : Matrix (H × H) (H × H) ℂ) (hσ : 0 ≤ σ) :
    0 ≤ colMarginal σ :=
  partialTrace_nonneg _ (hσ.posSemidef.submatrix (Equiv.prodComm H H)).nonneg

theorem rowMarginal_trace (σ : Matrix (H × H) (H × H) ℂ) :
    (rowMarginal σ).trace = σ.trace := partialTrace_trace σ

theorem colMarginal_trace (σ : Matrix (H × H) (H × H) ℂ) :
    (colMarginal σ).trace = σ.trace := by
  rw [colMarginal, partialTrace_trace]
  exact Fintype.sum_equiv (Equiv.prodComm H H) _ _ (fun _ => rfl)

theorem rowMarginal_density (σ : Matrix (H × H) (H × H) ℂ)
    (hσ : σ ∈ RepetitionStateSpace.densitySet (H × H)) :
    rowMarginal σ ∈ RepetitionStateSpace.densitySet H :=
  ⟨rowMarginal_nonneg σ hσ.1, (rowMarginal_trace σ).trans hσ.2⟩

theorem colMarginal_density (σ : Matrix (H × H) (H × H) ℂ)
    (hσ : σ ∈ RepetitionStateSpace.densitySet (H × H)) :
    colMarginal σ ∈ RepetitionStateSpace.densitySet H :=
  ⟨colMarginal_nonneg σ hσ.1, (colMarginal_trace σ).trans hσ.2⟩

end LocalMarginals

section DisjointTensorReduction

variable {I K H : Type}

/-- The two disjoint retained lists, enumerated as a single coordinate list. -/
def unionEmbedding (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b) : K ⊕ K ↪ I where
  toFun := Sum.elim e f
  inj' := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (e.injective hab)
      | inr b => exact (hd a b hab).elim
    | inr a =>
      cases b with
      | inl b => exact (hd b a hab.symm).elim
      | inr b => exact congrArg Sum.inr (f.injective hab)

/-- The complement of the left inclusion is precisely the right summand. -/
def omittedInlEquiv (A B : Type) : B ≃ Omitted (Function.Embedding.inl : A ↪ A ⊕ B) :=
  Equiv.ofBijective (fun b => ⟨Sum.inr b, by rintro ⟨a, h⟩; cases h⟩) (by
    constructor
    · intro a b h
      exact Sum.inr.inj (congrArg Subtype.val h)
    · rintro ⟨i, hi⟩
      cases i with
      | inl a => exact (hi ⟨a, rfl⟩).elim
      | inr b => exact ⟨b, rfl⟩)

/-- The complement of the right inclusion is precisely the left summand. -/
def omittedInrEquiv (A B : Type) : A ≃ Omitted (Function.Embedding.inr : B ↪ A ⊕ B) :=
  Equiv.ofBijective (fun a => ⟨Sum.inl a, by rintro ⟨b, h⟩; cases h⟩) (by
    constructor
    · intro a b h
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨i, hi⟩
      cases i with
      | inl a => exact ⟨a, rfl⟩
      | inr b => exact (hi ⟨b, rfl⟩).elim)

/-- Independent omitted row and column words for two canonical blocks. -/
def sumCrossEnvironment : ((K → H) × (K → H)) ≃
    ((Omitted (Function.Embedding.inl : K ↪ K ⊕ K) → H) ×
      (Omitted (Function.Embedding.inr : K ↪ K ⊕ K) → H)) :=
  Equiv.prodCongr ((omittedInlEquiv K K).arrowCongr (Equiv.refl H))
    ((omittedInrEquiv K K).arrowCongr (Equiv.refl H))

theorem crossSplit_inl (a b c d : K → H) (k : K) :
    crossSplit (Function.Embedding.inl : K ↪ K ⊕ K) Function.Embedding.inr
      ((a, b), sumCrossEnvironment (c, d)) (Sum.inl k) = (a k, d k) := by
  apply Prod.ext
  · exact splitWords_apply_selected _ _ _ k
  · change splitWords (Function.Embedding.inr : K ↪ K ⊕ K)
      (b, (sumCrossEnvironment (c, d)).2) (omittedInrEquiv K K k).val = d k
    rw [splitWords_apply_omitted]
    simp [sumCrossEnvironment]

theorem crossSplit_inr (a b c d : K → H) (k : K) :
    crossSplit (Function.Embedding.inl : K ↪ K ⊕ K) Function.Embedding.inr
      ((a, b), sumCrossEnvironment (c, d)) (Sum.inr k) = (c k, b k) := by
  apply Prod.ext
  · change splitWords (Function.Embedding.inl : K ↪ K ⊕ K)
      (a, (sumCrossEnvironment (c, d)).1) (omittedInlEquiv K K k).val = c k
    rw [splitWords_apply_omitted]
    simp [sumCrossEnvironment]
  · exact splitWords_apply_selected _ _ _ k

variable [Fintype K] [DecidableEq K] [Fintype H]

open ObservationTensorInvariant

/-- Independent row/column partial traces factor exactly for two tensor blocks. -/
theorem crossReduction_sum_tensorPower (σ : Matrix (H × H) (H × H) ℂ) :
    crossReduction (Function.Embedding.inl : K ↪ K ⊕ K) Function.Embedding.inr
      (tensorPower (I := K ⊕ K) σ) =
        tensorPower (I := K) (rowMarginal σ) ⊗ₖ tensorPower (I := K) (colMarginal σ) := by
  ext x y
  rw [crossReduction_entry]
  calc
    _ = ∑ z : (K → H) × (K → H),
        (∏ k, σ (x.1 k, z.2 k) (y.1 k, z.2 k)) *
          ∏ k, σ (z.1 k, x.2 k) (z.1 k, y.2 k) := by
      symm
      apply Fintype.sum_equiv sumCrossEnvironment
      intro z
      rcases x with ⟨a, b⟩
      rcases y with ⟨a', b'⟩
      rcases z with ⟨c, d⟩
      simp only [tensorPower, Fintype.prod_sum_type, crossSplit_inl, crossSplit_inr]
    _ = (∑ d : K → H, ∏ k, σ (x.1 k, d k) (y.1 k, d k)) *
        (∑ c : K → H, ∏ k, σ (c k, x.2 k) (c k, y.2 k)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      change _ = (∏ k, ∑ d, σ (x.1 k, d) (y.1 k, d)) *
        ∏ k, ∑ c, σ (c, x.2 k) (c, y.2 k)
      exact congrArg₂ (fun a b : ℂ => a * b)
        (Fintype.prod_sum (fun (k : K) (d : H) => σ (x.1 k, d) (y.1 k, d))).symm
        (Fintype.prod_sum (fun (k : K) (c : H) => σ (c, x.2 k) (c, y.2 k))).symm

variable [Fintype I] [DecidableEq I]

/-- A normalized paired-site tensor power reduces on arbitrary disjoint row
and column coordinate lists to the tensor powers of its two actual marginals. -/
theorem crossReduction_tensorPower (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (σ : Matrix (H × H) (H × H) ℂ) (hσ : σ.trace = 1) :
    crossReduction e f (tensorPower (I := I) σ) =
      tensorPower (I := K) (rowMarginal σ) ⊗ₖ tensorPower (I := K) (colMarginal σ) := by
  have h := crossReduction_comp (Function.Embedding.inl : K ↪ K ⊕ K)
    Function.Embedding.inr (unionEmbedding e f hd) (tensorPower (I := I) σ)
  rw [coordinateMarginal_tensorPower _ σ hσ, crossReduction_sum_tensorPower] at h
  exact h.symm

theorem crossReduction_tensorPower_mixture {Z : Type} [Fintype Z]
    (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b) (p : Z → ℝ)
    (σ : Z → Matrix (H × H) (H × H) ℂ) (hσ : ∀ z, (σ z).trace = 1) :
    crossReduction e f (∑ z, p z • tensorPower (I := I) (σ z)) =
      ∑ z, p z • (tensorPower (I := K) (rowMarginal (σ z)) ⊗ₖ
        tensorPower (I := K) (colMarginal (σ z))) := by
  rw [crossReduction_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [crossReduction_real_smul, crossReduction_tensorPower e f hd _ (hσ z)]

end DisjointTensorReduction

section SelectedVectorMixture

variable {I R K H Z : Type} [Fintype I] [DecidableEq I]
  [Fintype R] [DecidableEq R] [Fintype K] [DecidableEq K]
  [Fintype H] [DecidableEq H] [Fintype Z]

open ObservationTensorInvariant

/-- Every genuine finite paired-state mixture approximation gives, with the
same error, the actual disjoint row/column mixture for the original test. -/
theorem vectorDensity_cross_mixture_of_selection (s : R ↪ I) (e f : K ↪ R)
    (hd : ∀ a b, e a ≠ f b) (X : Matrix (I → H) (I → H) ℂ)
    (p : Z → ℝ) (hp : ∀ z, 0 ≤ p z) (σ : Z → Matrix (H × H) (H × H) ℂ)
    (hσ : ∀ z, 0 ≤ σ z) (htr : ∀ z, (σ z).trace = 1) (η : ℝ)
    (herr : traceNorm (coordinateMarginal s (vectorDensity X) -
      ∑ z, p z • tensorPower (I := R) (σ z)) ≤ η) :
    traceNorm (crossReduction (e.trans s) (f.trans s) (vectorDensity X) -
      ∑ z, p z • (tensorPower (I := K) (rowMarginal (σ z)) ⊗ₖ
        tensorPower (I := K) (colMarginal (σ z)))) ≤ η := by
  have hmix : 0 ≤ ∑ z, p z • tensorPower (I := R) (σ z) := by
    apply Finset.sum_nonneg
    intro z _
    exact ((productMatrix_nonneg (fun _ : R => σ z) (fun _ => hσ z)).posSemidef.smul
      (hp z)).nonneg
  rw [← crossReduction_comp,
    ← crossReduction_tensorPower_mixture e f hd p σ htr]
  exact (traceNorm_crossReduction_sub_le e f _ _
    (coordinateMarginal_nonneg s _ (vectorDensity_nonneg X)).posSemidef.isHermitian
    hmix.posSemidef.isHermitian).trans herr

end SelectedVectorMixture

end Extensions.RepetitionVectorized
