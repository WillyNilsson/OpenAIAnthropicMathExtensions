import Extensions.RepetitionStateSpace
import Extensions.RepetitionRamsey
import Extensions.RepetitionUniversal

/-!
# Uniform ordered homogeneity of actual quantum marginals

The marginal maps explicitly split selected coordinates from their complement
and trace the complement. Finite trace-norm state-space cells and the proved
two-arity Ramsey theorem then select common ordered positions for every member
of a finite dependent family of laboratories.
-/

noncomputable section

namespace Extensions.RepetitionSelection

open Matrix RepetitionStateSpace RepetitionRamsey RepetitionMarginal
open scoped Classical MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I K H : Type}

/-- The literal complement of an injective list of selected coordinates. -/
abbrev Omitted (e : K ↪ I) := {i : I // i ∉ Set.range e}

/-- Selected and omitted coordinate labels partition the original labels. -/
def splitIndex (e : K ↪ I) : K ⊕ Omitted e ≃ I :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl (Omitted e))).trans
    (Equiv.sumCompl (fun i => i ∈ Set.range e))

@[simp]
theorem splitIndex_inl (e : K ↪ I) (k : K) : splitIndex e (.inl k) = e k := rfl

@[simp]
theorem splitIndex_inr (e : K ↪ I) (i : Omitted e) : splitIndex e (.inr i) = i := rfl

/-- Reassemble selected and omitted words into the original coordinate order. -/
def splitWords (e : K ↪ I) : ((K → H) × (Omitted e → H)) ≃ (I → H) :=
  (Equiv.prodCongr
    ((Equiv.ofInjective e e.injective).arrowCongr (Equiv.refl H))
    (Equiv.refl (Omitted e → H))).trans
      (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range e) (fun _ => H)).symm

@[simp]
theorem splitWords_apply_selected (e : K ↪ I) (x : K → H) (z : Omitted e → H)
    (k : K) : splitWords e (x, z) (e k) = x k := by
  change (if h : e k ∈ Set.range e then
    x ((Equiv.ofInjective e e.injective).symm ⟨e k, h⟩) else z ⟨e k, h⟩) = x k
  rw [dif_pos (Set.mem_range_self k)]
  exact congrArg x ((Equiv.ofInjective e e.injective).symm_apply_apply k)

@[simp]
theorem splitWords_apply_omitted (e : K ↪ I) (x : K → H) (z : Omitted e → H)
    (i : Omitted e) : splitWords e (x, z) i = z i := by
  change (if h : i.1 ∈ Set.range e then
    x ((Equiv.ofInjective e e.injective).symm ⟨i.1, h⟩) else z ⟨i.1, h⟩) = z i
  rw [dif_neg i.2]

@[simp]
theorem splitWords_apply_splitIndex (e : K ↪ I) (x : K → H) (z : Omitted e → H)
    (i : K ⊕ Omitted e) : splitWords e (x, z) (splitIndex e i) = Sum.elim x z i := by
  cases i <;> simp only [splitIndex_inl, splitIndex_inr, splitWords_apply_selected,
    splitWords_apply_omitted, Sum.elim_inl, Sum.elim_inr]

@[simp]
theorem splitWords_symm_apply (e : K ↪ I) (w : I → H) :
    (splitWords e).symm w = (fun k => w (e k), fun i => w i.1) := rfl

section CompositionCoordinates

variable {J : Type}

/-- Omitted coordinates at the two stages form the omitted coordinates of
the composite selection. -/
def omittedIndexMap (f : J ↪ K) (e : K ↪ I) :
    Omitted f ⊕ Omitted e → Omitted (f.trans e)
  | .inl k => ⟨e k, by
      rintro ⟨j, hj⟩
      exact k.2 ⟨j, e.injective hj⟩⟩
  | .inr i => ⟨i, by
      rintro ⟨j, hj⟩
      exact i.2 ⟨f j, hj⟩⟩

theorem omittedIndexMap_bijective (f : J ↪ K) (e : K ↪ I) :
    Function.Bijective (omittedIndexMap f e) := by
  constructor
  · intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        apply congrArg Sum.inl
        apply Subtype.ext
        exact e.injective (congrArg Subtype.val hab)
      | inr b =>
        exact (b.2 ⟨a.1, congrArg Subtype.val hab⟩).elim
    | inr a =>
      cases b with
      | inl b =>
        exact (a.2 ⟨b.1, (congrArg Subtype.val hab).symm⟩).elim
      | inr b =>
        have hval : a.1 = b.1 := congrArg (fun u : Omitted (f.trans e) => u.1) hab
        exact congrArg Sum.inr (Subtype.ext hval)
  · intro i
    by_cases hi : i.1 ∈ Set.range e
    · obtain ⟨k, hk⟩ := hi
      have hkf : k ∉ Set.range f := by
        rintro ⟨j, hj⟩
        apply i.2
        refine ⟨j, ?_⟩
        change e (f j) = i.1
        rw [hj, hk]
      exact ⟨.inl ⟨k, hkf⟩, Subtype.ext hk⟩
    · exact ⟨.inr ⟨i.1, hi⟩, rfl⟩

def omittedSplitIndex (f : J ↪ K) (e : K ↪ I) :
    Omitted f ⊕ Omitted e ≃ Omitted (f.trans e) :=
  Equiv.ofBijective (omittedIndexMap f e) (omittedIndexMap_bijective f e)

/-- Reassemble the omitted words of two successive selections. -/
def omittedSplitWords (f : J ↪ K) (e : K ↪ I) :
    ((Omitted f → H) × (Omitted e → H)) ≃ (Omitted (f.trans e) → H) :=
  (Equiv.sumArrowEquivProdArrow (Omitted f) (Omitted e) H).symm.trans
    ((omittedSplitIndex f e).arrowCongr (Equiv.refl H))

@[simp]
theorem omittedSplitWords_inl (f : J ↪ K) (e : K ↪ I)
    (x : Omitted f → H) (z : Omitted e → H) (k : Omitted f) :
    omittedSplitWords f e (x, z) (omittedSplitIndex f e (.inl k)) = x k := by
  change Sum.elim x z ((omittedSplitIndex f e).symm
    (omittedSplitIndex f e (.inl k))) = x k
  rw [Equiv.symm_apply_apply]
  rfl

@[simp]
theorem omittedSplitWords_inr (f : J ↪ K) (e : K ↪ I)
    (x : Omitted f → H) (z : Omitted e → H) (i : Omitted e) :
    omittedSplitWords f e (x, z) (omittedSplitIndex f e (.inr i)) = z i := by
  change Sum.elim x z ((omittedSplitIndex f e).symm
    (omittedSplitIndex f e (.inr i))) = z i
  rw [Equiv.symm_apply_apply]
  rfl

/-- Two-stage coordinate reassembly agrees with the composite selection. -/
theorem splitWords_comp (f : J ↪ K) (e : K ↪ I) (x : J → H)
    (z : Omitted f → H) (w : Omitted e → H) :
    splitWords e (splitWords f (x, z), w) =
      splitWords (f.trans e) (x, omittedSplitWords f e (z, w)) := by
  funext i
  obtain ⟨u, rfl⟩ := (splitIndex e).surjective i
  cases u with
  | inl k =>
    obtain ⟨v, rfl⟩ := (splitIndex f).surjective k
    cases v with
    | inl j =>
      simp only [splitIndex_inl, splitWords_apply_selected]
      exact (splitWords_apply_selected (f.trans e) x _ j).symm
    | inr k =>
      simp only [splitIndex_inl, splitIndex_inr, splitWords_apply_selected,
        splitWords_apply_omitted]
      change z k = splitWords (f.trans e) (x, omittedSplitWords f e (z, w))
        (omittedSplitIndex f e (.inl k)).1
      rw [splitWords_apply_omitted, omittedSplitWords_inl]
  | inr i =>
    simp only [splitIndex_inr, splitWords_apply_omitted]
    change w i = splitWords (f.trans e) (x, omittedSplitWords f e (z, w))
      (omittedSplitIndex f e (.inr i)).1
    rw [splitWords_apply_omitted, omittedSplitWords_inr]

end CompositionCoordinates

/-- Actual partial trace retaining an arbitrary injective coordinate list. -/
def coordinateMarginal [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype H] (e : K ↪ I)
    (ρ : Matrix (I → H) (I → H) ℂ) : Matrix (K → H) (K → H) ℂ :=
  ObservationPermutation.partialTrace
    (ρ.submatrix (splitWords e) (splitWords e))

theorem coordinateMarginal_entry [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype H] (e : K ↪ I)
    (ρ : Matrix (I → H) (I → H) ℂ) (x y : K → H) :
    coordinateMarginal e ρ x y =
      ∑ z : Omitted e → H, ρ (splitWords e (x, z)) (splitWords e (y, z)) := rfl

theorem coordinateMarginal_nonneg [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype H] (e : K ↪ I)
    (ρ : Matrix (I → H) (I → H) ℂ) (hρ : 0 ≤ ρ) : 0 ≤ coordinateMarginal e ρ :=
  RepetitionUniversal.partialTrace_nonneg _ (hρ.posSemidef.submatrix (splitWords e)).nonneg

theorem coordinateMarginal_trace [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype H] (e : K ↪ I)
    (ρ : Matrix (I → H) (I → H) ℂ) : (coordinateMarginal e ρ).trace = ρ.trace := by
  rw [coordinateMarginal, RepetitionUniversal.partialTrace_trace]
  exact Fintype.sum_equiv (splitWords e) _ _ (fun _ => rfl)

theorem coordinateMarginal_density [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype H] (e : K ↪ I)
    (ρ : Matrix (I → H) (I → H) ℂ) (hρ : ρ ∈ densitySet (I → H)) :
    coordinateMarginal e ρ ∈ densitySet (K → H) :=
  ⟨coordinateMarginal_nonneg e ρ hρ.1, (coordinateMarginal_trace e ρ).trans hρ.2⟩

/-- Actual partial traces compose along injective coordinate selections. -/
theorem coordinateMarginal_comp {J : Type}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J] [Fintype H]
    (f : J ↪ K) (e : K ↪ I) (ρ : Matrix (I → H) (I → H) ℂ) :
    coordinateMarginal f (coordinateMarginal e ρ) = coordinateMarginal (f.trans e) ρ := by
  ext x y
  simp only [coordinateMarginal_entry]
  calc
    _ = ∑ p : (Omitted f → H) × (Omitted e → H),
        ρ (splitWords e (splitWords f (x, p.1), p.2))
          (splitWords e (splitWords f (y, p.1), p.2)) :=
      (Fintype.sum_prod_type _).symm
    _ = _ := Fintype.sum_equiv (omittedSplitWords f e) _ _ (by
      intro p
      simp only [splitWords_comp])

theorem coordinateMarginal_sub [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype H] (e : K ↪ I)
    (ρ σ : Matrix (I → H) (I → H) ℂ) :
    coordinateMarginal e (ρ - σ) = coordinateMarginal e ρ - coordinateMarginal e σ := by
  ext x y
  simp only [coordinateMarginal_entry, Matrix.sub_apply, Finset.sum_sub_distrib]

theorem coordinateMarginal_sum {F : Type} [Fintype F]
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype H] (e : K ↪ I)
    (ρ : F → Matrix (I → H) (I → H) ℂ) :
    coordinateMarginal e (∑ f, ρ f) = ∑ f, coordinateMarginal e (ρ f) := by
  ext x y
  simp only [coordinateMarginal_entry, Matrix.sum_apply]
  exact Finset.sum_comm

theorem coordinateMarginal_real_smul [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype H] (e : K ↪ I)
    (c : ℝ) (ρ : Matrix (I → H) (I → H) ℂ) :
    coordinateMarginal e (c • ρ) = c • coordinateMarginal e ρ := by
  ext x y
  simp only [coordinateMarginal_entry, Matrix.smul_apply, Finset.smul_sum]

/-- Marginal of a literal tensor product, including the trace factors from
every omitted coordinate. No normalization is assumed here. -/
theorem coordinateMarginal_productMatrix [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype H] (e : K ↪ I)
    (σ : I → Matrix H H ℂ) :
    coordinateMarginal e (RepetitionPolar.productMatrix σ) =
      (∏ i : Omitted e, (σ i).trace) •
        RepetitionPolar.productMatrix (fun k => σ (e k)) := by
  ext x y
  rw [coordinateMarginal_entry]
  have hentry (z : Omitted e → H) :
      RepetitionPolar.productMatrix σ (splitWords e (x, z)) (splitWords e (y, z)) =
        RepetitionPolar.productMatrix (fun k => σ (e k)) x y *
          ∏ i : Omitted e, σ i (z i) (z i) := by
    calc
      _ = ∏ u : K ⊕ Omitted e,
          σ (splitIndex e u) (splitWords e (x, z) (splitIndex e u))
            (splitWords e (y, z) (splitIndex e u)) :=
        (Fintype.prod_equiv (splitIndex e) _ _ (fun _ => rfl)).symm
      _ = _ := by
        rw [Fintype.prod_sum_type]
        simp only [splitIndex_inl, splitIndex_inr, splitWords_apply_selected,
          splitWords_apply_omitted, RepetitionPolar.productMatrix]
  simp_rw [hentry]
  have hsum : (∑ z : Omitted e → H, ∏ i : Omitted e, σ i (z i) (z i)) =
      ∏ i : Omitted e, (σ i).trace :=
    (Fintype.prod_sum (fun (i : Omitted e) (h : H) => σ i h h)).symm
  rw [← Finset.mul_sum, hsum]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, mul_comm]

/-- A normalized tensor power retains the same one-site matrix at every
selected coordinate, with the selected order recorded by the embedding. -/
theorem coordinateMarginal_tensorPower [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype H] (e : K ↪ I)
    (σ : Matrix H H ℂ) (hσ : σ.trace = 1) :
    coordinateMarginal e (ObservationTensorInvariant.tensorPower (I := I) σ) =
      ObservationTensorInvariant.tensorPower (I := K) σ := by
  change coordinateMarginal e (RepetitionPolar.productMatrix (fun _ : I => σ)) =
    RepetitionPolar.productMatrix (fun _ : K => σ)
  have h := coordinateMarginal_productMatrix e (fun _ => σ)
  simpa only [hσ, Finset.prod_const_one, one_smul] using h

/-- The retained sites are listed in increasing original order. -/
def orderedMarginal [Fintype H] {n k : ℕ} (e : Fin k ↪o Fin n)
    (ρ : Matrix (Fin n → H) (Fin n → H) ℂ) :
    Matrix (Fin k → H) (Fin k → H) ℂ :=
  coordinateMarginal e.toEmbedding ρ

theorem orderedMarginal_density [Fintype H] {n k : ℕ} (e : Fin k ↪o Fin n)
    (ρ : Matrix (Fin n → H) (Fin n → H) ℂ) (hρ : ρ ∈ densitySet (Fin n → H)) :
    orderedMarginal e ρ ∈ densitySet (Fin k → H) :=
  coordinateMarginal_density e.toEmbedding ρ hρ

theorem orderedMarginal_comp [Fintype H] {n M r : ℕ}
    (f : Fin r ↪o Fin M) (e : Fin M ↪o Fin n)
    (ρ : Matrix (Fin n → H) (Fin n → H) ℂ) :
    orderedMarginal f (orderedMarginal e ρ) = orderedMarginal (f.trans e) ρ :=
  coordinateMarginal_comp f.toEmbedding e.toEmbedding ρ

/-- The finite set underlying an increasing list. -/
def orderedSet {n k : ℕ} (e : Fin k ↪o Fin n) : Finset (Fin n) :=
  Finset.univ.map e.toEmbedding

@[simp]
theorem orderedSet_card {n k : ℕ} (e : Fin k ↪o Fin n) : (orderedSet e).card = k := by
  simp only [orderedSet, Finset.card_map, Finset.card_univ, Fintype.card_fin]

@[simp]
theorem orderedSet_orderEmb {n k : ℕ} (e : Fin k ↪o Fin n) :
    (orderedSet e).orderEmbOfFin (orderedSet_card e) = e := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem orderedSet_trans_subset_range {n k M : ℕ}
    (f : Fin k ↪o Fin M) (e : Fin M ↪o Fin n) :
    (↑(orderedSet (f.trans e)) : Set (Fin n)) ⊆ Set.range e := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact ⟨f j, rfl⟩

/-- Color a subset by the actual marginal in increasing original order.
Only subsets of the indicated arity affect the Ramsey conclusion. -/
def marginalColor [Fintype H] {n r q : ℕ}
    (cell : Matrix (Fin r → H) (Fin r → H) ℂ → Fin (q + 1))
    (ρ : Matrix (Fin n → H) (Fin n → H) ℂ) (t : Finset (Fin n)) : Fin (q + 1) :=
  if ht : t.card = r then cell (orderedMarginal (t.orderEmbOfFin ht) ρ) else 0

@[simp]
theorem marginalColor_orderedSet [Fintype H] {n r q : ℕ}
    (cell : Matrix (Fin r → H) (Fin r → H) ℂ → Fin (q + 1))
    (ρ : Matrix (Fin n → H) (Fin n → H) ℂ) (e : Fin r ↪o Fin n) :
    marginalColor cell ρ (orderedSet e) = cell (orderedMarginal e ρ) := by
  rw [marginalColor, dif_pos (orderedSet_card e), orderedSet_orderEmb]

section Laboratories

variable {L : Type} [Fintype L] {V : L → Type} [∀ l, Fintype (V l)]

omit [Fintype L] in
/-- Homogeneity of the finite laboratory color tuple gives pairwise trace-norm
closeness of all actual ordered marginals at the selected positions. -/
theorem homogeneous_marginal_diameter {n r M : ℕ} (ε : ℝ)
    (q : L → ℕ)
    (cell : ∀ l, Matrix (Fin r → V l) (Fin r → V l) ℂ → Fin (q l + 1))
    (hcell : ∀ l, ∀ A ∈ densitySet (Fin r → V l), ∀ B ∈ densitySet (Fin r → V l),
      cell l A = cell l B → traceNorm (A - B) < ε)
    (ρ : ∀ l, Matrix (Fin n → V l) (Fin n → V l) ℂ)
    (hρ : ∀ l, ρ l ∈ densitySet (Fin n → V l))
    (e : Fin M ↪o Fin n) (color : ∀ l, Fin (q l + 1))
    (hhom : SetHomogeneous r (fun t l => marginalColor (cell l) (ρ l) t)
      (Set.range e) color) :
    ∀ l (f g : Fin r ↪o Fin M),
      traceNorm (orderedMarginal (f.trans e) (ρ l) -
        orderedMarginal (g.trans e) (ρ l)) < ε := by
  intro l f g
  apply hcell l _ (orderedMarginal_density _ _ (hρ l))
    _ (orderedMarginal_density _ _ (hρ l))
  have hf := hhom (orderedSet (f.trans e))
    (orderedSet_trans_subset_range f e) (orderedSet_card _)
  have hg := hhom (orderedSet (g.trans e))
    (orderedSet_trans_subset_range g e) (orderedSet_card _)
  simpa only [marginalColor_orderedSet] using congrFun (hf.trans hg.symm) l

/-- Uniform common ordered selection for a finite dependent list of laboratories.
All `r`-site marginals are pairwise close, and independently all two-site
marginals are pairwise close, in the literal trace norm. The threshold is chosen
before the number of input sites and every input density matrix. -/
theorem uniform_ordered_marginal_homogeneity (r M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ ρ : ∀ l, Matrix (Fin n → V l) (Fin n → V l) ℂ,
        (∀ l, ρ l ∈ densitySet (Fin n → V l)) →
        ∃ e : Fin M ↪o Fin n,
          (∀ l (f g : Fin r ↪o Fin M),
            traceNorm (orderedMarginal (f.trans e) (ρ l) -
              orderedMarginal (g.trans e) (ρ l)) < ε) ∧
          (∀ l (f g : Fin 2 ↪o Fin M),
            traceNorm (orderedMarginal (f.trans e) (ρ l) -
              orderedMarginal (g.trans e) (ρ l)) < ε) := by
  have hcr (l : L) := finite_density_coloring (H := Fin r → V l) ε hε
  have hc₂ (l : L) := finite_density_coloring (H := Fin 2 → V l) ε hε
  choose qr cr hcr using hcr
  choose q₂ c₂ hc₂ using hc₂
  obtain ⟨N, hN⟩ := finite_homogeneous_two_ordered
    (κ := ∀ l, Fin (qr l + 1)) (τ := ∀ l, Fin (q₂ l + 1)) r 2 M
  refine ⟨N, ?_⟩
  intro n hn ρ hρ
  obtain ⟨e, a, b, ha, hb⟩ := hN n hn
    (fun t l => marginalColor (cr l) (ρ l) t)
    (fun t l => marginalColor (c₂ l) (ρ l) t)
  exact ⟨e, homogeneous_marginal_diameter ε qr cr hcr ρ hρ e a ha,
    homogeneous_marginal_diameter ε q₂ c₂ hc₂ ρ hρ e b hb⟩

/-- The same selection stated directly on the selected `M`-site states.
Exact composition of partial traces identifies their submarginals with the
original ordered submarginals. -/
theorem uniform_selected_state_homogeneity (r M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ ρ : ∀ l, Matrix (Fin n → V l) (Fin n → V l) ℂ,
        (∀ l, ρ l ∈ densitySet (Fin n → V l)) →
        ∃ e : Fin M ↪o Fin n,
          (∀ l, orderedMarginal e (ρ l) ∈ densitySet (Fin M → V l)) ∧
          (∀ l (f g : Fin r ↪o Fin M),
            traceNorm (orderedMarginal f (orderedMarginal e (ρ l)) -
              orderedMarginal g (orderedMarginal e (ρ l))) < ε) ∧
          (∀ l (f g : Fin 2 ↪o Fin M),
            traceNorm (orderedMarginal f (orderedMarginal e (ρ l)) -
              orderedMarginal g (orderedMarginal e (ρ l))) < ε) := by
  obtain ⟨N, hN⟩ := uniform_ordered_marginal_homogeneity (V := V) r M ε hε
  refine ⟨N, ?_⟩
  intro n hn ρ hρ
  obtain ⟨e, hr, h₂⟩ := hN n hn ρ hρ
  refine ⟨e, fun l => orderedMarginal_density e (ρ l) (hρ l), ?_, ?_⟩
  · simpa only [orderedMarginal_comp] using hr
  · simpa only [orderedMarginal_comp] using h₂

end Laboratories

#print axioms coordinateMarginal_density
#print axioms coordinateMarginal_comp
#print axioms coordinateMarginal_tensorPower
#print axioms uniform_ordered_marginal_homogeneity
#print axioms uniform_selected_state_homogeneity

end Extensions.RepetitionSelection
