import Extensions.RepetitionFiniteAssembly
import Extensions.RepetitionTensorPower

/-!
# Actual selected blocks and the canonical contraction identities

This module transports arbitrary disjoint selected coordinate lists to two
explicit blocks and their actual complement. The transport is by literal
basis equivalences and leaves every purification and local test explicit.
-/

noncomputable section

namespace Extensions.RepetitionBlockContraction

open Matrix Finset RepetitionSelection RepetitionInsertion
open RepetitionPolar RepetitionPrefactor RepetitionTensorPower RepetitionContraction
open RepetitionFiniteAssembly RepetitionCovariance RepetitionUniversal RepetitionMarginal
open scoped Classical MatrixOrder ComplexOrder Kronecker

section Coordinates

variable {I K E : Type}

def secondComplement (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b) : K ↪ Omitted e where
  toFun k := ⟨f k, by rintro ⟨a, ha⟩; exact hd a k ha⟩
  inj' a b h := f.injective (congrArg Subtype.val h)

abbrev Remainder (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b) :=
  Omitted (secondComplement e f hd)

def mergeWords (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b) :
    ((K → E) × (K → E) × (Remainder e f hd → E)) ≃ (I → E) :=
  (Equiv.prodCongr (Equiv.refl (K → E))
    (splitWords (secondComplement e f hd))).trans (splitWords e)

@[simp]
theorem mergeWords_first (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (x : K → E) (y : K → E) (z : Remainder e f hd → E) (k : K) :
    mergeWords e f hd (x, y, z) (e k) = x k := by
  change splitWords e (x, splitWords (secondComplement e f hd) (y, z)) (e k) = x k
  exact splitWords_apply_selected e x _ k

@[simp]
theorem mergeWords_omitted_first (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (x : K → E) (y : K → E) (z : Remainder e f hd → E) (i : Omitted e) :
    mergeWords e f hd (x, y, z) i.val =
      splitWords (secondComplement e f hd) (y, z) i := by
  change splitWords e (x, splitWords (secondComplement e f hd) (y, z)) i.val = _
  exact splitWords_apply_omitted e x _ i

@[simp]
theorem mergeWords_second (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (x : K → E) (y : K → E) (z : Remainder e f hd → E) (k : K) :
    mergeWords e f hd (x, y, z) (f k) = y k := by
  change mergeWords e f hd (x, y, z) (secondComplement e f hd k).val = y k
  rw [mergeWords_omitted_first]
  exact splitWords_apply_selected (secondComplement e f hd) y z k

@[simp]
theorem mergeWords_remainder (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (x : K → E) (y : K → E) (z : Remainder e f hd → E) (c : Remainder e f hd) :
    mergeWords e f hd (x, y, z) c.val.val = z c := by
  rw [mergeWords_omitted_first]
  exact splitWords_apply_omitted (secondComplement e f hd) y z c

theorem remainder_not_second (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (c : Remainder e f hd) : c.val.val ∉ Set.range f := by
  rintro ⟨k, hk⟩
  apply c.property
  exact ⟨k, Subtype.ext hk⟩

def complementSecondMap (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b) :
    K ⊕ Remainder e f hd → Omitted f
  | .inl k => ⟨e k, by rintro ⟨a, ha⟩; exact hd k a ha.symm⟩
  | .inr c => ⟨c.val.val, remainder_not_second e f hd c⟩

theorem complementSecondMap_bijective (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b) :
    Function.Bijective (complementSecondMap e f hd) := by
  constructor
  · intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (e.injective (congrArg Subtype.val hab))
      | inr b =>
        exact False.elim (b.val.property ⟨a, congrArg Subtype.val hab⟩)
    | inr a =>
      cases b with
      | inl b =>
        exact False.elim (a.val.property ⟨b, (congrArg Subtype.val hab).symm⟩)
      | inr b =>
        have hval : a.val.val = b.val.val := congrArg (fun z : Omitted f => z.val) hab
        have ha : a.val = b.val := Subtype.ext hval
        exact congrArg Sum.inr (Subtype.ext ha)
  · intro i
    by_cases hi : i.val ∈ Set.range e
    · obtain ⟨k, hk⟩ := hi
      exact ⟨.inl k, Subtype.ext hk⟩
    · let c : Omitted e := ⟨i.val, hi⟩
      have hc : c ∉ Set.range (secondComplement e f hd) := by
        rintro ⟨k, hk⟩
        exact i.property ⟨k, congrArg Subtype.val hk⟩
      exact ⟨.inr ⟨c, hc⟩, rfl⟩

def complementSecondEquiv (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b) :
    K ⊕ Remainder e f hd ≃ Omitted f :=
  Equiv.ofBijective (complementSecondMap e f hd) (complementSecondMap_bijective e f hd)

theorem mergeWords_map {F : Type} (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (g : E → F) (x y : K → E) (z : Remainder e f hd → E) :
    (fun i => g (mergeWords e f hd (x, y, z) i)) =
      mergeWords e f hd ((fun k => g (x k)), (fun k => g (y k)), (fun c => g (z c))) := by
  funext i
  obtain ⟨a, rfl⟩ := (splitIndex e).surjective i
  cases a with
  | inl k => simp only [splitIndex_inl, mergeWords_first]
  | inr i =>
    obtain ⟨a, rfl⟩ := (splitIndex (secondComplement e f hd)).surjective i
    cases a with
    | inl k =>
      change g (mergeWords e f hd (x, y, z) (f k)) =
        mergeWords e f hd ((fun k => g (x k)), (fun k => g (y k)), (fun c => g (z c))) (f k)
      simp only [mergeWords_second]
    | inr c =>
      change g (mergeWords e f hd (x, y, z) c.val.val) =
        mergeWords e f hd ((fun k => g (x k)), (fun k => g (y k)), (fun c => g (z c))) c.val.val
      simp only [mergeWords_remainder]

variable [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] [DecidableEq E]

/-- The literal local test in the selected-first, selected-second,
common-complement coordinate order. -/
def selectedTest (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (X : Matrix (I → E) (I → E) ℂ) :
    Matrix (Physical (K → E) (Remainder e f hd → E))
      (Physical (K → E) (Remainder e f hd → E)) ℂ :=
  X.submatrix (mergeWords e f hd) (mergeWords e f hd)

omit [DecidableEq E] in
theorem selectedTest_hsSq [Fintype E] (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (X : Matrix (I → E) (I → E) ℂ) : hsSq (selectedTest e f hd X) = hsSq X :=
  hsSq_submatrix_equiv (mergeWords e f hd) X

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] [DecidableEq E] in
theorem selectedTest_nonneg (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (X : Matrix (I → E) (I → E) ℂ) (hX : 0 ≤ X) : 0 ≤ selectedTest e f hd X :=
  (hX.posSemidef.submatrix _).nonneg

omit [DecidableEq K] [DecidableEq E] in
theorem remaining_card (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b) :
    Fintype.card (K ⊕ Remainder e f hd) = Fintype.card I - Fintype.card K := by
  have h₁ := Fintype.card_congr (splitIndex e)
  have h₂ := Fintype.card_congr (splitIndex (secondComplement e f hd))
  simp only [Fintype.card_sum, Remainder] at h₁ h₂ ⊢
  omega

omit [DecidableEq K] in
theorem insertion_first_merge (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (τ : E → ℂ) (x y : K → E) (z : Remainder e f hd → E) (w : K → E) :
    insertion e τ (mergeWords e f hd (x, y, z)) w =
      if x = w then (∏ k, τ (y k)) * ∏ c, τ (z c) else 0 := by
  have hsel : (fun k => mergeWords e f hd (x, y, z) (e k)) = x := by
    funext k
    exact mergeWords_first e f hd x y z k
  have hprod : (∏ i : Omitted e, τ (mergeWords e f hd (x, y, z) i.val)) =
      (∏ k, τ (y k)) * ∏ c, τ (z c) := by
    simp only [mergeWords_omitted_first]
    have h := tensorVector_split (secondComplement e f hd) τ
      (splitWords (secondComplement e f hd) (y, z))
    simpa only [RepetitionSymmetric.tensorVector, splitWords_apply_selected,
      splitWords_apply_omitted] using h
  simp only [insertion, hsel, hprod]

omit [DecidableEq K] in
theorem insertion_second_merge (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (τ : E → ℂ) (x y : K → E) (z : Remainder e f hd → E) (w : K → E) :
    insertion f τ (mergeWords e f hd (x, y, z)) w =
      if y = w then (∏ k, τ (x k)) * ∏ c, τ (z c) else 0 := by
  have hsel : (fun k => mergeWords e f hd (x, y, z) (f k)) = y := by
    funext k
    exact mergeWords_second e f hd x y z k
  have hprod : (∏ i : Omitted f, τ (mergeWords e f hd (x, y, z) i.val)) =
      (∏ k, τ (x k)) * ∏ c, τ (z c) := by
    calc
      _ = ∏ a : K ⊕ Remainder e f hd,
          τ (mergeWords e f hd (x, y, z) (complementSecondEquiv e f hd a).val) :=
        ((complementSecondEquiv e f hd).prod_comp _).symm
      _ = _ := by
        rw [Fintype.prod_sum_type]
        simp only [complementSecondEquiv, Equiv.ofBijective_apply, complementSecondMap,
          mergeWords_first, mergeWords_remainder]
  simp only [insertion, hsel, hprod]

end Coordinates

section PhysicalCoordinates

variable {L I K R C : Type} {H : L → Type}

def blockPairEquiv : (K → (∀ l, H l) × R) ≃ ((∀ l, K → H l) × (K → R)) where
  toFun x := (fun l k => (x k).1 l, fun k => (x k).2)
  invFun x k := (fun l => x.1 l k, x.2 k)
  left_inv _ := rfl
  right_inv _ := rfl

def tripleRegroup : Physical (∀ l, K → H l) (∀ l, C → H l) ≃
    (∀ l, Physical (K → H l) (C → H l)) where
  toFun x l := (x.1 l, x.2.1 l, x.2.2 l)
  invFun x := (fun l => (x l).1, fun l => (x l).2.1, fun l => (x l).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def threePairEquiv :
    ((K → (∀ l, H l) × R) × (K → (∀ l, H l) × R) × (C → (∀ l, H l) × R)) ≃
      (Physical (∀ l, K → H l) (∀ l, C → H l) × Auxiliary (K → R) (C → R)) where
  toFun x := ((fun l k => (x.1 k).1 l, fun l k => (x.2.1 k).1 l,
      fun l c => (x.2.2 c).1 l),
    (fun k => (x.1 k).2, fun k => (x.2.1 k).2, fun c => (x.2.2 c).2))
  invFun x := (fun k => (fun l => x.1.1 l k, x.2.1 k),
    fun k => (fun l => x.1.2.1 l k, x.2.2.1 k),
    fun c => (fun l => x.1.2.2 l c, x.2.2.2 c))
  left_inv _ := rfl
  right_inv _ := rfl

def physicalMerge (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b) :
    Physical (∀ l, K → H l) (∀ l, Remainder e f hd → H l) ≃ (∀ l, I → H l) :=
  tripleRegroup.trans (Equiv.piCongrRight (fun _ => mergeWords e f hd))

def fullBasisEquiv (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b) :
    (I → (∀ l, H l) × R) ≃
      (Physical (∀ l, K → H l) (∀ l, Remainder e f hd → H l) ×
        Auxiliary (K → R) (Remainder e f hd → R)) :=
  (mergeWords e f hd).symm.trans threePairEquiv

theorem fullBasis_symm_split (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (p : Physical (∀ l, K → H l) (∀ l, Remainder e f hd → H l) ×
      Auxiliary (K → R) (Remainder e f hd → R)) :
    blockPairEquiv ((fullBasisEquiv e f hd).symm p) =
      (physicalMerge e f hd p.1, mergeWords e f hd p.2) := by
  apply Prod.ext
  · funext l i
    exact congrFun (mergeWords_map e f hd (fun v : (∀ l, H l) × R => v.1 l)
      (fun k => (fun l => p.1.1 l k, p.2.1 k))
      (fun k => (fun l => p.1.2.1 l k, p.2.2.1 k))
      (fun c => (fun l => p.1.2.2 l c, p.2.2.2 c))) i
  · funext i
    exact congrFun (mergeWords_map e f hd (fun v : (∀ l, H l) × R => v.2)
      (fun k => (fun l => p.1.1 l k, p.2.1 k))
      (fun k => (fun l => p.1.2.1 l k, p.2.2.1 k))
      (fun c => (fun l => p.1.2.2 l c, p.2.2.2 c))) i

end PhysicalCoordinates

section PhysicalMatrices

variable {L I K R : Type} [Fintype L] [DecidableEq L]
  [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype R] [DecidableEq R]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

omit [Fintype L] [DecidableEq L] [DecidableEq K] [Fintype R]
  [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)] in
theorem pairedLift_eq_blockPair (M : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ) :
    pairedLift (R := R) M = ((M ⊗ₖ (1 : Matrix (K → R) (K → R) ℂ))).submatrix
      blockPairEquiv blockPairEquiv := by
  ext x y
  change (1 : Matrix (K → R) (K → R) ℂ) (fun k => (x k).2) (fun k => (y k).2) *
      M (fun l k => (x k).1 l) (fun l k => (y k).1 l) =
    M (fun l k => (x k).1 l) (fun l k => (y k).1 l) *
      (1 : Matrix (K → R) (K → R) ℂ) (fun k => (x k).2) (fun k => (y k).2)
  exact mul_comm _ _

omit [Fintype L] [DecidableEq L] [DecidableEq K] [Fintype R]
  [DecidableEq I] [Fintype K] [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)] in
theorem pairedLift_split (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    [decAux : DecidableEq (Auxiliary (K → R) (Remainder e f hd → R))]
    (M : Matrix (∀ l, I → H l) (∀ l, I → H l) ℂ) :
    pairedLift (R := R) M =
      ((M.submatrix (physicalMerge e f hd) (physicalMerge e f hd)) ⊗ₖ
        (1 : Matrix (Auxiliary (K → R) (Remainder e f hd → R))
          (Auxiliary (K → R) (Remainder e f hd → R)) ℂ)).submatrix
        (fullBasisEquiv e f hd) (fullBasisEquiv e f hd) := by
  have hinv : (pairedLift (R := R) M).submatrix
      (fullBasisEquiv e f hd).symm (fullBasisEquiv e f hd).symm =
        (M.submatrix (physicalMerge e f hd) (physicalMerge e f hd)) ⊗ₖ
          (1 : Matrix (Auxiliary (K → R) (Remainder e f hd → R))
            (Auxiliary (K → R) (Remainder e f hd → R)) ℂ) := by
    rw [pairedLift_eq_blockPair]
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, fullBasis_symm_split,
      Matrix.one_apply, Equiv.apply_eq_iff_eq]
  ext x y
  have h := congrArg (fun N => N (fullBasisEquiv e f hd x) (fullBasisEquiv e f hd y)) hinv
  simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using h

omit [DecidableEq L] [DecidableEq K] [Fintype R] [∀ l, Fintype (H l)] in
theorem insertion_first_split (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (T : Matrix (∀ l, H l) R ℂ) :
    insertion e (fun p : (∀ l, H l) × R => T p.1 p.2) =
      (insertLeft (copiesPurification (K := K) T)
        (copiesPurification (K := Remainder e f hd) T)).submatrix
          (fullBasisEquiv e f hd) blockPairEquiv := by
  have hinv : (insertion e (fun p : (∀ l, H l) × R => T p.1 p.2)).submatrix
      (fullBasisEquiv e f hd).symm blockPairEquiv.symm =
      insertLeft (copiesPurification (K := K) T)
        (copiesPurification (K := Remainder e f hd) T) := by
    ext p z
    rcases z with ⟨z, r⟩
    change insertion e (fun p : (∀ l, H l) × R => T p.1 p.2)
      (mergeWords e f hd
        ((fun k => (fun l => p.1.1 l k, p.2.1 k)),
         (fun k => (fun l => p.1.2.1 l k, p.2.2.1 k)),
         (fun c => (fun l => p.1.2.2 l c, p.2.2.2 c))))
      (blockPairEquiv.symm (z, r)) = _
    refine (insertion_first_merge e f hd (fun p : (∀ l, H l) × R => T p.1 p.2)
      (fun k => (fun l => p.1.1 l k, p.2.1 k))
      (fun k => (fun l => p.1.2.1 l k, p.2.2.1 k))
      (fun c => (fun l => p.1.2.2 l c, p.2.2.2 c)) (blockPairEquiv.symm (z, r))).trans ?_
    change (if blockPairEquiv.symm (p.1.1, p.2.1) =
        blockPairEquiv.symm (z, r) then
        copiesPurification T p.1.2.1 p.2.2.1 * copiesPurification T p.1.2.2 p.2.2.2 else 0) = _
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, insertLeft]
  ext x y
  have h := congrArg (fun N => N (fullBasisEquiv e f hd x) (blockPairEquiv y)) hinv
  simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using h

omit [DecidableEq L] [DecidableEq K] [Fintype R] [∀ l, Fintype (H l)] in
theorem insertion_second_split (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (T : Matrix (∀ l, H l) R ℂ) :
    insertion f (fun p : (∀ l, H l) × R => T p.1 p.2) =
      (insertRight (copiesPurification (K := K) T)
        (copiesPurification (K := Remainder e f hd) T)).submatrix
          (fullBasisEquiv e f hd) blockPairEquiv := by
  have hinv : (insertion f (fun p : (∀ l, H l) × R => T p.1 p.2)).submatrix
      (fullBasisEquiv e f hd).symm blockPairEquiv.symm =
      insertRight (copiesPurification (K := K) T)
        (copiesPurification (K := Remainder e f hd) T) := by
    ext p z
    rcases z with ⟨z, r⟩
    change insertion f (fun p : (∀ l, H l) × R => T p.1 p.2)
      (mergeWords e f hd
        ((fun k => (fun l => p.1.1 l k, p.2.1 k)),
         (fun k => (fun l => p.1.2.1 l k, p.2.2.1 k)),
         (fun c => (fun l => p.1.2.2 l c, p.2.2.2 c))))
      (blockPairEquiv.symm (z, r)) = _
    refine (insertion_second_merge e f hd (fun p : (∀ l, H l) × R => T p.1 p.2)
      (fun k => (fun l => p.1.1 l k, p.2.1 k))
      (fun k => (fun l => p.1.2.1 l k, p.2.2.1 k))
      (fun c => (fun l => p.1.2.2 l c, p.2.2.2 c)) (blockPairEquiv.symm (z, r))).trans ?_
    change (if blockPairEquiv.symm (p.1.2.1, p.2.2.1) =
        blockPairEquiv.symm (z, r) then
        copiesPurification T p.1.1 p.2.1 * copiesPurification T p.1.2.2 p.2.2.2 else 0) = _
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, insertRight]
  ext x y
  have h := congrArg (fun N => N (fullBasisEquiv e f hd x) (blockPairEquiv y)) hinv
  simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using h

/-- Exact transport of the arbitrary-coordinate disjoint Gram entry to the
canonical contraction identity, with the actual copied purification. -/
theorem insertion_disjoint_trace (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (T : Matrix (∀ l, H l) R ℂ)
    (J : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ)
    (M : Matrix (∀ l, I → H l) (∀ l, I → H l) ℂ) :
    (pairedLift (R := R) J *
      (insertion e (fun p : (∀ l, H l) × R => T p.1 p.2))ᴴ *
      pairedLift (R := R) M *
      insertion f (fun p : (∀ l, H l) × R => T p.1 p.2)).trace =
    ((copies (K := K) (T * Tᴴ) ⊗ₖ copies (K := Remainder e f hd) (T * Tᴴ)) *
      RepetitionContraction.contract J
        (M.submatrix (physicalMerge e f hd) (physicalMerge e f hd))).trace := by
  rw [pairedLift_eq_blockPair J, insertion_first_split e f hd T,
    insertion_second_split e f hd T, pairedLift_split e f hd (decAux := @instDecidableEqProd (K → R) ((K → R) × (Remainder e f hd → R)) inferInstance
      (@instDecidableEqProd (K → R) (Remainder e f hd → R) inferInstance inferInstance)) M,
    Matrix.conjTranspose_submatrix]
  simp only [Matrix.submatrix_mul_equiv, trace_submatrix_equiv]
  have h := disjoint_gram_trace (copiesPurification (K := K) T)
      (copiesPurification (K := Remainder e f hd) T) J
      (M.submatrix (physicalMerge e f hd) (physicalMerge e f hd))
  rw [copiesPurification_gram (K := K) T,
    copiesPurification_gram (K := Remainder e f hd) T] at h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at h
  exact h

/-- The diagonal Gram transport retains the exact purifier dimension factor. -/
theorem insertion_diagonal_trace (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (T : Matrix (∀ l, H l) R ℂ)
    (J : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ)
    (M : Matrix (∀ l, I → H l) (∀ l, I → H l) ℂ) :
    (pairedLift (R := R) J *
      (insertion e (fun p : (∀ l, H l) × R => T p.1 p.2))ᴴ *
      pairedLift (R := R) M *
      insertion e (fun p : (∀ l, H l) × R => T p.1 p.2)).trace =
    (Fintype.card (K → R) : ℂ) *
      ((copies (K := K) (T * Tᴴ) ⊗ₖ copies (K := Remainder e f hd) (T * Tᴴ)) *
        diagonalContract J
          (M.submatrix (physicalMerge e f hd) (physicalMerge e f hd))).trace := by
  rw [pairedLift_eq_blockPair J, pairedLift_split e f hd (decAux := @instDecidableEqProd (K → R) ((K → R) × (Remainder e f hd → R)) inferInstance
      (@instDecidableEqProd (K → R) (Remainder e f hd → R) inferInstance inferInstance)) M]
  simp only [insertion_first_split e f hd T, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, trace_submatrix_equiv]
  have h := diagonal_gram_trace (copiesPurification (K := K) T)
      (copiesPurification (K := Remainder e f hd) T) J
      (M.submatrix (physicalMerge e f hd) (physicalMerge e f hd))
  rw [copiesPurification_gram (K := K) T,
    copiesPurification_gram (K := Remainder e f hd) T] at h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at h
  exact h

/-- The remaining physical operator is the actual tensor of the uncontracted
block and the common complement, still grouped by laboratory. -/
def residualOperator (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    Matrix (∀ l, (K → H l) × (Remainder e f hd → H l))
      (∀ l, (K → H l) × (Remainder e f hd → H l)) ℂ :=
  localTensor (copies (K := K) Ω) (copies (K := Remainder e f hd) Ω)

theorem residualOperator_nonneg (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω) :
    0 ≤ residualOperator e f hd Ω :=
  localTensor_nonneg _ _ (copies_nonneg Ω hΩ) (copies_nonneg Ω hΩ)

omit [∀ l, DecidableEq (H l)] in
theorem residualOperator_norm (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    positiveLocalNorm (residualOperator e f hd Ω) =
      powerNorm Ω (Fintype.card I - Fintype.card K) := by
  calc
    positiveLocalNorm (residualOperator e f hd Ω) =
        positiveLocalNorm (copies (K := K ⊕ Remainder e f hd) Ω) := by
      rw [copies_sum, positiveLocalNorm_reindex]
      rfl
    _ = powerNorm Ω (Fintype.card (K ⊕ Remainder e f hd)) := copies_norm_eq_powerNorm Ω
    _ = _ := by rw [remaining_card]

omit [Fintype I] [DecidableEq I] [∀ l, DecidableEq (H l)] in
theorem contract_selected_pi (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (J : ∀ l, Matrix (K → H l) (K → H l) ℂ)
    (X : ∀ l, Matrix (I → H l) (I → H l) ℂ) :
    (RepetitionContraction.contract (productMatrix J)
      ((productMatrix X).submatrix (physicalMerge e f hd) (physicalMerge e f hd))).submatrix
        pairEquiv pairEquiv =
      productMatrix (fun l => RepetitionContraction.contract (J l) (selectedTest e f hd (X l))) := by
  ext p q
  exact contract_pi J (fun l => selectedTest e f hd (X l)) (pairEquiv p) (pairEquiv q)

omit [Fintype I] [DecidableEq I] [∀ l, DecidableEq (H l)] in
theorem diagonalContract_selected_pi (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (J : ∀ l, Matrix (K → H l) (K → H l) ℂ)
    (X : ∀ l, Matrix (I → H l) (I → H l) ℂ) :
    (diagonalContract (productMatrix J)
      ((productMatrix X).submatrix (physicalMerge e f hd) (physicalMerge e f hd))).submatrix
        pairEquiv pairEquiv =
      productMatrix (fun l => diagonalContract (J l) (selectedTest e f hd (X l))) := by
  ext p q
  exact diagonalContract_pi J (fun l => selectedTest e f hd (X l)) (pairEquiv p) (pairEquiv q)

omit [∀ l, DecidableEq (H l)] in
theorem trace_contract_selected (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (J : ∀ l, Matrix (K → H l) (K → H l) ℂ)
    (X : ∀ l, Matrix (I → H l) (I → H l) ℂ) :
    ((copies (K := K) Ω ⊗ₖ copies (K := Remainder e f hd) Ω) *
      RepetitionContraction.contract (productMatrix J)
        ((productMatrix X).submatrix (physicalMerge e f hd) (physicalMerge e f hd))).trace =
    (residualOperator e f hd Ω *
      productMatrix (fun l => RepetitionContraction.contract (J l) (selectedTest e f hd (X l)))).trace := by
  rw [← trace_submatrix_equiv
    (pairEquiv (H := fun l => K → H l) (G := fun l => Remainder e f hd → H l)),
    ← Matrix.submatrix_mul_equiv _ _ _
      (pairEquiv (H := fun l => K → H l) (G := fun l => Remainder e f hd → H l)) _,
    contract_selected_pi]
  rfl

omit [∀ l, DecidableEq (H l)] in
theorem trace_diagonalContract_selected (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (J : ∀ l, Matrix (K → H l) (K → H l) ℂ)
    (X : ∀ l, Matrix (I → H l) (I → H l) ℂ) :
    ((copies (K := K) Ω ⊗ₖ copies (K := Remainder e f hd) Ω) *
      diagonalContract (productMatrix J)
        ((productMatrix X).submatrix (physicalMerge e f hd) (physicalMerge e f hd))).trace =
    (residualOperator e f hd Ω *
      productMatrix (fun l => diagonalContract (J l) (selectedTest e f hd (X l)))).trace := by
  rw [← trace_submatrix_equiv
    (pairEquiv (H := fun l => K → H l) (G := fun l => Remainder e f hd → H l)),
    ← Matrix.submatrix_mul_equiv _ _ _
      (pairEquiv (H := fun l => K → H l) (G := fun l => Remainder e f hd → H l)) _,
    diagonalContract_selected_pi]
  rfl

variable [∀ l, Nonempty (H l)]

/-- The actual weighted Gram entry between arbitrary disjoint blocks is the
residual copied operator against the product of the actual local contractions. -/
theorem physicalGram_disjoint_eq (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (T : Matrix (∀ l, H l) R ℂ)
    (X : ∀ l, Matrix (I → H l) (I → H l) ℂ) :
    physicalGram e f T X =
      Third.rt (residualOperator e f hd (T * Tᴴ) *
        productMatrix (fun l => RepetitionContraction.contract
          (inverseSqrt (covariance K (H l))) (selectedTest e f hd (X l)))) := by
  simp only [physicalGram, covarianceWeight_eq_local, Third.rt,
    insertion_disjoint_trace e f hd T, trace_contract_selected]

/-- The diagonal entry retains precisely the dimension of the copied purifier. -/
theorem physicalGram_diagonal_eq (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (T : Matrix (∀ l, H l) R ℂ)
    (X : ∀ l, Matrix (I → H l) (I → H l) ℂ) :
    physicalGram e e T X =
      (Fintype.card (K → R) : ℝ) *
      Third.rt (residualOperator e f hd (T * Tᴴ) *
        productMatrix (fun l => diagonalContract
          (inverseSqrt (covariance K (H l))) (selectedTest e f hd (X l)))) := by
  simp only [physicalGram, covarianceWeight_eq_local, Third.rt,
    insertion_diagonal_trace e f hd T, trace_diagonalContract_selected,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]

/-- Actual selected-state mixture errors bound the disjoint Gram entries,
with the norm of the remaining copies multiplying the entire error. -/
theorem physicalGram_offDiagonal_bound {F : L → Type} [∀ l, Fintype (F l)]
    (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (T : Matrix (∀ l, H l) R ℂ)
    (X : ∀ l, Matrix (I → H l) (I → H l) ℂ)
    (p : ∀ l, F l → ℝ) (hp : ∀ l s, 0 ≤ p l s)
    (hsum : ∀ l, ∑ s, p l s = 1)
    (A B : ∀ l, F l → Matrix (K → H l) (K → H l) ℂ)
    (hA : ∀ l s, 0 ≤ A l s) (hB : ∀ l s, 0 ≤ B l s)
    (η : ℝ)
    (hAD : ∀ l s, A l s ≤ covarianceCost K (H l) • covariance K (H l))
    (hBD : ∀ l s, B l s ≤ covarianceCost K (H l) • covariance K (H l))
    (hη : ∀ l, traceNorm (marginal (crossView (selectedTest e f hd (X l))) -
      ∑ s, p l s • (A l s ⊗ₖ B l s)) ≤ η) :
    physicalGram e f T X ≤
      powerNorm (T * Tᴴ) (Fintype.card I - Fintype.card K) *
        ∏ l, Real.sqrt (covarianceCost K (H l) ^ 2 +
          η * hsSq (inverseSqrt (covariance K (H l)))) := by
  have hK : (inferInstance : DecidableEq K) = Classical.decEq K := Subsingleton.elim _ _
  cases hK
  rw [physicalGram_disjoint_eq e f hd T X]
  change (_ : ℂ).re ≤ _
  apply (Complex.re_le_norm _).trans
  have h := RepetitionFinite.offDiagonal_residual_bound
    (residualOperator e f hd (T * Tᴴ))
    (residualOperator_nonneg e f hd _ (Matrix.posSemidef_self_mul_conjTranspose T).nonneg)
    (fun l => covariance K (H l)) (fun l => covariance_posDef K (H l))
    (fun l => covariance_transpose K (H l)) (fun l => covariance_trace K (H l))
    (fun l => selectedTest e f hd (X l)) p hp hsum A B hA hB
    (fun l => covarianceCost K (H l)) η (fun l => (covarianceCost_pos K (H l)).le)
    hAD hBD hη
  rw [residualOperator_norm] at h
  exact h

/-- Actual Hilbert--Schmidt unit local tests give the diagonal Gram bound.
The auxiliary dimension appears once and the remaining-copy norm stays explicit. -/
theorem physicalGram_diagonal_bound
    (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (T : Matrix (∀ l, H l) R ℂ)
    (X : ∀ l, Matrix (I → H l) (I → H l) ℂ)
    (hX : ∀ l, hsSq (X l) = 1) :
    physicalGram e e T X ≤
      (Fintype.card (K → R) : ℝ) *
        (powerNorm (T * Tᴴ) (Fintype.card I - Fintype.card K) *
          ∏ l, Real.sqrt (hsSq (inverseSqrt (covariance K (H l))))) := by
  rw [physicalGram_diagonal_eq e f hd T X]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change (_ : ℂ).re ≤ _
  apply (Complex.re_le_norm _).trans
  have h := RepetitionFinite.diagonal_residual_bound
    (residualOperator e f hd (T * Tᴴ))
    (residualOperator_nonneg e f hd _ (Matrix.posSemidef_self_mul_conjTranspose T).nonneg)
    (fun l => inverseSqrt (covariance K (H l)))
    (fun l => selectedTest e f hd (X l))
    (fun l => (selectedTest_hsSq e f hd (X l)).trans (hX l))
  rw [residualOperator_norm] at h
  exact h

end PhysicalMatrices

#print axioms insertion_disjoint_trace
#print axioms insertion_diagonal_trace
#print axioms residualOperator_norm
#print axioms physicalGram_offDiagonal_bound
#print axioms physicalGram_diagonal_bound

end Extensions.RepetitionBlockContraction
