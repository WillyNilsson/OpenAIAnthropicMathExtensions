import Extensions.RepetitionOperational

/-!
# Physical purification and the conjugate-pair support function

An extra laboratory holds the actual purifying register. Optimizing over its
normalized complex vector is proved to reproduce the physical Born score.
-/
noncomputable section
namespace Extensions.RepetitionPurification
open Matrix Finset RepetitionPolar RepetitionGram RepetitionMarginal RepetitionOperational
open scoped Classical MatrixOrder ComplexOrder Kronecker

section VectorFacts
variable {A : Type} [Fintype A]

theorem inner_sq_le (u v : A → ℂ) : ‖star u ⬝ᵥ v‖ ^ 2 ≤ vecSq u * vecSq v := by
  have h := norm_sum_le (univ : Finset A) (fun a => star (u a) * v a)
  simp only [norm_mul, norm_star] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem vecSq_smul (c : ℂ) (v : A → ℂ) : vecSq (c • v) = ‖c‖ ^ 2 * vecSq v := by
  simp only [vecSq, Pi.smul_apply, norm_smul, mul_pow, Finset.mul_sum]

theorem exists_unit_inner {v : A → ℂ} (hv : 0 < vecSq v) :
    ∃ u : A → ℂ, vecSq u = 1 ∧ ‖star u ⬝ᵥ v‖ ^ 2 = vecSq v := by
  let r : ℝ := Real.sqrt (vecSq v)
  have hr : 0 < r := Real.sqrt_pos.mpr hv
  have hsq : r ^ 2 = vecSq v := Real.sq_sqrt hv.le
  have hdot : star v ⬝ᵥ v = (vecSq v : ℂ) := by
    apply Complex.ext
    · exact (vecSq_eq_dot v).symm
    · simp only [dotProduct, Complex.im_sum, Pi.star_apply]
      apply Finset.sum_eq_zero
      intro a _
      simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  refine ⟨(r⁻¹ : ℂ) • v, ?_, ?_⟩
  · rw [vecSq_smul, norm_inv, Complex.norm_of_nonneg hr.le, inv_pow, hsq,
      inv_mul_cancel₀ (ne_of_gt hv)]
  · rw [star_smul, smul_dotProduct, norm_smul, norm_star, hdot,
      norm_inv, Complex.norm_of_nonneg hr.le,
      Complex.norm_of_nonneg hv.le, mul_pow, inv_pow, hsq]
    field_simp

end VectorFacts

variable {L : Type} [Fintype L] [DecidableEq L]
    {H : L → Type} [∀ l, Fintype (H l)]
    {R : Type} [Fintype R]

/-- The extra laboratory is `none`; the original laboratories retain their labels. -/
abbrev Space (H : L → Type) (R : Type) : Option L → Type
  | none => R
  | some l => H l

instance spaceFintype : ∀ l, Fintype (Space H R l)
  | none => inferInstanceAs (Fintype R)
  | some l => inferInstanceAs (Fintype (H l))

instance spaceDecidableEq [∀ l, DecidableEq (H l)] [DecidableEq R] :
    ∀ l, DecidableEq (Space H R l)
  | none => inferInstanceAs (DecidableEq R)
  | some l => inferInstanceAs (DecidableEq (H l))

/-- The actual vector with coefficient matrix `T`. -/
def purificationVector (T : Matrix (∀ l, H l) R ℂ) : (∀ l, Space H R l) → ℂ :=
  fun a => T (fun l => a (some l)) (a none)

theorem purification_pairing (T : Matrix (∀ l, H l) R ℂ)
    (x : ∀ l, Space H R l → ℂ) :
    star (productVector x) ⬝ᵥ purificationVector T =
      star (x none) ⬝ᵥ contract T (productVector (fun l => x (some l))) := by
  unfold dotProduct
  calc
    _ = ∑ p : R × (∀ l, H l),
        star (x none p.1) * star (productVector (fun l => x (some l)) p.2) * T p.2 p.1 := by
      apply Fintype.sum_equiv Equiv.piOptionEquivProd
      intro a
      simp only [productVector, Fintype.prod_option, purificationVector, Pi.star_apply,
        star_mul, star_prod]
      dsimp [Equiv.piOptionEquivProd]
      ring
    _ = _ := by
      simp only [Fintype.sum_prod_type, contract, Finset.mul_sum, mul_assoc, Pi.star_apply, Complex.star_def]

/-- Optimizing over the actual extra register recovers the original physical score. -/
theorem support_purification (T : Matrix (∀ l, H l) R ℂ) :
    support (rankOne (purificationVector T)) = support (T * Tᴴ) := by
  apply le_antisymm
  · apply csSup_le (Set.insert_nonempty _ _)
    rintro r (rfl | ⟨x, hx, rfl⟩)
    · exact support_nonneg _
    · rw [qform_rankOne, purification_pairing]
      have hc := inner_sq_le (A := R) (x none) (contract T (productVector (fun l => x (some l))))
      rw [hx none, one_mul, contract_sq_eq_marginal] at hc
      exact hc.trans (support_bound _ (fun l => x (some l)) (fun l => hx (some l)))
  · apply csSup_le (Set.insert_nonempty _ _)
    rintro r (rfl | ⟨x, hx, rfl⟩)
    · exact support_nonneg _
    · have hq : qform (T * Tᴴ) (productVector x) = vecSq (contract T (productVector x)) :=
        (contract_sq_eq_marginal _ _).symm
      by_cases hz : vecSq (contract T (productVector x)) = 0
      · rw [hq, hz]
        exact support_nonneg _
      · have hp := lt_of_le_of_ne (vecSq_nonneg (contract T (productVector x))) (Ne.symm hz)
        obtain ⟨u, hu, he⟩ := exists_unit_inner hp
        let z : ∀ l, Space H R l → ℂ := fun l => Option.casesOn l u x
        have hzunit (l : Option L) : vecSq (z l) = 1 := by cases l with
          | none => exact hu
          | some l => exact hx l
        have hb := support_bound (rankOne (purificationVector T)) z hzunit
        rw [qform_rankOne, purification_pairing] at hb
        change ‖star u ⬝ᵥ contract T (productVector x)‖ ^ 2 ≤ _ at hb
        rwa [he, ← hq] at hb

/-- The literal matrix purifying a score and its entrywise conjugate. -/
def pairedPurification (T : Matrix (∀ l, H l) R ℂ) :
    Matrix (∀ l, H l × H l) (R × R) ℂ :=
  fun a r => T (fun l => (a l).1) r.1 * star (T (fun l => (a l).2) r.2)

omit [Fintype L] [DecidableEq L] [∀ l, Fintype (H l)] in
theorem pairedPurification_gram (T : Matrix (∀ l, H l) R ℂ) :
    pairedPurification T * (pairedPurification T)ᴴ =
      RepetitionTensorPower.localTensor (T * Tᴴ) (T * Tᴴ)ᵀ := by
  ext a b
  simp only [Matrix.mul_apply, pairedPurification, Matrix.conjTranspose_apply,
    star_mul, star_star, Fintype.sum_prod_type, RepetitionTensorPower.localTensor,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    RepetitionTensorPower.pairEquiv]
  change (∑ x, ∑ y, T (fun l => (a l).1) x * star (T (fun l => (a l).2) y) *
      (T (fun l => (b l).2) y * star (T (fun l => (b l).1) x))) =
    (∑ x, T (fun l => (a l).1) x * star (T (fun l => (b l).1) x)) *
      ∑ y, T (fun l => (b l).2) y * star (T (fun l => (a l).2) y)
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- The auxiliary register is grouped with its own conjugate copy. -/
def pairSpaceEquiv (a : Option L) :
    Space (fun l => H l × H l) (R × R) a ≃ Space H R a × Space H R a :=
  match a with
  | none => Equiv.refl _
  | some _ => Equiv.refl _

variable [∀ l, DecidableEq (H l)] [DecidableEq R]

/-- Exact operational identification of the Hilbert--Schmidt norm of the
purified rank-one operator with the two-copy conjugate score. -/
theorem support_conjugate_pair (T : Matrix (∀ l, H l) R ℂ) :
    support (RepetitionTensorPower.localTensor (T * Tᴴ) (T * Tᴴ)ᵀ) =
      positiveLocalNorm (rankOne (purificationVector T)) ^ 2 := by
  have he : rankOne (purificationVector (pairedPurification T)) =
      (rankOne (doubleVector (purificationVector T))).submatrix
        (Equiv.piCongrRight (pairSpaceEquiv (H := H) (R := R)))
        (Equiv.piCongrRight (pairSpaceEquiv (H := H) (R := R))) := by
    ext a b
    rfl
  rw [← pairedPurification_gram, ← support_purification, he,
    support_reindex, support_doubleVector]

/-- Copies of the auxiliary register form one laboratory. -/
def copySpaceEquiv {K : Type} (a : Option L) :
    Space (fun l => K → H l) (K → R) a ≃ (K → Space H R a) :=
  match a with
  | none => Equiv.refl _
  | some _ => Equiv.refl _

omit [∀ l, DecidableEq (H l)] [DecidableEq R] in
/-- The actual physical repeated score is the support of literal copies of the
purified rank-one operator. -/
theorem support_copies_purification {K : Type} [Fintype K] [DecidableEq K]
    (T : Matrix (∀ l, H l) R ℂ) :
    support (RepetitionPrefactor.copies (K := K) (T * Tᴴ)) =
      support (RepetitionPrefactor.copies (K := K) (rankOne (purificationVector T))) := by
  have he : rankOne (purificationVector (RepetitionPrefactor.copiesPurification (K := K) T)) =
      (rankOne (copyVector (K := K) (purificationVector T))).submatrix
        (Equiv.piCongrRight (copySpaceEquiv (K := K) (H := H) (R := R)))
        (Equiv.piCongrRight (copySpaceEquiv (K := K) (H := H) (R := R))) := by
    ext a b
    rfl
  rw [← RepetitionPrefactor.copiesPurification_gram, ← support_purification,
    he, support_reindex, rankOne_copyVector]

omit [∀ l, DecidableEq (H l)] [DecidableEq R] in
/-- The copied purification's positive local norm has the exact repeated-matrix meaning. -/
theorem norm_copies_purification {K : Type} [Fintype K] [DecidableEq K]
    (T : Matrix (∀ l, H l) R ℂ) :
    positiveLocalNorm (rankOne (purificationVector
      (RepetitionPrefactor.copiesPurification (K := K) T))) =
      positiveLocalNorm (RepetitionPrefactor.copies (K := K) (rankOne (purificationVector T))) := by
  have he : rankOne (purificationVector (RepetitionPrefactor.copiesPurification (K := K) T)) =
      (rankOne (copyVector (K := K) (purificationVector T))).submatrix
        (Equiv.piCongrRight (copySpaceEquiv (K := K) (H := H) (R := R)))
        (Equiv.piCongrRight (copySpaceEquiv (K := K) (H := H) (R := R))) := by
    ext a b
    rfl
  rw [he, RepetitionTensorPower.positiveLocalNorm_reindex, rankOne_copyVector]

/-- The paired repeated physical score is exactly the square of the copied
purification norm, for every copy count and without a reality assumption. -/
theorem support_conjugate_pair_copies (T : Matrix (∀ l, H l) R ℂ) (n : ℕ) :
    support (RepetitionTensorPower.localTensor
      (RepetitionPrefactor.copies (K := Fin n) (T * Tᴴ))
      (RepetitionPrefactor.copies (K := Fin n) (T * Tᴴ))ᵀ) =
      RepetitionTensorPower.powerNorm (rankOne (purificationVector T)) n ^ 2 := by
  rw [← RepetitionPrefactor.copiesPurification_gram, support_conjugate_pair,
    norm_copies_purification]
  rfl

/-- The actual two-copy conjugate control value for a positive quantum score. -/
def pairValue (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) : ℝ :=
  Real.sqrt (support (RepetitionTensorPower.localTensor Y Yᵀ))

omit [∀ l, DecidableEq (H l)] in
theorem pairValue_nonneg (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) : 0 ≤ pairValue Y :=
  Real.sqrt_nonneg _

theorem purification_norm_eq_pairValue (T : Matrix (∀ l, H l) R ℂ) :
    positiveLocalNorm (rankOne (purificationVector T)) = pairValue (T * Tᴴ) := by
  rw [pairValue, support_conjugate_pair,
    Real.sqrt_sq (positiveLocalNorm_nonneg _)]

/-- The copied physical conjugate value is the actual copied purification norm. -/
theorem pairValue_copies_eq_powerNorm (T : Matrix (∀ l, H l) R ℂ) (n : ℕ) :
    pairValue (RepetitionPrefactor.copies (K := Fin n) (T * Tᴴ)) =
      RepetitionTensorPower.powerNorm (rankOne (purificationVector T)) n := by
  rw [pairValue, support_conjugate_pair_copies,
    Real.sqrt_sq (RepetitionTensorPower.powerNorm_nonneg _ _)]

omit [∀ l, DecidableEq (H l)] [DecidableEq R] in
/-- Physical support is invariant under splitting the actual copy labels into
successive groups. No factorization of local input states is imposed. -/
theorem support_copies_add (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) (m n : ℕ) :
    support (RepetitionPrefactor.copies (K := Fin (m + n)) Y) =
      support (RepetitionTensorPower.localTensor
        (RepetitionPrefactor.copies (K := Fin m) Y)
        (RepetitionPrefactor.copies (K := Fin n) Y)) := by
  have h := congrArg support (RepetitionTensorPower.copies_equiv
    (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)) Y)
  rw [support_reindex] at h
  rw [← h, RepetitionTensorPower.copies_sum, support_reindex]

omit [∀ l, DecidableEq (H l)] [DecidableEq R] in
/-- The exact even-copy physical score is the square of the copied conjugate
value when the input score is real symmetric. -/
theorem support_even_eq_pairValue_sq (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hreal : Yᵀ = Y) (n : ℕ) :
    support (RepetitionPrefactor.copies (K := Fin (2 * n)) Y) =
      pairValue (RepetitionPrefactor.copies (K := Fin n) Y) ^ 2 := by
  have hr : (RepetitionPrefactor.copies (K := Fin n) Y)ᵀ =
      RepetitionPrefactor.copies (K := Fin n) Y := by
    change RepetitionPrefactor.copies (K := Fin n) Yᵀ = _
    rw [hreal]
  rw [two_mul, support_copies_add, pairValue, hr, Real.sq_sqrt (support_nonneg _)]

omit [∀ l, DecidableEq (H l)] [DecidableEq R] in
theorem support_copies_one (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    support (RepetitionPrefactor.copies (K := Fin 1) Y) = support Y := by
  have he : RepetitionPrefactor.copies (K := Fin 1) Y =
      Y.submatrix (Equiv.piCongrRight (fun l => Equiv.funUnique (Fin 1) (H l)))
        (Equiv.piCongrRight (fun l => Equiv.funUnique (Fin 1) (H l))) := by
    ext x y
    simp only [RepetitionPrefactor.copies, Fin.prod_univ_one]
    rfl
  rw [he, support_reindex]

omit [∀ l, DecidableEq (H l)] [DecidableEq R] in
theorem support_copies_two (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    support (RepetitionPrefactor.copies (K := Fin 2) Y) =
      support (RepetitionTensorPower.localTensor Y Y) := by
  have he : RepetitionPrefactor.copies (K := Fin 2) Y =
      (RepetitionTensorPower.localTensor Y Y).submatrix
        (Equiv.piCongrRight (fun l => finTwoArrowEquiv (H l)))
        (Equiv.piCongrRight (fun l => finTwoArrowEquiv (H l))) := by
    ext x y
    simp only [RepetitionPrefactor.copies, Fin.prod_univ_two,
      RepetitionTensorPower.localTensor, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, RepetitionTensorPower.pairEquiv]
    rfl
  rw [he, support_reindex]

omit [∀ l, DecidableEq (H l)] [DecidableEq R] in
theorem pairValue_sq_of_symmetric (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hreal : Yᵀ = Y) :
    pairValue Y ^ 2 = support (RepetitionPrefactor.copies (K := Fin 2) Y) := by
  rw [pairValue, hreal, Real.sq_sqrt (support_nonneg _), support_copies_two]

#print axioms support_conjugate_pair
#print axioms support_copies_purification

#print axioms support_purification
end Extensions.RepetitionPurification
