import Extensions.RepetitionInsertion
import Extensions.RepetitionUniversal
import Extensions.RepetitionFinite

/-!
# Physical lifting and the constructed insertion-family prefactor

The basis convention is explicit: an input site is a physical laboratory
tuple paired with its purifying index. Reindexing connects this convention
to the previously checked column-vectorized purification and covariance.
-/

noncomputable section
namespace Extensions.RepetitionFiniteAssembly
open Matrix Finset RepetitionPolar RepetitionGram RepetitionUniversal
open scoped Classical MatrixOrder ComplexOrder Kronecker

section Reindex
variable {A B : Type} [Fintype A] [Fintype B]

theorem qform_submatrix_equiv (e : A ≃ B) (M : Matrix B B ℂ) (v : B → ℂ) :
    qform (M.submatrix e e) (fun a => v (e a)) = qform M v := by
  unfold qform Matrix.mulVec dotProduct
  congr 1
  calc
    _ = ∑ a : A, star (v (e a)) * ∑ b : B, M (e a) b * v b := by
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_equiv e _ _ (fun _ => rfl)
end Reindex

section Products
variable {L : Type} [Fintype L] [DecidableEq L] {H : L → Type}
  [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

omit [∀ l, Fintype (H l)] [DecidableEq L] in
theorem productMatrix_one : productMatrix (fun l => (1 : Matrix (H l) (H l) ℂ)) = 1 := by
  ext a b
  by_cases hab : a = b
  · subst b
    simp [productMatrix]
  · have hnot : ∃ l, a l ≠ b l := by simpa only [funext_iff, not_forall] using hab
    obtain ⟨l, hl⟩ := hnot
    rw [Matrix.one_apply, if_neg hab]
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    simp [hl]

theorem productMatrix_posDef (D : ∀ l, Matrix (H l) (H l) ℂ)
    (hD : ∀ l, (D l).PosDef) : (productMatrix D).PosDef := by
  have hunit (l : L) : IsUnit (D l).det :=
    (Matrix.isUnit_iff_isUnit_det (D l)).mp (hD l).isUnit
  have hright : productMatrix D * productMatrix (fun l => (D l)⁻¹) = 1 := by
    rw [productMatrix_mul]
    simp only [Matrix.mul_nonsing_inv _ (hunit _), productMatrix_one]
  have hleft : productMatrix (fun l => (D l)⁻¹) * productMatrix D = 1 := by
    rw [productMatrix_mul]
    simp only [Matrix.nonsing_inv_mul _ (hunit _), productMatrix_one]
  apply (productMatrix_nonneg D (fun l => (hD l).posSemidef.nonneg)).posSemidef.posDef_iff_isUnit.mpr
  exact ⟨⟨productMatrix D, productMatrix (fun l => (D l)⁻¹), hright, hleft⟩, rfl⟩

end Products

section Paired
variable {L K R : Type} [Fintype L] [DecidableEq L]
    [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
    {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- Pair-site coordinates to auxiliary-first column vectorization. -/
def registerEquiv : (K → (∀ l, H l) × R) ≃ ((K → R) × (∀ l, K → H l)) where
  toFun x := (fun k => (x k).2, fun l k => (x k).1 l)
  invFun x k := (fun l => x.2 l k, x.1 k)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Act on physical registers and leave the actual purification registers alone. -/
def pairedLift (M : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ) :
    Matrix (K → (∀ l, H l) × R) (K → (∀ l, H l) × R) ℂ :=
  ((1 : Matrix (K → R) (K → R) ℂ) ⊗ₖ M).submatrix registerEquiv registerEquiv

omit [DecidableEq L] [DecidableEq K] [∀ l, DecidableEq (H l)] in
theorem pairedLift_nonneg (M : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ)
    (hM : 0 ≤ M) : 0 ≤ pairedLift (R := R) M :=
  (((Matrix.PosSemidef.one (n := K → R) (R := ℂ)).kronecker hM.posSemidef).submatrix _).nonneg

omit [DecidableEq L] [DecidableEq K] [∀ l, DecidableEq (H l)] in
theorem pairedLift_posDef (M : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ)
    (hM : M.PosDef) : (pairedLift (R := R) M).PosDef :=
  ((Matrix.PosDef.one (n := K → R) (R := ℂ)).kronecker hM).submatrix registerEquiv.injective

omit [∀ l, DecidableEq (H l)] in
theorem pairedLift_mul (M N : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ) :
    pairedLift (R := R) M * pairedLift (R := R) N = pairedLift (R := R) (M * N) := by
  rw [pairedLift, pairedLift, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rfl

omit [Fintype R] [∀ l, Fintype (H l)] [DecidableEq L] [DecidableEq K] in
theorem pairedLift_one : pairedLift (K := K) (H := H) (R := R) 1 = 1 := by
  simp [pairedLift]

omit [∀ l, DecidableEq (H l)] in
/-- This is exactly the copied-purification trace, in paired-site coordinates. -/
theorem pairedLift_qform (T : Matrix (∀ l, H l) R ℂ)
    (M : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ) :
    qform (pairedLift (R := R) M)
      (RepetitionSymmetric.tensorVector (I := K) (fun p : (∀ l, H l) × R => T p.1 p.2)) =
      Third.rt (RepetitionPrefactor.copies (K := K) (T * Tᴴ) * M) := by
  change qform
    (((1 : Matrix (K → R) (K → R) ℂ) ⊗ₖ M).submatrix registerEquiv registerEquiv)
    (fun x => Matrix.vec (RepetitionPrefactor.copiesPurification (K := K) T) (registerEquiv x)) = _
  rw [qform_submatrix_equiv, RepetitionPrefactor.copiesPurification_qform]

variable [∀ l, Nonempty (H l)]

/-- The actual positive covariance square root in the physical/purifier space. -/
def covarianceRoot : Matrix (K → (∀ l, H l) × R) (K → (∀ l, H l) × R) ℂ :=
  pairedLift (productMatrix (fun l => CFC.sqrt (covariance K (H l))))

theorem covarianceRoot_posDef : (covarianceRoot (K := K) (H := H) (R := R)).PosDef := by
  apply pairedLift_posDef
  apply productMatrix_posDef
  intro l
  apply (CFC.sqrt_nonneg (covariance K (H l))).posSemidef.posDef_iff_isUnit.mpr
  exact (CFC.isUnit_sqrt_iff _ (covariance_nonneg K (H l))).mpr (covariance_posDef K (H l)).isUnit

/-- The weight used by every block is the actual inverse of this root. -/
def covarianceWeight : Matrix (K → (∀ l, H l) × R) (K → (∀ l, H l) × R) ℂ :=
  (covarianceRoot (K := K) (H := H) (R := R))⁻¹

theorem covarianceWeight_posDef : (covarianceWeight (K := K) (H := H) (R := R)).PosDef :=
  covarianceRoot_posDef.inv

theorem covarianceWeight_inv : (covarianceWeight (K := K) (H := H) (R := R))⁻¹ =
    covarianceRoot (K := K) (H := H) (R := R) := by
  apply Matrix.nonsing_inv_nonsing_inv
  exact (Matrix.isUnit_iff_isUnit_det _).mp covarianceRoot_posDef.isUnit

set_option maxHeartbeats 600000 in
theorem covarianceWeight_prefactor (T : Matrix (∀ l, H l) R ℂ) :
    qform (covarianceWeight (K := K) (H := H) (R := R))⁻¹
      (RepetitionSymmetric.tensorVector (I := K) (fun p : (∀ l, H l) × R => T p.1 p.2)) ≤
      positiveLocalNorm (T * Tᴴ) ^ Fintype.card K *
        ∏ l, Real.sqrt (covarianceCost K (H l)) := by
  have hK : (inferInstance : DecidableEq K) = Classical.decEq K := Subsingleton.elim _ _
  have hL : (inferInstance : DecidableEq L) = Classical.decEq L := Subsingleton.elim _ _
  have hH : (inferInstance : ∀ l, DecidableEq (H l)) = (fun l => Classical.decEq (H l)) :=
    Subsingleton.elim _ _
  cases hK
  cases hL
  cases hH
  rw [covarianceWeight_inv, covarianceRoot, pairedLift_qform]
  exact constructed_covariance_prefactor (T * Tᴴ) (Matrix.posSemidef_self_mul_conjTranspose T).nonneg

/-- The constructed global weight is the physical product of the actual
local inverse square roots, with identity on the purifier. -/
theorem covarianceWeight_eq_local : covarianceWeight (K := K) (H := H) (R := R) =
    pairedLift (productMatrix (fun l => RepetitionCovariance.inverseSqrt (covariance K (H l)))) := by
  apply Matrix.inv_eq_right_inv
  rw [covarianceRoot, pairedLift_mul, productMatrix_mul]
  have he (l : L) : CFC.sqrt (covariance K (H l)) *
      RepetitionCovariance.inverseSqrt (covariance K (H l)) = 1 := by
    apply Matrix.mul_nonsing_inv
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    exact (CFC.isUnit_sqrt_iff _ (covariance_nonneg K (H l))).mpr (covariance_posDef K (H l)).isUnit
  simp only [he]
  change pairedLift (R := R)
    (productMatrix (fun l : L => (1 : Matrix (K → H l) (K → H l) ℂ))) = 1
  have hh := congrArg (pairedLift (K := K) (H := H) (R := R))
    (productMatrix_one (H := fun l => K → H l))
  exact hh.trans (pairedLift_one (K := K) (H := H) (R := R))

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [Nonempty S]

/-- The actual weighted Gram entry between two selected physical blocks. -/
def physicalGram (e f : K ↪ I) (T : Matrix (∀ l, H l) R ℂ)
    (X : ∀ l, Matrix (I → H l) (I → H l) ℂ) : ℝ :=
  Third.rt (covarianceWeight (K := K) (H := H) (R := R) *
    (RepetitionInsertion.insertion e (fun p : (∀ l, H l) × R => T p.1 p.2))ᴴ *
    pairedLift (R := R) (productMatrix X) *
    RepetitionInsertion.insertion f (fun p : (∀ l, H l) × R => T p.1 p.2))

set_option maxHeartbeats 600000 in
/-- The fully constructed covariance prefactor and common image are inserted
into the finite family Gram bound. The remaining premises are precisely the
actual diagonal and off-diagonal traces which selection must control. -/
theorem physical_insertion_bound
    (e : S → K ↪ I) (T : Matrix (∀ l, H l) R ℂ)
    (X : ∀ l, Matrix (I → H l) (I → H l) ℂ) (hX : ∀ l, 0 ≤ X l)
    (d off : ℝ) (hd0 : 0 ≤ d) (ho0 : 0 ≤ off)
    (hd : ∀ s, physicalGram (e s) (e s) T X ≤ d)
    (ho : ∀ s t, s ≠ t → physicalGram (e s) (e t) T X ≤ off) :
    Third.rt (RepetitionPrefactor.copies (K := I) (T * Tᴴ) * productMatrix X) ≤
      (positiveLocalNorm (T * Tᴴ) ^ Fintype.card K *
        ∏ l, Real.sqrt (covarianceCost K (H l))) *
        ((1 - (Fintype.card S : ℝ)⁻¹) * off + (Fintype.card S : ℝ)⁻¹ * d) := by
  have h := RepetitionInsertion.insertion_averaged_bound e
    (fun p : (∀ l, H l) × R => T p.1 p.2)
    (pairedLift (R := R) (productMatrix X))
    (pairedLift_nonneg _ (productMatrix_nonneg X hX))
    (covarianceWeight (K := K) (H := H) (R := R)) covarianceWeight_posDef d off hd ho
  rw [pairedLift_qform] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right (covarianceWeight_prefactor T)
  have hc : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hi : (Fintype.card S : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hi) ho0)
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hd0)

end Paired
#print axioms pairedLift_qform
#print axioms covarianceWeight_eq_local
#print axioms physical_insertion_bound

end Extensions.RepetitionFiniteAssembly
