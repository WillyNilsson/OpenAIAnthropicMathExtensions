import Extensions.RepetitionSelection
import Extensions.RepetitionGram
import Extensions.RepetitionSymmetric

/-!
# Insertion maps on arbitrary selected tensor coordinates

Every selected block receives the same input word. The unselected factors
are filled by the same one-site vector. This gives an actual common image
for every block, without a permutation-symmetry assumption on the test.
-/

noncomputable section
namespace Extensions.RepetitionInsertion
open Matrix Finset RepetitionSelection RepetitionSymmetric RepetitionGram
open scoped Classical MatrixOrder ComplexOrder

variable {I K E S : Type} [Fintype I] [DecidableEq I]
  [Fintype K] [DecidableEq K] [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] [DecidableEq K] in
/-- Factor a literal tensor vector at an arbitrary selected coordinate list. -/
theorem tensorVector_split (e : K ↪ I) (τ : E → ℂ) (x : I → E) :
    tensorVector τ x = (∏ k, τ (x (e k))) * (∏ i : Omitted e, τ (x i)) := by
  calc
    tensorVector τ x = ∏ j : K ⊕ Omitted e, τ (x (splitIndex e j)) :=
      (Fintype.prod_equiv (splitIndex e) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.prod_sum_type]
      simp only [splitIndex_inl, splitIndex_inr]

/-- Place an arbitrary block input in the selected coordinates and fill its
literal complement with the one-site vector τ. -/
def insertion (e : K ↪ I) (τ : E → ℂ) : Matrix (I → E) (K → E) ℂ :=
  fun x y => if (fun k => x (e k)) = y then ∏ i : Omitted e, τ (x i) else 0

/-- All block insertion maps recover the identical full tensor vector. -/
theorem insertion_tensorVector (e : K ↪ I) (τ : E → ℂ) :
    insertion e τ *ᵥ tensorVector (I := K) τ = tensorVector (I := I) τ := by
  ext x
  simp only [Matrix.mulVec, dotProduct, insertion, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [tensorVector_split e τ x]
  change (∏ i : Omitted e, τ (x i)) * (∏ k, τ (x (e k))) = _
  exact mul_comm _ _

/-- Applying the same arbitrary matrix after insertion preserves common image. -/
theorem weighted_common_image (e : K ↪ I) (τ : E → ℂ)
    (W : Matrix (I → E) (I → E) ℂ) :
    (W * insertion e τ) *ᵥ tensorVector (I := K) τ =
      W *ᵥ tensorVector (I := I) τ := by
  rw [← Matrix.mulVec_mulVec, insertion_tensorVector]

omit [DecidableEq K] in
/-- The actual weighted Gram product contains the original positive test. -/
theorem sqrt_insertion_gram (e f : K ↪ I) (τ : E → ℂ)
    (X : Matrix (I → E) (I → E) ℂ) (hX : 0 ≤ X) :
    (CFC.sqrt X * insertion e τ)ᴴ * (CFC.sqrt X * insertion f τ) =
      (insertion e τ)ᴴ * X * insertion f τ := by
  rw [Matrix.conjTranspose_mul, (CFC.sqrt_nonneg X).posSemidef.isHermitian.eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt X), CFC.sqrt_mul_sqrt_self X hX]

/-- The finite averaged-Gram estimate for the actual family of arbitrary
selected coordinate blocks. Its common-image premise is proved above. -/
theorem insertion_averaged_bound [Fintype S] [Nonempty S]
    (e : S → K ↪ I) (τ : E → ℂ)
    (X : Matrix (I → E) (I → E) ℂ) (hX : 0 ≤ X)
    (J : Matrix (K → E) (K → E) ℂ) (hJ : J.PosDef)
    (d off : ℝ)
    (hd : ∀ s, Third.rt (J * (insertion (e s) τ)ᴴ * X * insertion (e s) τ) ≤ d)
    (ho : ∀ s t, s ≠ t →
      Third.rt (J * (insertion (e s) τ)ᴴ * X * insertion (e t) τ) ≤ off) :
    qform X (tensorVector (I := I) τ) ≤
      qform J⁻¹ (tensorVector (I := K) τ) *
        ((1 - (Fintype.card S : ℝ)⁻¹) * off + (Fintype.card S : ℝ)⁻¹ * d) := by
  have h := averaged_gram_bound (fun s => CFC.sqrt X * insertion (e s) τ)
    J hJ (tensorVector (I := K) τ) (CFC.sqrt X *ᵥ tensorVector (I := I) τ)
    (fun s => weighted_common_image (e s) τ (CFC.sqrt X)) d off
  have he (s t : S) : J * (CFC.sqrt X * insertion (e s) τ)ᴴ *
      (CFC.sqrt X * insertion (e t) τ) =
      J * (insertion (e s) τ)ᴴ * X * insertion (e t) τ := by
    rw [Matrix.mul_assoc, sqrt_insertion_gram _ _ _ _ hX]
    simp only [Matrix.mul_assoc]
  simp only [he] at h
  have hq := qform_adjoint_mul (CFC.sqrt X) (tensorVector (I := I) τ)
  rw [(CFC.sqrt_nonneg X).posSemidef.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self X hX] at hq
  rw [← hq] at h
  exact h hd ho

end Extensions.RepetitionInsertion
