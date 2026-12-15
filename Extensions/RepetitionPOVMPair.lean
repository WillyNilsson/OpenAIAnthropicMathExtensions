import Extensions.RepetitionPOVMClosure
import Extensions.RepetitionPairFamily

/-!
# Actual physical realization of the positive Gram pair family

The pair laws used in the optimization theorem are realized by explicit
normalized complex local vectors. All coordinate changes and both measured
columns are literal matrix identities. Convex mixing then realizes the full
positive Gram family within the true grouped-separable output set.
-/

noncomputable section

namespace Extensions.RepetitionPOVMPair

open Matrix Finset RepetitionPolar RepetitionGram RepetitionOperational
open RepetitionMarginal RepetitionTensorPower RepetitionFiniteAssembly
open RepetitionEffectBound
open RepetitionPOVM RepetitionPOVMClosure RepetitionPairFamily RepetitionPositivePair
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {L A : Type} [Fintype L] [DecidableEq L] [Fintype A]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

omit [∀ l, DecidableEq (H l)] in
/-- The two distinct physical effects follow the column-vectorization
convention with the second effect acting on the left of the coefficient
matrix. The positive-coefficient specialization below removes this order
difference by cyclicity of the trace. -/
theorem mixed_product_qform
    (Y Z : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (x : ∀ l, H l × H l → ℂ) :
    qform (localTensor Y Zᵀ) (productVector x) =
      Third.rt ((productMatrix (fun l => matrixOfVector (x l)))ᴴ * Z *
        productMatrix (fun l => matrixOfVector (x l)) * Y) := by
  let X := productMatrix (fun l => matrixOfVector (x l))
  have he : productVector x = (star (Matrix.vec X)) ∘ pairEquiv := by
    ext a
    simp only [productVector, Function.comp_apply, Pi.star_apply, Matrix.vec,
      X, productMatrix, matrixOfVector, pairEquiv, star_prod, star_star]
    rfl
  change qform ((Y ⊗ₖ Zᵀ).submatrix pairEquiv pairEquiv) (productVector x) = _
  rw [he]
  refine (qform_submatrix_equiv pairEquiv (Y ⊗ₖ Zᵀ)
    (star (Matrix.vec X))).trans ?_
  have ht := qform_transpose_star (Y ⊗ₖ Zᵀ)ᵀ (Matrix.vec X)
  rw [Matrix.transpose_transpose] at ht
  rw [ht, ← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose,
    RepetitionCovariance.qform_kronecker_vec, Matrix.transpose_transpose]

omit [Fintype A] in
/-- The actual two-effect score of the explicit positive local coefficient
vectors equals the Gram array used in the optimization. -/
theorem positive_pair_gram
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hreal : ∀ a, (M a)ᵀ = M a)
    (X : ∀ l, Matrix (H l) (H l) ℂ) (hX : ∀ l, 0 ≤ X l) (i j : A) :
    qform (localTensor (M i) (M j)) (productVector (pairVector X)) =
      gramLaw M X i j := by
  rw [← hreal j, mixed_product_qform]
  simp only [matrixOf_pairVector]
  rw [(productMatrix_nonneg X hX).posSemidef.isHermitian.eq]
  unfold gramLaw gramArray Third.rt
  rw [Matrix.trace_mul_comm (productMatrix X * M j * productMatrix X) (M i)]
  simp only [Matrix.mul_assoc]

omit [Fintype L] [DecidableEq L] [Fintype A] [∀ l, Fintype (H l)]
  [∀ l, DecidableEq (H l)] in
/-- Each length-two record effect is the locally regrouped tensor product of
its two measured effects, with the explicit `Fin 2` coordinate equivalence. -/
theorem outcomeEffect_two
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (y : Fin 2 → A) :
    outcomeEffect M y = (localTensor (M (y 0)) (M (y 1))).submatrix
      (Equiv.piCongrRight (fun l => finTwoArrowEquiv (H l)))
      (Equiv.piCongrRight (fun l => finTwoArrowEquiv (H l))) := by
  ext x z
  change (∏ k : Fin 2, M (y k) (fun l => x l k) (fun l => z l k)) = _
  rw [Fin.prod_univ_two]
  rfl

/-- The literal local vector for the two-copy Gram input. -/
def pairInputVector (X : ∀ l, Matrix (H l) (H l) ℂ) : ∀ l, (Fin 2 → H l) → ℂ :=
  fun l a => pairVector X l (finTwoArrowEquiv (H l) a)

omit [Fintype L] [DecidableEq L] [∀ l, DecidableEq (H l)] in
theorem pairInputVector_unit
    (X : ∀ l, Matrix (H l) (H l) ℂ) (hX : ∀ l, hsSq (X l) = 1) (l : L) :
    vecSq (pairInputVector X l) = 1 := by
  calc
    vecSq (pairInputVector X l) = vecSq (pairVector X l) :=
      (finTwoArrowEquiv (H l)).sum_comp (fun a => ‖pairVector X l a‖ ^ 2)
    _ = 1 := (pairVector_vecSq X l).trans (hX l)

omit [Fintype A] in
/-- The actual Born probability of every ordered pair equals the specified
Gram array entry. This proves all entries of the physical bridge at once. -/
theorem probability_pairInput
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hreal : ∀ a, (M a)ᵀ = M a)
    (X : ∀ l, Matrix (H l) (H l) ℂ) (hX : ∀ l, 0 ≤ X l) (y : Fin 2 → A) :
    probability M (rankOne (productVector (pairInputVector X))) y =
      gramLaw M X (y 0) (y 1) := by
  rw [probability, trace_rankOne_mul, outcomeEffect_two]
  have hv : productVector (pairInputVector X) =
      (productVector (pairVector X)) ∘
        Equiv.piCongrRight (fun l => finTwoArrowEquiv (H l)) := by
    ext a
    rfl
  rw [hv]
  exact (qform_submatrix_equiv _ _ _).trans (positive_pair_gram M hreal X hX _ _)

omit [Fintype A] in
/-- Every normalized positive-coefficient Gram law is the actual output of
an explicitly constructed grouped product input. -/
theorem gramLaw_mem_outputSet
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hreal : ∀ a, (M a)ᵀ = M a)
    (X : ∀ l, Matrix (H l) (H l) ℂ)
    (hX : X ∈ RepetitionAttainment.positiveTesters H) :
    (fun y : Fin 2 → A => gramLaw M X (y 0) (y 1)) ∈ outputSet M := by
  refine ⟨rankOne (productVector (pairInputVector X)), ?_, ?_⟩
  · apply subset_convexHull ℝ productPureStates
    exact ⟨pairInputVector X,
      pairInputVector_unit X (fun l => (hX l (Set.mem_univ _)).2), rfl⟩
  · ext y
    exact probability_pairInput M hreal X (fun l => (hX l (Set.mem_univ _)).1) y

/-- Read a pair array as a record law by the explicit two coordinates. -/
def pairRecordLinear : Matrix A A ℝ →ₗ[ℝ] ((Fin 2 → A) → ℝ) where
  toFun Q y := Q (y 0) (y 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype A] in
/-- The complete compact convex Gram family is contained in the actual
physical two-copy output set. No realizability premise is assumed. -/
theorem family_mem_outputSet
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hreal : ∀ a, (M a)ᵀ = M a)
    {Q : Matrix A A ℝ} (hQ : Q ∈ family M) :
    (fun y : Fin 2 → A => Q (y 0) (y 1)) ∈ outputSet M := by
  apply (convexHull_min
    (t := {Q | pairRecordLinear Q ∈ outputSet (K := Fin 2) M}) ?_
    ((outputSet_convex M).linear_preimage pairRecordLinear)) hQ
  rintro Q ⟨X, hX, rfl⟩
  exact gramLaw_mem_outputSet M hreal X hX

end Extensions.RepetitionPOVMPair
