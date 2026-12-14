import Extensions.RepetitionMixed
import Extensions.RepetitionFiniteAssembly
import Mathlib.Analysis.Convex.Function

/-!
# Actual separable-input scores and the purification bridge

The support function is defined by normalized complex product vectors. Its
convex extension is the set of actual separable density matrices, with each
laboratory allowed an arbitrary vector on its complete register.
-/

noncomputable section
namespace Extensions.RepetitionOperational
open Matrix Finset RepetitionPolar RepetitionGram RepetitionMarginal
open scoped Classical MatrixOrder ComplexOrder Kronecker

section Vectors
variable {A : Type} [Fintype A]

theorem rankOne_hsSq (v : A → ℂ) : hsSq (rankOne v) = vecSq v ^ 2 := by
  simp only [hsSq_eq_sum, rankOne, Matrix.vecMulVec_apply, Pi.star_apply,
    norm_mul, norm_star, mul_pow, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  exact (pow_two (vecSq v)).symm

theorem qform_rankOne (T v : A → ℂ) :
    qform (rankOne T) v = ‖star v ⬝ᵥ T‖ ^ 2 := by
  unfold qform rankOne
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul]
  have he : star T ⬝ᵥ v = star (star v ⬝ᵥ T) := by
    simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, mul_comm]
  rw [he]
  simp [Complex.sq_norm, Complex.normSq_apply]

theorem rankOne_trace (v : A → ℂ) : (rankOne v).trace = (vecSq v : ℂ) := by
  simp only [rankOne, Matrix.trace_vecMulVec, dotProduct, Pi.star_apply,
    vecSq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.ext_iff,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  constructor <;> ring

end Vectors

section Laboratories
variable {L : Type} [Fintype L] [DecidableEq L]
    {H G : L → Type} [∀ l, Fintype (H l)] [∀ l, Fintype (G l)]

/-- The actual tensor product of the laboratory vectors. -/
def productVector (x : ∀ l, H l → ℂ) : (∀ l, H l) → ℂ :=
  fun a => ∏ l, x l (a l)

omit [∀ l, Fintype (H l)] [DecidableEq L] in
theorem rankOne_productVector (x : ∀ l, H l → ℂ) :
    rankOne (productVector x) = productMatrix (fun l => rankOne (x l)) := by
  ext a b
  simp only [rankOne, Matrix.vecMulVec_apply, Pi.star_apply, productVector,
    productMatrix, star_prod, Finset.prod_mul_distrib]

theorem vecSq_productVector (x : ∀ l, H l → ℂ) :
    vecSq (productVector x) = ∏ l, vecSq (x l) := by
  simp only [vecSq, productVector, norm_prod, ← Finset.prod_pow]
  exact (Fintype.prod_sum (fun l a => ‖x l a‖ ^ 2)).symm

/-- Actual normalized complex product-vector scores. -/
def productScores (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) : Set ℝ :=
  {r | ∃ x : ∀ l, H l → ℂ, (∀ l, vecSq (x l) = 1) ∧
    qform Y (productVector x) = r}

/-- Separable support function. Zero insertion fixes the empty-dimensional convention. -/
def support (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) : ℝ :=
  sSup (insert 0 (productScores Y))

theorem product_score_le_b (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (x : ∀ l, H l → ℂ) (hx : ∀ l, vecSq (x l) = 1) :
    qform Y (productVector x) ≤ positiveLocalNorm Y := by
  rw [← trace_rankOne_mul, rankOne_productVector, Third.rt, Matrix.trace_mul_comm]
  exact positiveLocalNorm_bound Y (fun l => rankOne (x l))
    (fun l => rankOne_nonneg _) (fun l => by rw [rankOne_hsSq, hx, one_pow])

theorem productScores_bddAbove (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    BddAbove (productScores Y) := by
  refine ⟨positiveLocalNorm Y, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  exact product_score_le_b Y x hx

theorem support_nonneg (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) : 0 ≤ support Y :=
  le_csSup ((productScores_bddAbove Y).insert 0) (Set.mem_insert _ _)

theorem support_bound (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (x : ∀ l, H l → ℂ) (hx : ∀ l, vecSq (x l) = 1) :
    qform Y (productVector x) ≤ support Y :=
  le_csSup ((productScores_bddAbove Y).insert 0) (Or.inr ⟨x, hx, rfl⟩)

theorem support_le_b (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    support Y ≤ positiveLocalNorm Y := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro r (rfl | ⟨x, hx, rfl⟩)
  · exact positiveLocalNorm_nonneg _
  · exact product_score_le_b Y x hx

/-- Actual pure product density matrices on the complete laboratory registers. -/
def productPureStates : Set (Matrix (∀ l, H l) (∀ l, H l) ℂ) :=
  {ρ | ∃ x : ∀ l, H l → ℂ, (∀ l, vecSq (x l) = 1) ∧ rankOne (productVector x) = ρ}

/-- Arbitrary finite classical mixtures of normalized pure product states. -/
def separableStates : Set (Matrix (∀ l, H l) (∀ l, H l) ℂ) :=
  convexHull ℝ (productPureStates (H := H))

/-- The separable set consists of actual positive trace-one quantum states. -/
theorem separableStates_density {ρ : Matrix (∀ l, H l) (∀ l, H l) ℂ}
    (hρ : ρ ∈ separableStates) : 0 ≤ ρ ∧ ρ.trace = 1 := by
  have hc : Convex ℝ {σ : Matrix (∀ l, H l) (∀ l, H l) ℂ | 0 ≤ σ ∧ σ.trace = 1} := by
    intro A hA B hB a b ha hb hab
    constructor
    · exact ((hA.1.posSemidef.smul ha).add (hB.1.posSemidef.smul hb)).nonneg
    · simp only [Matrix.trace_add, Matrix.trace_smul, hA.2, hB.2,
        Complex.real_smul, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
  apply (convexHull_min (t := {σ | 0 ≤ σ ∧ σ.trace = 1}) ?_ hc) hρ
  rintro σ ⟨x, hx, rfl⟩
  refine ⟨rankOne_nonneg _, ?_⟩
  rw [rankOne_trace, vecSq_productVector]
  simp only [hx, Finset.prod_const_one, Complex.ofReal_one]

def scoreFunctional (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    Matrix (∀ l, H l) (∀ l, H l) ℂ →ₗ[ℝ] ℝ where
  toFun ρ := Third.rt (ρ * Y)
  map_add' ρ σ := by simp [Third.rt, add_mul, Matrix.trace_add]
  map_smul' c ρ := by simp [Third.rt, Matrix.trace_smul]

/-- Every allowed separable state's literal Born score is bounded by the support function. -/
theorem separable_score_le_support (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    {ρ : Matrix (∀ l, H l) (∀ l, H l) ℂ} (hρ : ρ ∈ separableStates) :
    Third.rt (ρ * Y) ≤ support Y := by
  apply (convexHull_min (t := {ρ | scoreFunctional Y ρ ≤ support Y}) ?_
    ((convex_Iic (support Y)).linear_preimage (scoreFunctional Y))) hρ
  rintro ρ ⟨x, hx, rfl⟩
  change Third.rt (rankOne (productVector x) * Y) ≤ _
  rw [trace_rankOne_mul]
  exact support_bound Y x hx

/-- Local basis changes preserve the actual physical optimization. -/
theorem support_reindex_le (e : ∀ l, G l ≃ H l)
    (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    support (Y.submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e)) ≤ support Y := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro r (rfl | ⟨x, hx, rfl⟩)
  · exact support_nonneg _
  · let z : ∀ l, H l → ℂ := fun l a => x l ((e l).symm a)
    have hz (l : L) : vecSq (z l) = 1 :=
      ((e l).symm.sum_comp (fun a => ‖x l a‖ ^ 2)).trans (hx l)
    have hp : productVector x = (productVector z) ∘ Equiv.piCongrRight e := by
      ext a
      change (∏ l, x l (a l)) = ∏ l, x l ((e l).symm (e l (a l)))
      simp only [Equiv.symm_apply_apply]
    have hq : qform (Y.submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e))
        ((productVector z) ∘ Equiv.piCongrRight e) = qform Y (productVector z) := by
      exact RepetitionFiniteAssembly.qform_submatrix_equiv _ _ _
    rw [hp, hq]
    exact support_bound Y z hz

theorem support_reindex (e : ∀ l, G l ≃ H l)
    (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    support (Y.submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e)) = support Y := by
  apply le_antisymm (support_reindex_le e Y)
  have h := support_reindex_le (fun l => (e l).symm)
    (Y.submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e))
  have he : (Y.submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e)).submatrix
      (Equiv.piCongrRight (fun l => (e l).symm))
      (Equiv.piCongrRight (fun l => (e l).symm)) = Y := by
    ext x y
    change Y (fun l => e l ((e l).symm (x l))) (fun l => e l ((e l).symm (y l))) = Y x y
    simp only [Equiv.apply_symm_apply]
  rwa [he] at h

/-- Vectorization of the rank-one operator, preserving both local complex indices. -/
def doubleVector (T : (∀ l, H l) → ℂ) : (∀ l, H l × H l) → ℂ :=
  fun a => T (fun l => (a l).1) * star (T (fun l => (a l).2))

/-- The matrix corresponding to a local vector in the paired basis. -/
def matrixOfVector {A : Type} (x : A × A → ℂ) : Matrix A A ℂ :=
  fun a b => star (x (b, a))

theorem matrixOfVector_hsSq {A : Type} [Fintype A] (x : A × A → ℂ) :
    hsSq (matrixOfVector x) = vecSq x := by
  simp only [hsSq_eq_sum, matrixOfVector, norm_star, vecSq]
  exact Fintype.sum_equiv (Equiv.prodComm A A) _ _ (fun _ => rfl)

/-- The complete local vectorization identity, without a positivity restriction on tests. -/
theorem doubleVector_pairing (T : (∀ l, H l) → ℂ) (x : ∀ l, H l × H l → ℂ) :
    star (productVector x) ⬝ᵥ doubleVector T =
      (rankOne T * productMatrix (fun l => matrixOfVector (x l))).trace := by
  simp only [dotProduct, Pi.star_apply, productVector, star_prod, doubleVector,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOne, Matrix.vecMulVec_apply,
    productMatrix, matrixOfVector]
  calc
    _ = ∑ p : (∀ l, H l) × (∀ l, H l),
        T p.1 * star (T p.2) * ∏ l, star (x l (p.1 l, p.2 l)) := by
      apply Fintype.sum_equiv RepetitionTensorPower.pairEquiv
      intro a
      dsimp [RepetitionTensorPower.pairEquiv]
      ring
    _ = _ := Fintype.sum_prod_type _

variable [∀ l, DecidableEq (H l)]

/-- A rank-one positive operator's Hilbert--Schmidt local norm is exactly the
square root of the physical product-vector score of its local vectorization. -/
theorem support_doubleVector (T : (∀ l, H l) → ℂ) :
    support (rankOne (doubleVector T)) = positiveLocalNorm (rankOne T) ^ 2 := by
  have hforward : support (rankOne (doubleVector T)) ≤ positiveLocalNorm (rankOne T) ^ 2 := by
    apply csSup_le (Set.insert_nonempty _ _)
    rintro r (rfl | ⟨x, hx, rfl⟩)
    · exact sq_nonneg _
    · rw [qform_rankOne, doubleVector_pairing]
      have hb := trace_productMatrix_le (rankOne T) (rankOne_nonneg T)
        (fun l => matrixOfVector (x l))
      simp only [matrixOfVector_hsSq, hx, Real.sqrt_one, Finset.prod_const_one, mul_one] at hb
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  apply le_antisymm hforward
  have hb : positiveLocalNorm (rankOne T) ≤ Real.sqrt (support (rankOne (doubleVector T))) := by
    apply csSup_le (Set.insert_nonempty _ _)
    rintro r (rfl | ⟨X, _, hX, rfl⟩)
    · exact Real.sqrt_nonneg _
    · let x : ∀ l, H l × H l → ℂ := fun l a => star (X l a.2 a.1)
      have hx (l : L) : vecSq (x l) = 1 := by
        have he : matrixOfVector (x l) = X l := by ext a b; simp [matrixOfVector, x]
        rw [← matrixOfVector_hsSq, he, hX]
      have he : (fun l => matrixOfVector (x l)) = X := by
        funext l a b
        simp [matrixOfVector, x]
      have hs := support_bound (rankOne (doubleVector T)) x hx
      rw [qform_rankOne, doubleVector_pairing, he] at hs
      exact (Complex.re_le_norm _).trans (Real.le_sqrt_of_sq_le hs)
  have hs := pow_le_pow_left₀ (positiveLocalNorm_nonneg _) hb 2
  simpa only [Real.sq_sqrt (support_nonneg _)] using hs

/-- Literal copies of an arbitrary vector, regrouped by laboratory. -/
def copyVector {K : Type} [Fintype K] (T : (∀ l, H l) → ℂ) :
    (∀ l, K → H l) → ℂ := fun x => ∏ i, T (fun l => x l i)

omit [Fintype L] [DecidableEq L] [∀ l, DecidableEq (H l)] [∀ l, Fintype (H l)] in
theorem rankOne_copyVector {K : Type} [Fintype K] (T : (∀ l, H l) → ℂ) :
    rankOne (copyVector (K := K) T) = RepetitionPrefactor.copies (K := K) (rankOne T) := by
  ext x y
  simp only [rankOne, Matrix.vecMulVec_apply, Pi.star_apply, copyVector,
    RepetitionPrefactor.copies, star_prod, Finset.prod_mul_distrib]

#print axioms support_doubleVector

end Laboratories
end Extensions.RepetitionOperational
