import Extensions.RepetitionAttainment

/-!
# Positive local matrices attain the actual conjugate-pair support

Attainment of the positive Hilbert--Schmidt norm of a literal purification
supplies the positive local coefficient matrices. The auxiliary vector is
eliminated by Cauchy--Schwarz in the actual purification register.
-/

noncomputable section
namespace Extensions.RepetitionPositivePair
open Matrix Finset RepetitionPolar RepetitionGram RepetitionOperational
open RepetitionPurification RepetitionTensorPower RepetitionMarginal RepetitionAttainment
open scoped Classical MatrixOrder ComplexOrder

variable {L : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)]

def pairVector (X : ∀ l, Matrix (H l) (H l) ℂ) : ∀ l, H l × H l → ℂ :=
  fun l a => star (X l a.2 a.1)

omit [Fintype L] [DecidableEq L] [∀ l, Fintype (H l)] in
theorem matrixOf_pairVector (X : ∀ l, Matrix (H l) (H l) ℂ) (l : L) :
    matrixOfVector (pairVector X l) = X l := by
  ext a b
  simp only [matrixOfVector, pairVector, star_star]

omit [Fintype L] [DecidableEq L] in
theorem pairVector_vecSq (X : ∀ l, Matrix (H l) (H l) ℂ) (l : L) :
    vecSq (pairVector X l) = hsSq (X l) := by
  rw [← matrixOfVector_hsSq, matrixOf_pairVector]

def pairScore (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (X : ∀ l, Matrix (H l) (H l) ℂ) : ℝ :=
  qform (localTensor Y Yᵀ) (productVector (pairVector X))

theorem pairScore_le_support (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (X : ∀ l, Matrix (H l) (H l) ℂ) (hX : ∀ l, hsSq (X l) = 1) :
    pairScore Y X ≤ support (localTensor Y Yᵀ) :=
  support_bound _ _ (fun l => (pairVector_vecSq X l).trans (hX l))

theorem pairScore_eq_trace (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (X : ∀ l, Matrix (H l) (H l) ℂ) (hX : ∀ l, 0 ≤ X l) :
    pairScore Y X = Third.rt (Y * productMatrix X * Y * productMatrix X) := by
  rw [pairScore, RepetitionEffectBound.paired_product_qform]
  simp only [matrixOf_pairVector]
  rw [(productMatrix_nonneg X hX).posSemidef.isHermitian.eq]
  unfold Third.rt
  rw [Matrix.trace_mul_comm (productMatrix X * Y * productMatrix X) Y]
  simp only [Matrix.mul_assoc]

section Purified
variable {R : Type} [Fintype R]

/-- A normalized auxiliary vector never exceeds the actual reduced score. -/
theorem purification_product_bound (T : Matrix (∀ l, H l) R ℂ)
    (x : ∀ l, Space H R l → ℂ) (hx : vecSq (x none) = 1) :
    qform (rankOne (purificationVector T)) (productVector x) ≤
      qform (T * Tᴴ) (productVector (fun l => x (some l))) := by
  rw [qform_rankOne, purification_pairing]
  have h := inner_sq_le (x none) (contract T (productVector (fun l => x (some l))))
  rw [hx, one_mul, contract_sq_eq_marginal] at h
  exact h

variable [∀ l, DecidableEq (H l)] [DecidableEq R]

omit [∀ l, DecidableEq (H l)] [DecidableEq R] in
/-- An attained positive tester for the purification yields an actual
positive coefficient-matrix pair input with at least the squared norm. -/
theorem purified_positive_pair_bound (T : Matrix (∀ l, H l) R ℂ)
    (E : ∀ l, Matrix (Space H R l) (Space H R l) ℂ)
    (hE : ∀ l, hsSq (E l) = 1)
    (he : Third.rt (rankOne (purificationVector T) * productMatrix E) =
      positiveLocalNorm (rankOne (purificationVector T))) :
    positiveLocalNorm (rankOne (purificationVector T)) ^ 2 ≤
      pairScore (T * Tᴴ) (fun l => E (some l)) := by
  let x := pairVector E
  let e := Equiv.piCongrRight (pairSpaceEquiv (H := H) (R := R))
  let z : ∀ l, Space (fun l => H l × H l) (R × R) l → ℂ :=
    fun l a => x l (pairSpaceEquiv l a)
  have hx (l : Option L) : vecSq (x l) = 1 :=
    (pairVector_vecSq E l).trans (hE l)
  have hz : vecSq (z none) = 1 := hx none
  have hvec : productVector z = (productVector x) ∘ e := by
    ext a
    rfl
  have hmat : rankOne (purificationVector (pairedPurification T)) =
      (rankOne (doubleVector (purificationVector T))).submatrix e e := by
    ext a b
    rfl
  have hpoint : qform (rankOne (purificationVector (pairedPurification T)))
      (productVector z) =
      qform (rankOne (doubleVector (purificationVector T))) (productVector x) := by
    rw [hmat, hvec]
    exact RepetitionFiniteAssembly.qform_submatrix_equiv e _ _
  have hlower : positiveLocalNorm (rankOne (purificationVector T)) ^ 2 ≤
      qform (rankOne (doubleVector (purificationVector T))) (productVector x) := by
    rw [qform_rankOne, doubleVector_pairing]
    have hmatE : (fun l => matrixOfVector (x l)) = E := by
      funext l
      exact matrixOf_pairVector E l
    rw [hmatE]
    apply pow_le_pow_left₀ (positiveLocalNorm_nonneg _) _ 2
    rw [← he]
    exact Complex.re_le_norm _
  have hupper := purification_product_bound (pairedPurification T) z hz
  rw [pairedPurification_gram, hpoint] at hupper
  exact hlower.trans hupper

end Purified

variable [∀ l, DecidableEq (H l)] [∀ l, Nonempty (H l)]

/-- Positive normalized local coefficient matrices attain the true paired
support. No positive-optimizer or subgradient premise is supplied. -/
theorem positive_pair_attained (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) :
    ∃ X : ∀ l, Matrix (H l) (H l) ℂ,
      (∀ l, 0 ≤ X l) ∧ (∀ l, hsSq (X l) = 1) ∧
      pairScore Y X = support (localTensor Y Yᵀ) := by
  let T := CFC.sqrt Y
  have ht : T * Tᴴ = Y := by
    rw [(CFC.sqrt_nonneg Y).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Y hY
  let : ∀ l : Option L, Nonempty (Space H (∀ l, H l) l) := fun l => by
    cases l with
    | none => exact inferInstanceAs (Nonempty (∀ l, H l))
    | some a => exact inferInstanceAs (Nonempty (H a))
  obtain ⟨E,hEpos,hEunit,hEmax⟩ :=
    positiveLocalNorm_attained (rankOne (purificationVector T)) (rankOne_nonneg _)
  refine ⟨fun l => E (some l),fun l => hEpos (some l),fun l => hEunit (some l),?_⟩
  apply le_antisymm (pairScore_le_support Y _ (fun l => hEunit (some l)))
  have hb := purified_positive_pair_bound T E hEunit hEmax
  rw [← support_conjugate_pair T, ht] at hb
  exact hb

end Extensions.RepetitionPositivePair
