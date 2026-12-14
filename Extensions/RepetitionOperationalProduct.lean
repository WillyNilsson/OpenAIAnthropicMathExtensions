import Extensions.RepetitionPurification
import Extensions.RepetitionTensorTheorem

/-!
# Operational product law for the conjugate-pair value

Two rectangular purifications combine into an actual rectangular tensor
purification. Grouping their purifying registers into one extra laboratory
then identifies the physical paired support with the positive local norm of
the tensor product of their rank-one purifications.
-/

noncomputable section

namespace Extensions.RepetitionOperationalProduct

open Matrix Finset RepetitionPolar RepetitionMarginal RepetitionOperational
open RepetitionPurification RepetitionTensorPower
open scoped Classical MatrixOrder ComplexOrder Kronecker

section RectangularProduct

variable {L : Type} {H G : L → Type} {R Q : Type}

/-- The literal rectangular tensor purification, grouped by laboratory. -/
def tensorPurification (T : Matrix (∀ l, H l) R ℂ) (U : Matrix (∀ l, G l) Q ℂ) :
    Matrix (∀ l, H l × G l) (R × Q) ℂ :=
  fun a r => T (fun l => (a l).1) r.1 * U (fun l => (a l).2) r.2

/-- Each original laboratory and the extra purifying laboratory regroup
their two independent registers by the same literal product convention. -/
def tensorSpaceEquiv (a : Option L) :
    Space (fun l => H l × G l) (R × Q) a ≃ Space H R a × Space G Q a :=
  match a with
  | none => Equiv.refl _
  | some _ => Equiv.refl _

variable [Fintype R] [Fintype Q]

/-- The tensor purification has exactly the desired physical Gram matrix. -/
theorem tensorPurification_gram (T : Matrix (∀ l, H l) R ℂ)
    (U : Matrix (∀ l, G l) Q ℂ) :
    tensorPurification T U * (tensorPurification T U)ᴴ =
      localTensor (T * Tᴴ) (U * Uᴴ) := by
  ext a b
  simp only [Matrix.mul_apply, tensorPurification, Matrix.conjTranspose_apply,
    star_mul, Fintype.sum_prod_type, localTensor, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, pairEquiv]
  change (∑ r, ∑ q, T (fun l => (a l).1) r * U (fun l => (a l).2) q *
      (star (U (fun l => (b l).2) q) * star (T (fun l => (b l).1) r))) =
    (∑ r, T (fun l => (a l).1) r * star (T (fun l => (b l).1) r)) *
      ∑ q, U (fun l => (a l).2) q * star (U (fun l => (b l).2) q)
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro q _
  ring

omit [Fintype R] [Fintype Q] in
/-- The pure state of the tensor purification is the literal local tensor
of the two pure states, up to the displayed local basis regrouping. -/
theorem rankOne_tensorPurification (T : Matrix (∀ l, H l) R ℂ)
    (U : Matrix (∀ l, G l) Q ℂ) :
    rankOne (purificationVector (tensorPurification T U)) =
      (localTensor (rankOne (purificationVector T)) (rankOne (purificationVector U))).submatrix
        (Equiv.piCongrRight (tensorSpaceEquiv (H := H) (G := G) (R := R) (Q := Q)))
        (Equiv.piCongrRight (tensorSpaceEquiv (H := H) (G := G) (R := R) (Q := Q))) := by
  ext a b
  change (T (fun l => (a (some l)).1) (a none).1 *
      U (fun l => (a (some l)).2) (a none).2) *
        star (T (fun l => (b (some l)).1) (b none).1 *
          U (fun l => (b (some l)).2) (b none).2) =
    (T (fun l => (a (some l)).1) (a none).1 *
      star (T (fun l => (b (some l)).1) (b none).1)) *
        (U (fun l => (a (some l)).2) (a none).2 *
          star (U (fun l => (b (some l)).2) (b none).2))
  rw [star_mul]
  ring

variable [Fintype L] [DecidableEq L]
  [∀ l, Fintype (H l)] [∀ l, Fintype (G l)]
  [∀ l, DecidableEq (H l)] [∀ l, DecidableEq (G l)] [DecidableEq R] [DecidableEq Q]

/-- The operational value of two actual Gram matrices is exactly the
positive local norm of the tensor product of their actual pure purifications. -/
theorem pairValue_localTensor_eq_purification_norm (T : Matrix (∀ l, H l) R ℂ)
    (U : Matrix (∀ l, G l) Q ℂ) :
    pairValue (localTensor (T * Tᴴ) (U * Uᴴ)) =
      positiveLocalNorm (localTensor (rankOne (purificationVector T))
        (rankOne (purificationVector U))) := by
  rw [← tensorPurification_gram, ← purification_norm_eq_pairValue,
    rankOne_tensorPurification, positiveLocalNorm_reindex]

/-- Full operational multiplicativity for arbitrary rectangular Gram
purifications follows from the proved positive tensor theorem. -/
theorem pairValue_gram_localTensor (T : Matrix (∀ l, H l) R ℂ)
    (U : Matrix (∀ l, G l) Q ℂ) :
    pairValue (localTensor (T * Tᴴ) (U * Uᴴ)) = pairValue (T * Tᴴ) * pairValue (U * Uᴴ) := by
  rw [pairValue_localTensor_eq_purification_norm,
    RepetitionTensorTheorem.positiveLocalNorm_localTensor _ _ (rankOne_nonneg _) (rankOne_nonneg _),
    purification_norm_eq_pairValue, purification_norm_eq_pairValue]

end RectangularProduct

section PositiveScores

variable {L : Type} [Fintype L] [DecidableEq L]
  {H G : L → Type} [∀ l, Fintype (H l)] [∀ l, Fintype (G l)]
  [∀ l, DecidableEq (H l)] [∀ l, DecidableEq (G l)]

/-- The conjugate-pair control value is exactly multiplicative for all
positive quantum scores, including unequal local dimensions and zero scores. -/
theorem pairValue_localTensor (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Z : Matrix (∀ l, G l) (∀ l, G l) ℂ) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    pairValue (localTensor Y Z) = pairValue Y * pairValue Z := by
  have hTY : CFC.sqrt Y * (CFC.sqrt Y)ᴴ = Y := by
    rw [(CFC.sqrt_nonneg Y).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self Y hY]
  have hTZ : CFC.sqrt Z * (CFC.sqrt Z)ᴴ = Z := by
    rw [(CFC.sqrt_nonneg Z).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self Z hZ]
  simpa only [hTY, hTZ] using pairValue_gram_localTensor (CFC.sqrt Y) (CFC.sqrt Z)

end PositiveScores

end Extensions.RepetitionOperationalProduct
