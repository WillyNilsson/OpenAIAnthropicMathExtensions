import Extensions.ObservationCodedDensity

/-!
# Global unitary equivalence of the actual labelled states

This module transports an actual family of core conjugations to the same
labelled matrices used by the observation theorem.  The label remains at the
helper, and the basis regrouping is explicit.  These are global unitaries for
the spectrum statement, not an assertion of an allowed local conversion.
-/

open Matrix
open scoped Classical
noncomputable section

namespace Extensions.ObservationLabelEquivalence

open ObservationPermutation ObservationCodedDensity

variable {P Q E H L : Type*}

/-- Matrix multiplication commutes with an explicit basis equivalence. -/
theorem reindex_mul [Fintype P] [Fintype Q] (e : Q ≃ P)
    (A B : Matrix Q Q ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B :=
  (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm

/-- An actual unitary remains unitary after an explicit basis equivalence. -/
def reindexUnitary [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (e : Q ≃ P) (U : Matrix.unitaryGroup Q ℂ) : Matrix.unitaryGroup P ℂ := by
  refine ⟨Matrix.reindex e e (U : Matrix Q Q ℂ), ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  change Matrix.reindex e e (U : Matrix Q Q ℂ) *
    (Matrix.reindex e e (U : Matrix Q Q ℂ))ᴴ = 1
  rw [Matrix.conjTranspose_reindex, ← reindex_mul]
  have hunit : (U : Matrix Q Q ℂ) * (U : Matrix Q Q ℂ)ᴴ = 1 := U.property.2
  rw [hunit]
  exact Matrix.submatrix_one_equiv e.symm

theorem reindexUnitary_val [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (e : Q ≃ P) (U : Matrix.unitaryGroup Q ℂ) :
    (reindexUnitary e U : Matrix P P ℂ) = Matrix.reindex e e (U : Matrix Q Q ℂ) := rfl

/-- The label-first order is explicitly regrouped to retained system, label,
and original helper. -/
def labelPack : L × (E × H) ≃ E × (L × H) where
  toFun x := (x.2.1, (x.1, x.2.2))
  invFun x := (x.2.1, (x.1, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- An arbitrary label-indexed family of actual core matrices, with scalar
weights and the same helper-label placement as `labelState`. -/
def labelledMatrix (p : L → ℂ) (X : L → Matrix (E × H) (E × H) ℂ) :
    Matrix (E × (L × H)) (E × (L × H)) ℂ :=
  Matrix.reindex labelPack labelPack (controlledMatrix (fun l => p l • X l))

theorem labelledMatrix_apply (p : L → ℂ) (X : L → Matrix (E × H) (E × H) ℂ)
    (e f : E) (l r : L) (h g : H) :
    labelledMatrix p X (e, (l, h)) (f, (r, g)) =
      if l = r then p l * X l (e, h) (f, g) else 0 := rfl

/-- The observation construction is precisely this labelled matrix. -/
theorem labelState_eq_labelledMatrix (p : L → ℂ) (c : L → Bool)
    (W : Bool → Matrix (E × H) (E × H) ℂ) :
    labelState p c W = labelledMatrix p (fun l => W (c l)) := rfl

/-- The full global unitary selects the supplied core unitary in each label
block, with the label remaining inside the enlarged helper register. -/
def labelledUnitary [Fintype E] [Fintype H] [Fintype L]
    [DecidableEq E] [DecidableEq H] [DecidableEq L]
    (U : L → Matrix.unitaryGroup (E × H) ℂ) : Matrix.unitaryGroup (E × (L × H)) ℂ :=
  reindexUnitary labelPack (controlledUnitary U)

theorem labelledUnitary_val [Fintype E] [Fintype H] [Fintype L]
    [DecidableEq E] [DecidableEq H] [DecidableEq L]
    (U : L → Matrix.unitaryGroup (E × H) ℂ) :
    (labelledUnitary U : Matrix (E × (L × H)) (E × (L × H)) ℂ) =
      Matrix.reindex labelPack labelPack
        (controlledMatrix (fun l => (U l : Matrix (E × H) (E × H) ℂ))) := rfl

/-- Actual core conjugations lift to an actual conjugation of the labelled
joint matrix.  Scalar weights are unchanged in every label block. -/
theorem labelledMatrix_conjugation [Fintype E] [Fintype H] [Fintype L]
    [DecidableEq E] [DecidableEq H] [DecidableEq L]
    (p : L → ℂ) (X Y : L → Matrix (E × H) (E × H) ℂ)
    (U : L → Matrix.unitaryGroup (E × H) ℂ)
    (hconj : ∀ l, (U l : Matrix (E × H) (E × H) ℂ) * X l *
      (U l : Matrix (E × H) (E × H) ℂ)ᴴ = Y l) :
    (labelledUnitary U : Matrix (E × (L × H)) (E × (L × H)) ℂ) *
      labelledMatrix p X *
      (labelledUnitary U : Matrix (E × (L × H)) (E × (L × H)) ℂ)ᴴ =
        labelledMatrix p Y := by
  simp only [labelledUnitary_val, labelledMatrix, Matrix.conjTranspose_reindex,
    ← reindex_mul, controlledMatrix_conjTranspose, controlledMatrix_mul]
  congr 1
  congr 1
  funext l
  rw [Matrix.mul_smul, Matrix.smul_mul, hconj]

/-- Label reversal preserves the actual globally conjugate state matrices. -/
theorem labelState_unitary_conjugation [Fintype E] [Fintype H] [Fintype L]
    [DecidableEq E] [DecidableEq H] [DecidableEq L]
    (p : L → ℂ) (c : L → Bool) (W : Bool → Matrix (E × H) (E × H) ℂ)
    (U : L → Matrix.unitaryGroup (E × H) ℂ)
    (hconj : ∀ l, (U l : Matrix (E × H) (E × H) ℂ) * W (c l) *
      (U l : Matrix (E × H) (E × H) ℂ)ᴴ = W (!c l)) :
    (labelledUnitary U : Matrix (E × (L × H)) (E × (L × H)) ℂ) *
      labelState p c W *
      (labelledUnitary U : Matrix (E × (L × H)) (E × (L × H)) ℂ)ᴴ =
        labelState p (fun l => !c l) W := by
  simpa only [labelState_eq_labelledMatrix] using
    labelledMatrix_conjugation p (fun l => W (c l)) (fun l => W (!c l)) U hconj

/-- Equality of characteristic polynomials follows from an actual unitary
conjugation, so multiplicities are included in the spectral conclusion. -/
theorem charpoly_eq_of_unitary_conjugation [Fintype P] [DecidableEq P]
    (U : Matrix.unitaryGroup P ℂ) (X Y : Matrix P P ℂ)
    (hconj : (U : Matrix P P ℂ) * X * (U : Matrix P P ℂ)ᴴ = Y) :
    X.charpoly = Y.charpoly := by
  have hunit : (U : Matrix P P ℂ)ᴴ * (U : Matrix P P ℂ) = 1 := U.property.1
  rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hunit, Matrix.one_mul]

/-- The complete characteristic polynomials of the actual reversed-label
states agree once the actual core conjugations have been proved. -/
theorem labelState_charpoly [Fintype E] [Fintype H] [Fintype L]
    [DecidableEq E] [DecidableEq H] [DecidableEq L]
    (p : L → ℂ) (c : L → Bool) (W : Bool → Matrix (E × H) (E × H) ℂ)
    (U : L → Matrix.unitaryGroup (E × H) ℂ)
    (hconj : ∀ l, (U l : Matrix (E × H) (E × H) ℂ) * W (c l) *
      (U l : Matrix (E × H) (E × H) ℂ)ᴴ = W (!c l)) :
    (labelState p c W).charpoly = (labelState p (fun l => !c l) W).charpoly :=
  charpoly_eq_of_unitary_conjugation (labelledUnitary U) _ _
    (labelState_unitary_conjugation p c W U hconj)

end Extensions.ObservationLabelEquivalence
