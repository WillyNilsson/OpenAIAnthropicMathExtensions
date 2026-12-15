import Extensions.ObservationCrossingMomentTrace

/-!
# The literal five-copy crossing contraction

The fifth copy is traced over A, B and D. Its remaining C indices insert the
actual C marginal into the second factor of the first open two-cycle.
Everything is obtained by reindexing finite sums of entries of the supplied
four-party matrix; the contraction formula and marginal are not hypotheses.
-/

open Matrix Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationCrossingMomentFive

open ObservationFourContraction ObservationCodedWitness
open ObservationCrossingMomentOperators ObservationCrossingMomentTrace

variable {A B C D : Type*}

/-- The literal C marginal, tracing the entire A, B and D registers. -/
def cMarginal [Fintype A] [Fintype B] [Fintype D]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) : Matrix C C ℂ :=
  fun c c' => ∑ a : A, ∑ b : B, ∑ d : D,
    W ((a, b), (c, d)) ((a, b), (c', d))

/-- Insert a C matrix on the column C index of a four-party matrix. -/
def insertC [Fintype C]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (R : Matrix C C ℂ) : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ :=
  fun x y => ∑ c' : C, W x (y.1, (c', y.2.2)) * R c' y.2.1

private def cFirst : FourBasis A B C D ≃ (C × ((A × B) × D)) where
  toFun x := (x.2.1, (x.1, x.2.2))
  invFun x := (x.2.1, (x.1, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Summing the fifth copy gives precisely insertion of the actual marginal. -/
theorem insertC_cMarginal_eq_sum
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (x y : FourBasis A B C D) :
    insertC W (cMarginal W) x y =
      ∑ z : FourBasis A B C D,
        W x (y.1, (z.2.1, y.2.2)) * W z (z.1, (y.2.1, z.2.2)) := by
  rw [← Equiv.sum_comp (cFirst (A := A) (B := B) (C := C) (D := D)).symm]
  simp only [insertC, cMarginal, cFirst, Equiv.coe_fn_mk, Equiv.symm_mk,
    Fintype.sum_prod_type, Finset.mul_sum]

/-- A and B exchange the first two pairs and fix the fifth copy. -/
def pairPermFive : Equiv.Perm (Fin 5) := ObservationCodedObservation.terminalPerm 1

private def cycleIndexFive : Fin 5 → Fin 5 :=
  Fin.cons 1 (Fin.cons 4 (Fin.cons 3 (Fin.cons 2 (Fin.cons 0 Fin.elim0))))

private def cycleInverseFive : Fin 5 → Fin 5 :=
  Fin.cons 4 (Fin.cons 0 (Fin.cons 3 (Fin.cons 2 (Fin.cons 1 Fin.elim0))))

/-- In zero-based indices C acts by `(0 1 4)(2 3)`. -/
def cyclePermFive : Equiv.Perm (Fin 5) where
  toFun := cycleIndexFive
  invFun := cycleInverseFive
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def crossIndexFive : Fin 5 → Fin 5 :=
  Fin.cons 3 (Fin.cons 2 (Fin.cons 1 (Fin.cons 0 (Fin.cons 4 Fin.elim0))))

/-- D acts by `(0 3)(1 2)` and fixes the fifth copy. -/
def crossPermFive : Equiv.Perm (Fin 5) where
  toFun := crossIndexFive
  invFun := crossIndexFive
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def groupedFiveAssignment :
    (Four (((A × B) × C) × D) × FourBasis A B C D) ≃
      (Fin 5 → FourBasis A B C D) where
  toFun x := Fin.cons (groupThree.symm x.1.1.1)
    (Fin.cons (groupThree.symm x.1.1.2)
      (Fin.cons (groupThree.symm x.1.2.1)
        (Fin.cons (groupThree.symm x.1.2.2) (Fin.cons x.2 Fin.elim0))))
  invFun f := (((groupThree (f 0), groupThree (f 1)),
    (groupThree (f 2), groupThree (f 3))), f 4)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

/-- Literal reduction of the five-copy contraction to a four-slot crossing
with the actual C marginal inserted into its second slot. -/
theorem fiveContraction_eq_crossingFour
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    fourContraction W pairPermFive pairPermFive cyclePermFive crossPermFive =
      crossingFour (groupThreeView W) (groupThreeView (insertC W (cMarginal W)))
        (groupThreeView W) (groupThreeView W) := by
  let : DecidableEq (Fin 5) := fun a b => Classical.propDecidable (a = b)
  unfold fourContraction crossingFour
  rw [← Equiv.sum_comp groupedFiveAssignment, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rcases x with ⟨⟨⟨⟨ab₀, c₀⟩, d₀⟩, ⟨⟨ab₁, c₁⟩, d₁⟩⟩,
    ⟨⟨⟨ab₂, c₂⟩, d₂⟩, ⟨⟨ab₃, c₃⟩, d₃⟩⟩⟩
  simp [groupedFiveAssignment, Equiv.coe_fn_mk,
    Fin.prod_univ_succ, pairPermFive, cyclePermFive, crossPermFive,
    cycleIndexFive, crossIndexFive, fourTensor, crossingShuffle,
    groupThreeView, Matrix.reindex, Matrix.submatrix, groupThree, Equiv.symm_mk]
  rw [insertC_cMarginal_eq_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  change
    W (ab₀, (c₀, d₀)) (ab₁, (c₁, d₃)) *
      (W (ab₁, (c₁, d₁)) (ab₀, (z.2.1, d₂)) *
        (W (ab₂, (c₂, d₂)) (ab₃, (c₃, d₁)) *
          (W (ab₃, (c₃, d₃)) (ab₂, (c₂, d₀)) *
            W z (z.1, (c₀, z.2.2))))) =
      W (ab₀, (c₀, d₀)) (ab₁, (c₁, d₃)) *
        ((W (ab₁, (c₁, d₁)) (ab₀, (z.2.1, d₂)) * W z (z.1, (c₀, z.2.2))) *
          (W (ab₂, (c₂, d₂)) (ab₃, (c₃, d₁)) *
            W (ab₃, (c₃, d₃)) (ab₂, (c₂, d₀))))
  ring

/-- The actual five-copy test is the product trace of an inserted open
two-cycle matrix and the ordinary open two-cycle matrix. The insertion is
computed from W itself by its literal A,B,D partial trace. -/
theorem fiveContraction_eq
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    fourContraction W pairPermFive pairPermFive cyclePermFive crossPermFive =
      Matrix.trace (pairTraceWith (groupThreeView W)
        (groupThreeView (insertC W (cMarginal W))) * pairTrace (groupThreeView W)) := by
  rw [fiveContraction_eq_crossingFour, crossingFour_eq_pairTrace, pairTraceWith_self]

#print axioms Extensions.ObservationCrossingMomentFive.fiveContraction_eq

end Extensions.ObservationCrossingMomentFive
