import Extensions.ObservationCrossingMomentOperators
import Extensions.ObservationFourContraction
import Extensions.ObservationCodedObservation

/-!
# Literal crossing permutations and open two-cycle traces

These are finite entry identities. They connect the crossing invariants to
the actual four-party permutation contractions used by the Haar experiment.
-/

open Matrix Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationCrossingMomentTrace

open ObservationCodedWitness ObservationCrossingMomentOperators
open ObservationFourContraction

def pairTraceWith {C D : Type*} [Fintype C]
    (A B : Matrix (C × D) (C × D) ℂ) : Matrix (D × D) (D × D) ℂ :=
  fun x y => ∑ c₀ : C, ∑ c₁ : C,
    A (c₀, x.1) (c₁, y.1) * B (c₁, x.2) (c₀, y.2)

theorem pairTraceWith_self {C D : Type*} [Fintype C]
    (A : Matrix (C × D) (C × D) ℂ) : pairTraceWith A A = pairTrace A := rfl

def crossingShuffle {C D : Type*} : Equiv.Perm (Four (C × D)) where
  toFun x := (((x.1.2.1,x.2.2.2),(x.1.1.1,x.2.1.2)),
    ((x.2.2.1,x.1.2.2),(x.2.1.1,x.1.1.2)))
  invFun x := (((x.1.2.1,x.2.2.2),(x.1.1.1,x.2.1.2)),
    ((x.2.2.1,x.1.2.2),(x.2.1.1,x.1.1.2)))
  left_inv x := by rcases x with ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,⟨⟨_,_⟩,⟨_,_⟩⟩⟩; rfl
  right_inv x := by rcases x with ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,⟨⟨_,_⟩,⟨_,_⟩⟩⟩; rfl

def crossingFour {C D : Type*} [Fintype C] [Fintype D]
    (A B C' D' : Matrix (C × D) (C × D) ℂ) : ℂ :=
  ∑ x : Four (C × D), fourTensor A B C' D' x (crossingShuffle x)

private def crossingIndex {C D : Type*} :
    Four (C × D) ≃ ((D × D) × ((D × D) × Four C)) where
  toFun x := ((x.1.1.2,x.1.2.2), ((x.2.2.2,x.2.1.2),
    ((x.1.1.1,x.1.2.1),(x.2.2.1,x.2.1.1))))
  invFun x := (((x.2.2.1.1,x.1.1),(x.2.2.1.2,x.1.2)),
    ((x.2.2.2.2,x.2.1.2),(x.2.2.2.1,x.2.1.1)))
  left_inv x := by rcases x with ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,⟨⟨_,_⟩,⟨_,_⟩⟩⟩; rfl
  right_inv x := by rcases x with ⟨⟨_,_⟩,⟨⟨_,_⟩,⟨⟨_,_⟩,⟨_,_⟩⟩⟩⟩; rfl

private theorem pairTrace_product_trace {C D : Type*} [Fintype C] [Fintype D]
    (A B C' D' : Matrix (C × D) (C × D) ℂ) :
    Matrix.trace (pairTraceWith A B * pairTraceWith D' C') =
      ∑ x : (D × D) × ((D × D) × Four C),
        (A (x.2.2.1.1,x.1.1) (x.2.2.1.2,x.2.1.1) *
          B (x.2.2.1.2,x.1.2) (x.2.2.1.1,x.2.1.2)) *
        (D' (x.2.2.2.1,x.2.1.1) (x.2.2.2.2,x.1.1) *
          C' (x.2.2.2.2,x.2.1.2) (x.2.2.2.1,x.1.2)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    pairTraceWith, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]

/-- The crossing permutation trace equals a product of the actual open
two-cycle matrices. All four factors may be different. -/
theorem crossingFour_eq_pairTrace {C D : Type*} [Fintype C] [Fintype D]
    (A B C' D' : Matrix (C × D) (C × D) ℂ) :
    crossingFour A B C' D' =
      Matrix.trace (pairTraceWith A B * pairTraceWith D' C') := by
  unfold crossingFour
  rw [← Equiv.sum_comp crossingIndex.symm]
  rw [pairTrace_product_trace]
  apply Finset.sum_congr rfl
  intro x _
  simp only [fourTensor, crossingIndex, crossingShuffle,
    Equiv.coe_fn_mk, Equiv.symm_mk]
  ring

def fourWord {X : Type*} (x : Four X) : Fin 4 → X :=
  Fin.cons x.1.1 (Fin.cons x.1.2 (Fin.cons x.2.1 (Fin.cons x.2.2 Fin.elim0)))

def fourWordEquiv {X : Type*} : Four X ≃ (Fin 4 → X) where
  toFun := fourWord
  invFun f := ((f 0,f 1),(f 2,f 3))
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

def pairPerm : Equiv.Perm (Fin 4) := ObservationCodedObservation.terminalPerm 0

private def crossIndex : Fin 4 → Fin 4 :=
  Fin.cons 3 (Fin.cons 2 (Fin.cons 1 (Fin.cons 0 Fin.elim0)))

def crossPerm : Equiv.Perm (Fin 4) where
  toFun := crossIndex
  invFun := crossIndex
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def groupThree {A B C D : Type*} : FourBasis A B C D ≃ (((A × B) × C) × D) where
  toFun x := ((x.1,x.2.1),x.2.2)
  invFun x := (x.1.1,(x.1.2,x.2))
  left_inv _ := rfl
  right_inv _ := rfl

def groupThreeView {A B C D : Type*}
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    Matrix (((A × B) × C) × D) (((A × B) × C) × D) ℂ :=
  Matrix.reindex groupThree groupThree W

private def groupedFourAssignment {A B C D : Type*} :
    Four (((A × B) × C) × D) ≃ (Fin 4 → FourBasis A B C D) where
  toFun x i := groupThree.symm (fourWord x i)
  invFun f := ((groupThree (f 0),groupThree (f 1)),
    (groupThree (f 2),groupThree (f 3)))
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

/-- The four-party crossing test is the literal trace of the open
two-cycle operator over the combined A,B,C indices. -/
theorem fourContraction_crossing_eq {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    fourContraction W pairPerm pairPerm pairPerm crossPerm =
      Matrix.trace (pairTrace (groupThreeView W) * pairTrace (groupThreeView W)) := by
  let : DecidableEq (Fin 4) := fun a b => Classical.propDecidable (a = b)
  rw [← pairTraceWith_self, ← crossingFour_eq_pairTrace]
  unfold fourContraction crossingFour
  rw [← Equiv.sum_comp groupedFourAssignment]
  apply Finset.sum_congr rfl
  intro x _
  simp [groupedFourAssignment, fourWord, Fin.prod_univ_succ, pairPerm, crossPerm,
    crossIndex, fourTensor, crossingShuffle,
    groupThreeView, Matrix.reindex, Matrix.submatrix, groupThree]
  rfl

end Extensions.ObservationCrossingMomentTrace
