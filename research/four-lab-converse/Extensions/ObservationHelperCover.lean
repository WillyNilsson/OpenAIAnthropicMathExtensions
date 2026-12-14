import Extensions.ObservationCodedWitness
import Extensions.RepetitionPolar

/-!
# Positive covers for the actual coded helper partial transposes

For each active code coordinate, partial transposition replaces the data
swap by the unnormalized Bell projector.  Removing the two flag signs
therefore leaves a positive matrix: identity on the flags tensored with
that data projector.  An inactive coordinate contributes the full identity.

The definitions and identities below keep the actual C-by-D laboratory
basis.  The finite coordinate tensor is regrouped explicitly, and its
positivity uses the immutable finite-product library.  No code-rank,
normalization, or positive-cover hypothesis is assumed.
-/

open Finset Matrix
open scoped Classical Kronecker MatrixOrder ComplexOrder
noncomputable section

namespace Extensions.ObservationHelperCover

open ObservationCodedOperators ObservationCodedWitness ObservationTensorBlocks

/-- Separate the two flag bits from the two data bits without changing them. -/
def flagsData : (LocalHelper × LocalHelper) ≃ ((Bit × Bit) × (Bit × Bit)) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv x := by rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  right_inv x := by rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

def flagSigns : Matrix (Bit × Bit) (Bit × Bit) ℂ :=
  Matrix.diagonal (fun x => sign x.1 * sign x.2)

/-- The active coordinate has flag identity and the unnormalized data Bell
projector, expressed in the original laboratory basis. -/
def activeCover : Matrix (LocalHelper × LocalHelper) (LocalHelper × LocalHelper) ℂ :=
  ((1 : Matrix (Bit × Bit) (Bit × Bit) ℂ) ⊗ₖ dataBell).submatrix flagsData flagsData

/-- The inactive coordinate is the full sixteen-dimensional identity. -/
def localCover (z : Bit) :
    Matrix (LocalHelper × LocalHelper) (LocalHelper × LocalHelper) ℂ :=
  if z = 0 then 1 else activeCover

theorem dataBell_posSemidef : dataBell.PosSemidef := by
  let v : Bit × Bit → ℂ := fun x => if x.1 = x.2 then 1 else 0
  have hv : Matrix.vecMulVec v (star v) = dataBell := by
    ext x y
    by_cases hx : x.1 = x.2 <;> by_cases hy : y.1 = y.2 <;>
      simp [Matrix.vecMulVec_apply, v, dataBell, hx, hy]
  rw [← hv]
  exact Matrix.posSemidef_vecMulVec_self_star v

theorem activeCover_posSemidef : activeCover.PosSemidef :=
  ((Matrix.PosSemidef.one :
    (1 : Matrix (Bit × Bit) (Bit × Bit) ℂ).PosSemidef).kronecker
      dataBell_posSemidef).submatrix flagsData

theorem localCover_posSemidef (z : Bit) : (localCover z).PosSemidef := by
  by_cases hz : z = 0
  · simp only [localCover, if_pos hz]
    exact Matrix.PosSemidef.one
  · simp only [localCover, if_neg hz]
    exact activeCover_posSemidef

/-- The type-zero operator is exactly the signed flag diagonal and data identity. -/
theorem localOperator_false_eq :
    localOperator false =
      (flagSigns ⊗ₖ (1 : Matrix (Bit × Bit) (Bit × Bit) ℂ)).submatrix flagsData flagsData := by
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨e, f⟩, ⟨g, h⟩⟩
  simp [localOperator, localSwap, flagSigns, Matrix.kroneckerMap_apply,
    Matrix.submatrix, flagsData, Matrix.diagonal_apply, Matrix.one_apply,
    Prod.mk.injEq]
  aesop

/-- Literal partial transposition of the actual data swap. -/
theorem partialTranspose_localOperator_true :
    partialTransposeD (localOperator true) =
      (flagSigns ⊗ₖ dataBell).submatrix flagsData flagsData := by
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨e, f⟩, ⟨g, h⟩⟩
  simp [partialTransposeD, localOperator, localSwap, flagSigns, dataBell,
    Matrix.kroneckerMap_apply, Matrix.submatrix, flagsData,
    Matrix.diagonal_apply, Prod.mk.injEq]
  aesop

theorem partialTranspose_localPower_one (z : Bit) :
    partialTransposeD (localPower true z) = localPower false z * localCover z := by
  by_cases hz : z = 0
  · simp only [localPower, localCover, if_pos hz, partialTransposeD_one, Matrix.one_mul]
  · simp only [localPower, localCover, if_neg hz]
    rw [partialTranspose_localOperator_true, localOperator_false_eq, activeCover,
      Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul]

theorem localPower_zero_commute_cover (z : Bit) :
    Commute (localPower false z) (localCover z) := by
  change localPower false z * localCover z = localCover z * localPower false z
  by_cases hz : z = 0
  · simp only [localPower, localCover, if_pos hz]
  · simp only [localPower, localCover, if_neg hz]
    rw [localOperator_false_eq, activeCover, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]

theorem activeCover_trace : Matrix.trace activeCover = 8 := by
  have hp : Matrix.trace activeCover =
      Matrix.trace ((1 : Matrix (Bit × Bit) (Bit × Bit) ℂ) ⊗ₖ dataBell) :=
    Equiv.sum_comp flagsData (fun x =>
      ((1 : Matrix (Bit × Bit) (Bit × Bit) ℂ) ⊗ₖ dataBell) x x)
  rw [hp, Matrix.trace_kronecker, Matrix.trace_one, dataBell_trace]
  norm_num [Fintype.card_prod, ZMod.card]

theorem localCover_trace (z : Bit) :
    Matrix.trace (localCover z) = if z = 0 then 16 else 8 := by
  by_cases hz : z = 0
  · simp only [localCover, if_pos hz, Matrix.trace_one]
    norm_num [LocalHelper, Fintype.card_prod, ZMod.card]
  · simp only [localCover, if_neg hz, activeCover_trace]

variable {I J : Type} [Fintype I] [Fintype J]

/-- Regrouping the immutable coordinate product gives the physical C/D matrix. -/
theorem helperProduct_eq_productMatrix
    (X : J → Matrix (LocalHelper × LocalHelper) (LocalHelper × LocalHelper) ℂ) :
    helperProduct X = (RepetitionPolar.productMatrix X).submatrix
      (regroupCopies (I := J) (E := LocalHelper) (H := LocalHelper)).symm
      (regroupCopies (I := J) (E := LocalHelper) (H := LocalHelper)).symm := rfl

theorem helperProduct_posSemidef
    (X : J → Matrix (LocalHelper × LocalHelper) (LocalHelper × LocalHelper) ℂ)
    (hX : ∀ j, (X j).PosSemidef) : (helperProduct X).PosSemidef := by
  rw [helperProduct_eq_productMatrix]
  exact ((RepetitionPolar.productMatrix_nonneg X
    (fun j => (hX j).nonneg)).posSemidef).submatrix _

/-- Positive helper cover for the actual code word `Hᵀ u`, in laboratory order. -/
def helperCover (H : Matrix I J Bit) (u : Bits I) :
    Matrix (Helper J × Helper J) (Helper J × Helper J) ℂ :=
  helperProduct (fun j => localCover (codeWord H u j))

theorem helperCover_posSemidef (H : Matrix I J Bit) (u : Bits I) :
    (helperCover H u).PosSemidef :=
  helperProduct_posSemidef _ (fun j => localCover_posSemidef (codeWord H u j))

/-- Exact signed factorization of the partial transpose of the actual coded
type-one helper operator.  The positive factor is constructed above. -/
theorem partialTranspose_codedMatrix_one (H : Matrix I J Bit) (u : Bits I) :
    partialTransposeD (codedMatrix H true u) = codedMatrix H false u * helperCover H u := by
  change partialTransposeD (helperProduct (fun j => localPower true (codeWord H u j))) =
    helperProduct (fun j => localPower false (codeWord H u j)) *
      helperProduct (fun j => localCover (codeWord H u j))
  rw [partialTransposeD_helperProduct, ← helperProduct_mul]
  congr 1
  funext j
  exact partialTranspose_localPower_one _

theorem codedMatrix_zero_commute_helperCover (H : Matrix I J Bit) (u : Bits I) :
    Commute (codedMatrix H false u) (helperCover H u) := by
  change helperProduct (fun j => localPower false (codeWord H u j)) *
      helperProduct (fun j => localCover (codeWord H u j)) =
    helperProduct (fun j => localCover (codeWord H u j)) *
      helperProduct (fun j => localPower false (codeWord H u j))
  rw [← helperProduct_mul, ← helperProduct_mul]
  congr 1
  funext j
  exact (localPower_zero_commute_cover _).eq

/-- Exact unnormalized trace: an inactive coordinate contributes sixteen,
and an active coordinate contributes eight. -/
theorem helperCover_trace (H : Matrix I J Bit) (u : Bits I) :
    Matrix.trace (helperCover H u) =
      ∏ j, if codeWord H u j = 0 then (16 : ℂ) else 8 := by
  rw [helperCover, helperProduct_trace]
  simp only [localCover_trace]

theorem helperCover_trace_normalized (H : Matrix I J Bit) (u : Bits I) :
    Matrix.trace (helperCover H u) = (16 : ℂ) ^ Fintype.card J *
      ∏ j, if codeWord H u j = 0 then (1 : ℂ) else 1 / 2 := by
  rw [helperCover_trace]
  calc
    _ = ∏ j, (16 : ℂ) * (if codeWord H u j = 0 then (1 : ℂ) else 1 / 2) := by
      apply Finset.prod_congr rfl
      intro j _
      split_ifs <;> norm_num
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

/-- Real trace in the exact product-weight form used by the code average. -/
theorem helperCover_trace_re (H : Matrix I J Bit) (u : Bits I) :
    (Matrix.trace (helperCover H u)).re = (16 : ℝ) ^ Fintype.card J *
      ∏ j, if codeWord H u j = 0 then (1 : ℝ) else 1 / 2 := by
  have hr : Matrix.trace (helperCover H u) =
      (((16 : ℝ) ^ Fintype.card J *
        ∏ j, if codeWord H u j = 0 then (1 : ℝ) else 1 / 2 : ℝ) : ℂ) := by
    rw [helperCover_trace_normalized]
    push_cast
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    split_ifs <;> norm_num
  exact congrArg Complex.re hr

#print axioms Extensions.ObservationHelperCover.helperCover_posSemidef
#print axioms Extensions.ObservationHelperCover.partialTranspose_codedMatrix_one
#print axioms Extensions.ObservationHelperCover.codedMatrix_zero_commute_helperCover
#print axioms Extensions.ObservationHelperCover.helperCover_trace_re

end Extensions.ObservationHelperCover
