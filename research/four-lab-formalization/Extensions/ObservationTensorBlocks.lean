import Extensions.ObservationTensorInvariant
import Extensions.ObservationPermutation
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Open matrix blocks and actual helper conjugation

This module identifies the open permutation contractions with traces of
actual tensor-power matrix blocks.  It also identifies blockwise conjugation
with conjugation by the identity on the retained systems tensored with a
helper matrix.  These are the convention and physical-object bridges needed
to apply the collective-unitary invariant theorem to a Haar average.
-/

open Finset Matrix
open scoped Classical Kronecker

noncomputable section

namespace Extensions.ObservationTensorBlocks

open Extensions.ObservationTensorInvariant
open Extensions.ObservationPermutation

variable {I E H : Type*}

theorem tensorPower_conjTranspose [Fintype I] (A : Matrix H H ℂ) :
    (tensorPower (I := I) A)ᴴ = tensorPower Aᴴ := by
  ext x y
  simp [tensorPower, Matrix.conjTranspose_apply]

/-- A collective tensor power of an actual unitary is an actual unitary. -/
def tensorUnitary [Fintype I] [Fintype H] (U : Matrix.unitaryGroup H ℂ) :
    Matrix.unitaryGroup (I → H) ℂ := by
  refine ⟨tensorPower (U : Matrix H H ℂ), ?_⟩
  rw [Matrix.mem_unitaryGroup_iff']
  change (tensorPower (I := I) (U : Matrix H H ℂ))ᴴ * tensorPower U = 1
  rw [tensorPower_conjTranspose, ← tensorPower_mul]
  change tensorPower (I := I) (star (U : Matrix H H ℂ) * (U : Matrix H H ℂ)) = 1
  rw [U.property.1, tensorPower_one]

theorem tensorUnitary_val [Fintype I] [Fintype H] (U : Matrix.unitaryGroup H ℂ) :
    (tensorUnitary (I := I) U : Matrix (I → H) (I → H) ℂ) = tensorPower U := rfl

/-- Leave the environment row and column labels fixed, obtaining a helper
matrix.  Equality of all these blocks is equality of the whole matrix. -/
def matrixBlock (X : Matrix (E × H) (E × H) ℂ) (x y : E) : Matrix H H ℂ :=
  fun h g => X (x, h) (y, g)

/-- The helper block of the actual copied joint state, with every other-system
row and column index retained. -/
def copyBlock [Fintype I] (W : Matrix (E × H) (E × H) ℂ)
    (x y : I → E) : Matrix (I → H) (I → H) ℂ :=
  fun h g => ∏ i, W (x i, h i) (y i, g i)

/-- Regroup the copies as environment copies and helper copies. -/
def regroupCopies : (I → E × H) ≃ ((I → E) × (I → H)) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun f i := (f.1 i, f.2 i)
  left_inv f := by funext i; exact Prod.eta (f i)
  right_inv _ := rfl

/-- The full copied state in grouped indices, with no system discarded. -/
def jointCopyMatrix [Fintype I] (W : Matrix (E × H) (E × H) ℂ) :
    Matrix ((I → E) × (I → H)) ((I → E) × (I → H)) ℂ :=
  fun a b => copyBlock W a.1 b.1 a.2 b.2

theorem jointCopyMatrix_eq_reindex [Fintype I] (W : Matrix (E × H) (E × H) ℂ) :
    jointCopyMatrix (I := I) W =
      Matrix.reindex regroupCopies regroupCopies (tensorPower (I := I) W) := rfl

theorem matrixBlock_jointCopyMatrix [Fintype I]
    (W : Matrix (E × H) (E × H) ℂ) (x y : I → E) :
    matrixBlock (jointCopyMatrix W) x y = copyBlock W x y := rfl

theorem matrix_eq_of_blocks_eq (X Y : Matrix (E × H) (E × H) ℂ)
    (h : ∀ x y, matrixBlock X x y = matrixBlock Y x y) : X = Y := by
  ext ⟨x, i⟩ ⟨y, j⟩
  exact congrArg (fun M : Matrix H H ℂ => M i j) (h x y)

/-- The permutation trace has exactly the orientation of `openContraction`.
All environment indices stay free on both sides. -/
theorem trace_copyPerm_copyBlock [Fintype I] [Fintype H]
    (W : Matrix (E × H) (E × H) ℂ) (π : Equiv.Perm I) (x y : I → E) :
    Matrix.trace (copyPerm (H := H) π * copyBlock W x y) =
      openContraction W π x y := by
  rw [Matrix.trace_mul_comm]
  unfold Matrix.trace openContraction
  apply sum_congr rfl
  intro h _
  change (copyBlock W x y * copyPerm (H := H) π) h h = _
  rw [mul_copyPerm]
  rfl

/-- Two helper matrices act on each open environment block by ordinary
matrix multiplication.  This identity is valid without unitary assumptions. -/
theorem matrixBlock_helper_mul [Fintype E] [Fintype H]
    (A B : Matrix H H ℂ) (X : Matrix (E × H) (E × H) ℂ) (x y : E) :
    matrixBlock (((1 : Matrix E E ℂ) ⊗ₖ A) * X * ((1 : Matrix E E ℂ) ⊗ₖ B)) x y =
      A * matrixBlock X x y * B := by
  ext h g
  simp [matrixBlock, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, Finset.sum_ite_irrel]

/-- Physical helper conjugation is blockwise conjugation, with the identity
on the full retained environment. -/
theorem matrixBlock_helper_conj [Fintype E] [Fintype H]
    (U : Matrix H H ℂ) (X : Matrix (E × H) (E × H) ℂ) (x y : E) :
    matrixBlock (((1 : Matrix E E ℂ) ⊗ₖ U) * X * ((1 : Matrix E E ℂ) ⊗ₖ U)ᴴ) x y =
      U * matrixBlock X x y * Uᴴ := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  exact matrixBlock_helper_mul U Uᴴ X x y

end Extensions.ObservationTensorBlocks
