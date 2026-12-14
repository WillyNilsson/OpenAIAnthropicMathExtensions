import Extensions.ObservationTensorBlocks
import Extensions.ObservationUnitaryHaar
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Actual collective-unitary Haar averaging

The measure here is the normalized Haar measure of the actual finite matrix
unitary group.  A single unitary on the entire helper is used at every copy.
The joint average is a matrix-valued integral of actual conjugations by the
identity on the retained systems tensored with that collective unitary.

Equal open permutation contractions imply equality of these complete joint
Haar averages in the stable range.  No invariant-theory or twirl formula is
assumed in the final endpoint.
-/

open Finset Matrix MeasureTheory
open scoped Classical Kronecker Matrix.Norms.Elementwise

noncomputable section

namespace Extensions.ObservationTensorHaar

open Extensions.ObservationTensorInvariant
open Extensions.ObservationTensorBlocks
open Extensions.ObservationPermutation
open Extensions.ObservationUnitaryHaar

variable {I E H N : Type*}

local instance matrixContinuousENorm {M N : Type*} [Fintype M] [Fintype N] :
    ContinuousENorm (Matrix M N ℂ) := SeminormedAddGroup.toContinuousENorm

/-- Matrix multiplication on both sides, as a complex linear map. -/
def sandwichLinear [Fintype N] (A B : Matrix N N ℂ) :
    Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ where
  toFun X := A * X * B
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp

/-- The permutation trace pairing, as a complex linear map. -/
def tracePairing [Fintype N] (P : Matrix N N ℂ) : Matrix N N ℂ →ₗ[ℂ] ℂ where
  toFun X := Matrix.trace (P * X)
  map_add' X Y := by simp [mul_add, Matrix.trace_add]
  map_smul' c X := by simp [Matrix.trace_smul]

/-- Extract one full helper block as a linear map. -/
def blockLinear (x y : E) :
    Matrix (E × H) (E × H) ℂ →ₗ[ℂ] Matrix H H ℂ where
  toFun X := matrixBlock X x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- One and the same helper unitary acts on every copy. -/
def conjugate [Fintype I] [Fintype H] (U : Matrix.unitaryGroup H ℂ)
    (X : Matrix (I → H) (I → H) ℂ) : Matrix (I → H) (I → H) ℂ :=
  tensorPower (U : Matrix H H ℂ) * X * (tensorPower (I := I) (U : Matrix H H ℂ))ᴴ

theorem continuous_collective [Fintype I] [Fintype H] :
    Continuous (fun U : Matrix.unitaryGroup H ℂ => tensorPower (I := I) (U : Matrix H H ℂ)) := by
  apply _root_.continuous_matrix
  intro x y
  unfold tensorPower
  exact continuous_finsetProd _ fun i _ => continuous_entry (x i) (y i)

theorem continuous_conjugate [Fintype I] [Fintype H]
    (X : Matrix (I → H) (I → H) ℂ) :
    Continuous (fun U : Matrix.unitaryGroup H ℂ => conjugate U X) := by
  exact (continuous_collective.matrix_mul continuous_const).matrix_mul
    continuous_collective.matrix_conjTranspose

theorem integrable_conjugate [Fintype I] [Fintype H]
    (X : Matrix (I → H) (I → H) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup H ℂ => conjugate U X) (unitaryHaar H) :=
  integrable_of_continuous (continuous_conjugate X)

/-- Haar average of a helper matrix under the collective representation. -/
def average [Fintype I] [Fintype H] (X : Matrix (I → H) (I → H) ℂ) :
    Matrix (I → H) (I → H) ℂ :=
  ∫ U : Matrix.unitaryGroup H ℂ, conjugate U X ∂unitaryHaar H

theorem conjugate_mul [Fintype I] [Fintype H]
    (V U : Matrix.unitaryGroup H ℂ) (X : Matrix (I → H) (I → H) ℂ) :
    conjugate (V * U) X = conjugate V (conjugate U X) := by
  simp [conjugate, tensorPower_mul, Matrix.mul_assoc]

/-- Left invariance of actual Haar measure makes the average invariant under
every actual collective helper unitary. -/
theorem average_invariant [Fintype I] [Fintype H]
    (V : Matrix.unitaryGroup H ℂ) (X : Matrix (I → H) (I → H) ℂ) :
    conjugate V (average X) = average X := by
  let L := (sandwichLinear (tensorPower (I := I) (V : Matrix H H ℂ))
    (tensorPower (I := I) (V : Matrix H H ℂ))ᴴ).toContinuousLinearMap
  calc
    conjugate V (average X) =
        L (∫ U : Matrix.unitaryGroup H ℂ, conjugate U X ∂unitaryHaar H) := rfl
    _ = ∫ U : Matrix.unitaryGroup H ℂ, L (conjugate U X) ∂unitaryHaar H :=
      (L.integral_comp_comm (integrable_conjugate X)).symm
    _ = ∫ U : Matrix.unitaryGroup H ℂ, conjugate (V * U) X ∂unitaryHaar H := by
      apply integral_congr_ae
      filter_upwards [] with U
      exact (conjugate_mul V U X).symm
    _ = average X := integral_mul_left (fun U : Matrix.unitaryGroup H ℂ => conjugate U X) V

theorem average_commute [Fintype I] [Fintype H]
    (X : Matrix (I → H) (I → H) ℂ) (U : Matrix.unitaryGroup H ℂ) :
    Commute (average X) (tensorPower (U : Matrix H H ℂ)) := by
  have hU : (tensorPower (I := I) (U : Matrix H H ℂ))ᴴ * tensorPower U = 1 :=
    (tensorUnitary (I := I) U).property.1
  have he := congrArg (fun M : Matrix (I → H) (I → H) ℂ =>
    M * tensorPower (I := I) (U : Matrix H H ℂ)) (average_invariant U X)
  simp only [conjugate, Matrix.mul_assoc, hU, Matrix.mul_one] at he
  exact he.symm

/-- Each copy-permutation trace is preserved by each individual collective
unitary conjugation, before averaging. -/
theorem trace_copyPerm_conjugate [Fintype I] [Fintype H]
    (π : Equiv.Perm I) (U : Matrix.unitaryGroup H ℂ)
    (X : Matrix (I → H) (I → H) ℂ) :
    Matrix.trace (copyPerm π * conjugate U X) = Matrix.trace (copyPerm π * X) := by
  let Q : Matrix (I → H) (I → H) ℂ := tensorPower (U : Matrix H H ℂ)
  have hQ : Qᴴ * Q = 1 := (tensorUnitary (I := I) U).property.1
  have hc : copyPerm (H := H) π * Q = Q * copyPerm π :=
    (copyPerm_commute_tensorPower π (U : Matrix H H ℂ)).eq
  change Matrix.trace (copyPerm π * (Q * X * Qᴴ)) = _
  calc
    Matrix.trace (copyPerm π * (Q * X * Qᴴ)) =
        Matrix.trace ((copyPerm π * Q * X) * Qᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Qᴴ * (copyPerm π * Q * X)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (copyPerm π * X) := by
      rw [hc]
      simp only [← Matrix.mul_assoc, hQ, Matrix.one_mul]

/-- Permutation traces are preserved by the normalized matrix Haar average. -/
theorem trace_copyPerm_average [Fintype I] [Fintype H]
    (π : Equiv.Perm I) (X : Matrix (I → H) (I → H) ℂ) :
    Matrix.trace (copyPerm π * average X) = Matrix.trace (copyPerm π * X) := by
  let L := (tracePairing (copyPerm (H := H) π)).toContinuousLinearMap
  calc
    Matrix.trace (copyPerm π * average X) =
        L (∫ U : Matrix.unitaryGroup H ℂ, conjugate U X ∂unitaryHaar H) := rfl
    _ = ∫ U : Matrix.unitaryGroup H ℂ, L (conjugate U X) ∂unitaryHaar H :=
      (L.integral_comp_comm (integrable_conjugate X)).symm
    _ = ∫ _U : Matrix.unitaryGroup H ℂ, Matrix.trace (copyPerm π * X) ∂unitaryHaar H := by
      apply integral_congr_ae
      filter_upwards [] with U
      exact trace_copyPerm_conjugate π U X
    _ = Matrix.trace (copyPerm π * X) := by simp

/-- The normalized actual Haar averages are determined by the permutation
traces, using the proved collective-unitary commutant characterization. -/
theorem average_eq_of_permTraces [Fintype I] [Fintype H]
    (X Y : Matrix (I → H) (I → H) ℂ) (hdim : Fintype.card I ≤ Fintype.card H)
    (htrace : ∀ π : Equiv.Perm I, Matrix.trace (copyPerm π * X) =
      Matrix.trace (copyPerm π * Y)) : average X = average Y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_commute_unitary_of_perm_trace_zero hdim
  · intro U
    exact (average_commute X U).sub_left (average_commute Y U)
  · intro π
    rw [mul_sub, Matrix.trace_sub, trace_copyPerm_average, trace_copyPerm_average, htrace,
      sub_self]

/-- Actual conjugation of the complete copied joint matrix. The retained
systems carry the identity and the whole helper carries the same-U power. -/
def jointConjugate [Fintype I] [Fintype E] [Fintype H]
    (U : Matrix.unitaryGroup H ℂ) (W : Matrix (E × H) (E × H) ℂ) :
    Matrix ((I → E) × (I → H)) ((I → E) × (I → H)) ℂ :=
  let Q := (1 : Matrix (I → E) (I → E) ℂ) ⊗ₖ tensorPower (I := I) (U : Matrix H H ℂ)
  Q * jointCopyMatrix (I := I) W * Qᴴ

theorem continuous_jointConjugate [Fintype I] [Fintype E] [Fintype H]
    (W : Matrix (E × H) (E × H) ℂ) :
    Continuous (fun U : Matrix.unitaryGroup H ℂ => jointConjugate (I := I) U W) := by
  have hQ : Continuous (fun U : Matrix.unitaryGroup H ℂ =>
      (1 : Matrix (I → E) (I → E) ℂ) ⊗ₖ tensorPower (I := I) (U : Matrix H H ℂ)) := by
    apply _root_.continuous_matrix
    intro a b
    simp only [Matrix.kroneckerMap_apply]
    exact continuous_const.mul (continuous_collective.matrix_elem a.2 b.2)
  exact (hQ.matrix_mul continuous_const).matrix_mul hQ.matrix_conjTranspose

theorem integrable_jointConjugate [Fintype I] [Fintype E] [Fintype H]
    (W : Matrix (E × H) (E × H) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup H ℂ => jointConjugate (I := I) U W)
      (unitaryHaar H) :=
  integrable_of_continuous (continuous_jointConjugate W)

/-- The full matrix-valued Haar average of the copied joint state. This uses
the actual probability Haar measure and discards no environment system. -/
def jointTwirl [Fintype I] [Fintype E] [Fintype H]
    (W : Matrix (E × H) (E × H) ℂ) :
    Matrix ((I → E) × (I → H)) ((I → E) × (I → H)) ℂ :=
  ∫ U : Matrix.unitaryGroup H ℂ, jointConjugate (I := I) U W ∂unitaryHaar H

theorem matrixBlock_jointConjugate [Fintype I] [Fintype E] [Fintype H]
    (U : Matrix.unitaryGroup H ℂ) (W : Matrix (E × H) (E × H) ℂ) (x y : I → E) :
    matrixBlock (jointConjugate U W) x y = conjugate U (copyBlock W x y) := by
  ext h g
  simp [matrixBlock, jointConjugate, conjugate, jointCopyMatrix,
    Matrix.conjTranspose_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite, ite_mul,
    Finset.sum_ite_irrel]

/-- A block of the actual full joint Haar integral is the corresponding
helper-block average. This follows by continuous linearity of extraction. -/
theorem matrixBlock_jointTwirl [Fintype I] [Fintype E] [Fintype H]
    (W : Matrix (E × H) (E × H) ℂ) (x y : I → E) :
    matrixBlock (jointTwirl W) x y = average (copyBlock W x y) := by
  let L := (blockLinear (H := I → H) x y).toContinuousLinearMap
  calc
    matrixBlock (jointTwirl W) x y =
        L (∫ U : Matrix.unitaryGroup H ℂ, jointConjugate (I := I) U W ∂unitaryHaar H) := rfl
    _ = ∫ U : Matrix.unitaryGroup H ℂ, L (jointConjugate (I := I) U W) ∂unitaryHaar H :=
      (L.integral_comp_comm (integrable_jointConjugate W)).symm
    _ = average (copyBlock W x y) := by
      apply integral_congr_ae
      filter_upwards [] with U
      exact matrixBlock_jointConjugate U W x y

/-- Equality of every actual open permutation contraction implies equality
of the entire actual Haar-averaged joint matrices in the stable range.

The single unitary is drawn on the whole helper and repeated across copies;
the full environment remains in the output indices. The dimension condition
is discharged for the rational labelled construction in its physical wrapper. -/
theorem jointTwirl_eq_of_openContractions [Fintype I] [Fintype E] [Fintype H]
    (W0 W1 : Matrix (E × H) (E × H) ℂ)
    (hdim : Fintype.card I ≤ Fintype.card H)
    (h : ∀ π : Equiv.Perm I, openContraction W0 π = openContraction W1 π) :
    jointTwirl (I := I) W0 = jointTwirl W1 := by
  apply matrix_eq_of_blocks_eq
  intro x y
  rw [matrixBlock_jointTwirl, matrixBlock_jointTwirl]
  apply average_eq_of_permTraces _ _ hdim
  intro π
  rw [trace_copyPerm_copyBlock, trace_copyPerm_copyBlock]
  exact congrArg (fun M : Matrix (I → E) (I → E) ℂ => M x y) (h π)

end Extensions.ObservationTensorHaar
