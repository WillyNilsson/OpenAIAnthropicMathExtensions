import Extensions.ObservationFiniteLOCC
import Extensions.ObservationLabeledCover

/-!
# A complete local reset protocol attaining the product-state Bell overlap

Each party measures its entire input in the fixed basis and prepares the
zero output word.  Every outcome is retained in the unconditional channel.
The protocol is built from the actual finite local-instrument constructors;
its completeness and exact output are proved from matrix units.
-/

open Matrix Finset
open scoped Classical ComplexOrder MatrixOrder Kronecker
noncomputable section

namespace Extensions.ObservationResetProtocol

open BellCompletion BellChannelInput ObservationCodedOperators ObservationCodedFidelity
open ObservationLabeledCover ObservationLocalOperations ObservationFiniteLOCC

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

/-- One local measurement-and-prepare branch, with a fixed zero output word. -/
def resetKraus (a : A) : Matrix (Bits I) A ℂ := Matrix.single 0 a 1

theorem resetKraus_complete :
    (∑ a : A, (resetKraus (I := I) a)ᴴ * resetKraus a) = 1 := by
  simp only [resetKraus, Matrix.conjTranspose_single, star_one,
    Matrix.single_mul_single_same, one_mul]
  exact Matrix.sum_single_one

/-- Once the right output has been reset, reset the left input as well. -/
def afterRight : Mat (A × Bits I) →ₗ[ℂ] Mat (Bits I × Bits I) :=
  leftStep (resetKraus (I := I) (A := A)) (fun _ => LinearMap.id)

/-- The complete two-step local protocol, retaining all input basis outcomes. -/
def resetMap : Mat (A × B) →ₗ[ℂ] Mat (Bits I × Bits I) :=
  rightStep (resetKraus (I := I) (A := B))
    (fun _ => afterRight (I := I) (A := A))

theorem resetMap_finiteLOCC : FiniteLOCC (resetMap (I := I) (A := A) (B := B)) := by
  apply FiniteLOCC.right _ resetKraus_complete
  intro b
  exact FiniteLOCC.left _ resetKraus_complete _ (fun _ => .done)

/-- The fixed product output is the projector onto the two zero words. -/
def productZero : Mat (Bits I × Bits I) := Matrix.single (0, 0) (0, 0) 1

theorem resetMap_apply_kraus (X : Mat (A × B)) :
    resetMap (I := I) X = ∑ b : B, ∑ a : A,
      (resetKraus a ⊗ₖ resetKraus b) * X * (resetKraus a ⊗ₖ resetKraus b)ᴴ := by
  simp only [resetMap, afterRight, rightStep, leftStep, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.id_apply, sandwich_apply]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  have he : (resetKraus (I := I) a ⊗ₖ (1 : Mat (Bits I))) *
      ((1 : Mat A) ⊗ₖ resetKraus (I := I) b) = resetKraus a ⊗ₖ resetKraus b := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [← he, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The unconditional output is exactly the input trace times the product
projector, for every matrix, before any normalization assumption. -/
theorem resetMap_apply (X : Mat (A × B)) :
    resetMap (I := I) X = Matrix.trace X • productZero := by
  rw [resetMap_apply_kraus]
  simp only [resetKraus, Matrix.single_kronecker_single, one_mul,
    Matrix.conjTranspose_single, star_one, Matrix.single_mul_mul_single, mul_one]
  have ht : (∑ b : B, ∑ a : A, X (a, b) (a, b)) = Matrix.trace X := by
    rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  ext x y
  by_cases h : (0, 0) = x ∧ (0, 0) = y <;>
    simp [Matrix.sum_apply, Matrix.single_apply, productZero, h, ht]

theorem resetMap_apply_of_trace_one (X : Mat (A × B)) (hX : Matrix.trace X = 1) :
    resetMap (I := I) X = productZero := by
  rw [resetMap_apply, hX, one_smul]

theorem productZero_bellOverlap :
    bellOverlap (productZero (I := I)) = 1 / (Fintype.card (Bits I) : ℝ) := by
  have hu : Matrix.trace
      (Matrix.vecMulVec (bellVector : Bits I × Bits I → ℂ) (star bellVector) *
        productZero (I := I)) = 1 := by
    rw [productZero, Matrix.trace_mul_single]
    simp [Matrix.vecMulVec_apply, bellVector]
  rw [bellOverlap_eq_rt, bell, Matrix.smul_mul, Third.rt, Matrix.trace_smul]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [hu]
  simp only [Complex.one_re, mul_one, one_div]

/-- The exact achievable lower baseline on every normalized input.  The
channel above belongs to the actual finite adaptive local grammar. -/
theorem resetMap_bellOverlap (X : Mat (A × B)) (hX : Matrix.trace X = 1) :
    bellOverlap (resetMap (I := I) X) = 1 / (Fintype.card (Bits I) : ℝ) := by
  rw [resetMap_apply_of_trace_one X hX, productZero_bellOverlap]

#print axioms Extensions.ObservationResetProtocol.resetMap_finiteLOCC
#print axioms Extensions.ObservationResetProtocol.resetMap_apply
#print axioms Extensions.ObservationResetProtocol.resetMap_bellOverlap

end Extensions.ObservationResetProtocol
