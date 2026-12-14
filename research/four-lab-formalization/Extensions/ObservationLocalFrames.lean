import Extensions.ObservationTensorHaar
import Extensions.ObservationFourContraction
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Actual four-party collective frames and their independent Haar average

Each laboratory draws its own unitary, independently, and reuses that
unitary on every copy. The joint matrix retains all four laboratories.
Products of local copy permutations commute with this physical action.
Their exact trace pairings are preserved by the matrix-valued integral
against the product of the four normalized Haar probability measures.
-/

open Finset Matrix MeasureTheory
open scoped Classical Kronecker Matrix.Norms.Elementwise
noncomputable section

namespace Extensions.ObservationLocalFrames

open ObservationTensorInvariant ObservationTensorBlocks ObservationTensorHaar
open ObservationUnitaryHaar
open ObservationFourContraction

variable {M A B C D : Type*}

/-- The complete copied joint density matrix, with no index traced out. -/
def fourCopies [Fintype M]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ :=
  fun x y => ∏ i : M, W ((x.1.1 i,x.1.2 i),(x.2.1 i,x.2.2 i))
    ((y.1.1 i,y.1.2 i),(y.2.1 i,y.2.2 i))

theorem fourCopies_eq_reindex [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    fourCopies (M := M) W = Matrix.reindex groupFourCopies groupFourCopies
      (tensorPower (I := M) W) := rfl

/-- The actual local permutation observable on the four copied laboratories. -/
def copyObservable [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (πA πB πC πD : Equiv.Perm M) :
    Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ :=
  (copyPerm (H := A) πA ⊗ₖ copyPerm (H := B) πB) ⊗ₖ
    (copyPerm (H := C) πC ⊗ₖ copyPerm (H := D) πD)

def permuteGrouped (πA πB πC πD : Equiv.Perm M)
    (x : Grouped M A B C D) : Grouped M A B C D :=
  ((fun i => x.1.1 (πA i), fun i => x.1.2 (πB i)),
    (fun i => x.2.1 (πC i), fun i => x.2.2 (πD i)))

theorem copyObservable_apply [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (πA πB πC πD : Equiv.Perm M) (x y : Grouped M A B C D) :
    copyObservable πA πB πC πD x y =
      if x = permuteGrouped πA πB πC πD y then 1 else 0 := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases y with ⟨⟨a',b'⟩,⟨c',d'⟩⟩
  simp only [copyObservable, Matrix.kronecker_apply, copyPerm, permuteGrouped,
    Prod.ext_iff]
  split_ifs <;> simp_all

theorem mul_copyObservable [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (πA πB πC πD : Equiv.Perm M)
    (X : Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ)
    (x y : Grouped M A B C D) :
    (X * copyObservable (A := A) (B := B) (C := C) (D := D) πA πB πC πD) x y =
      X x (permuteGrouped πA πB πC πD y) := by
  simp [Matrix.mul_apply, copyObservable_apply]

/-- Exact orientation and regrouping bridge from the actual observable trace
to the manuscript's entrywise contraction. -/
theorem trace_copyObservable_fourCopies
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (πA πB πC πD : Equiv.Perm M) :
    Matrix.trace (copyObservable πA πB πC πD * fourCopies W) =
      fourContraction W πA πB πC πD := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, mul_copyObservable]
  rw [← Equiv.sum_comp groupFourCopies
    (fun x : Grouped M A B C D => fourCopies W x (permuteGrouped πA πB πC πD x))]
  rfl

abbrev Frames (A B C D : Type*) [Fintype A] [Fintype B] [Fintype C] [Fintype D] :=
  (Matrix.unitaryGroup A ℂ × Matrix.unitaryGroup B ℂ) ×
    (Matrix.unitaryGroup C ℂ × Matrix.unitaryGroup D ℂ)

/-- Four independent normalized Haar laws, one for each actual laboratory. -/
def fourHaar (A B C D : Type*) [Fintype A] [Fintype B] [Fintype C] [Fintype D] :
    Measure (Frames A B C D) :=
  ((unitaryHaar A).prod (unitaryHaar B)).prod
    ((unitaryHaar C).prod (unitaryHaar D))

instance instProbabilityFourHaar [Fintype A] [Fintype B] [Fintype C] [Fintype D] :
    IsProbabilityMeasure (fourHaar A B C D) := by
  unfold fourHaar
  infer_instance

@[simp] theorem fourHaar_univ [Fintype A] [Fintype B] [Fintype C] [Fintype D] :
    fourHaar A B C D Set.univ = 1 := measure_univ

/-- Each of the four unitaries is used collectively on all copies of its lab. -/
def frameMatrix [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (U : Frames A B C D) :
    Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ :=
  (tensorPower (I := M) (U.1.1 : Matrix A A ℂ) ⊗ₖ
    tensorPower (I := M) (U.1.2 : Matrix B B ℂ)) ⊗ₖ
  (tensorPower (I := M) (U.2.1 : Matrix C C ℂ) ⊗ₖ
    tensorPower (I := M) (U.2.2 : Matrix D D ℂ))

theorem collective_star_mul [Fintype M] [Fintype A] (U : Matrix.unitaryGroup A ℂ) :
    (tensorPower (I := M) (U : Matrix A A ℂ))ᴴ * tensorPower U = 1 :=
  (tensorUnitary (I := M) U).property.1

theorem frameMatrix_star_mul
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (U : Frames A B C D) :
    (frameMatrix (M := M) U)ᴴ * frameMatrix U = 1 := by
  simp only [frameMatrix, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    collective_star_mul, Matrix.one_kronecker_one]

/-- A product of local copy permutations commutes with the four independent
physical collective frames, with no frame restriction or dimension premise. -/
theorem copyObservable_commute_frameMatrix
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (πA πB πC πD : Equiv.Perm M) (U : Frames A B C D) :
    Commute (copyObservable (A := A) (B := B) (C := C) (D := D) πA πB πC πD)
      (frameMatrix U) := by
  change copyObservable πA πB πC πD * frameMatrix U =
    frameMatrix U * copyObservable πA πB πC πD
  simp only [copyObservable, frameMatrix, ← Matrix.mul_kronecker_mul]
  rw [(copyPerm_commute_tensorPower πA (U.1.1 : Matrix A A ℂ)).eq,
    (copyPerm_commute_tensorPower πB (U.1.2 : Matrix B B ℂ)).eq,
    (copyPerm_commute_tensorPower πC (U.2.1 : Matrix C C ℂ)).eq,
    (copyPerm_commute_tensorPower πD (U.2.2 : Matrix D D ℂ)).eq]

def frameConjugate [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (U : Frames A B C D)
    (X : Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ) :
    Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ :=
  frameMatrix U * X * (frameMatrix U)ᴴ

theorem trace_copyObservable_frameConjugate
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (πA πB πC πD : Equiv.Perm M) (U : Frames A B C D)
    (X : Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ) :
    Matrix.trace (copyObservable πA πB πC πD * frameConjugate U X) =
      Matrix.trace (copyObservable πA πB πC πD * X) := by
  let P := copyObservable (A := A) (B := B) (C := C) (D := D) πA πB πC πD
  let Q := frameMatrix (M := M) U
  have hQ : Qᴴ * Q = 1 := frameMatrix_star_mul U
  have hc : P * Q = Q * P := (copyObservable_commute_frameMatrix πA πB πC πD U).eq
  change Matrix.trace (P * (Q * X * Qᴴ)) = Matrix.trace (P * X)
  calc
    _ = Matrix.trace ((P * Q * X) * Qᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Qᴴ * (P * Q * X)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (P * X) := by
      rw [hc]
      simp only [← Matrix.mul_assoc, hQ, Matrix.one_mul]

local instance matrixContinuousENorm {P Q : Type*} [Fintype P] [Fintype Q] :
    ContinuousENorm (Matrix P Q ℂ) := SeminormedAddGroup.toContinuousENorm

local instance matrixSecondCountable {P Q : Type*} [Fintype P] [Fintype Q] :
    SecondCountableTopology (Matrix P Q ℂ) :=
  inferInstanceAs (SecondCountableTopology (P → Q → ℂ))

local instance unitarySecondCountable {P : Type*} [Fintype P] :
    SecondCountableTopology (Matrix.unitaryGroup P ℂ) :=
  TopologicalSpace.secondCountableTopology_induced
    (Matrix.unitaryGroup P ℂ) (Matrix P P ℂ) Subtype.val

theorem continuous_frameMatrix
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D] :
    Continuous (fun U : Frames A B C D => frameMatrix (M := M) U) := by
  have hA : Continuous (fun U : Frames A B C D =>
      tensorPower (I := M) (U.1.1 : Matrix A A ℂ)) :=
    continuous_collective.comp (continuous_fst.comp continuous_fst)
  have hB : Continuous (fun U : Frames A B C D =>
      tensorPower (I := M) (U.1.2 : Matrix B B ℂ)) :=
    continuous_collective.comp (continuous_snd.comp continuous_fst)
  have hC : Continuous (fun U : Frames A B C D =>
      tensorPower (I := M) (U.2.1 : Matrix C C ℂ)) :=
    continuous_collective.comp (continuous_fst.comp continuous_snd)
  have hD : Continuous (fun U : Frames A B C D =>
      tensorPower (I := M) (U.2.2 : Matrix D D ℂ)) :=
    continuous_collective.comp (continuous_snd.comp continuous_snd)
  apply _root_.continuous_matrix
  intro x y
  simp only [frameMatrix, Matrix.kroneckerMap_apply]
  exact ((hA.matrix_elem x.1.1 y.1.1).mul (hB.matrix_elem x.1.2 y.1.2)).mul
    ((hC.matrix_elem x.2.1 y.2.1).mul (hD.matrix_elem x.2.2 y.2.2))

theorem continuous_frameConjugate
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (X : Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ) :
    Continuous (fun U : Frames A B C D => frameConjugate U X) :=
  (continuous_frameMatrix.matrix_mul continuous_const).matrix_mul
    continuous_frameMatrix.matrix_conjTranspose

/-- Integrability is established from continuity on the compact product group;
the integral cannot obtain a vacuous zero from a failed integrability premise. -/
theorem integrable_frameConjugate
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (X : Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ) :
    Integrable (fun U : Frames A B C D => frameConjugate U X) (fourHaar A B C D) := by
  exact integrableOn_univ.mp
    ((continuous_frameConjugate X).continuousOn.integrableOn_compact
      (μ := fourHaar A B C D) isCompact_univ)

/-- Actual product-Haar averaging of a complete grouped-copy matrix. -/
def fourAverage [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (X : Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ) :
    Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ :=
  ∫ U : Frames A B C D, frameConjugate U X ∂fourHaar A B C D

theorem trace_copyObservable_fourAverage
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (πA πB πC πD : Equiv.Perm M)
    (X : Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ) :
    Matrix.trace (copyObservable πA πB πC πD * fourAverage X) =
      Matrix.trace (copyObservable πA πB πC πD * X) := by
  let L := (tracePairing
    (copyObservable (A := A) (B := B) (C := C) (D := D) πA πB πC πD)).toContinuousLinearMap
  calc
    _ = L (∫ U : Frames A B C D, frameConjugate U X ∂fourHaar A B C D) := rfl
    _ = ∫ U : Frames A B C D, L (frameConjugate U X) ∂fourHaar A B C D :=
      (L.integral_comp_comm (integrable_frameConjugate X)).symm
    _ = ∫ _U : Frames A B C D, Matrix.trace (copyObservable πA πB πC πD * X)
        ∂fourHaar A B C D := by
      apply integral_congr_ae
      filter_upwards [] with U
      exact trace_copyObservable_frameConjugate πA πB πC πD U X
    _ = Matrix.trace (copyObservable πA πB πC πD * X) := by simp

/-- The actual experiment with independent persistent frames at all four labs. -/
def fourTwirl [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ :=
  fourAverage (fourCopies W)

theorem trace_copyObservable_fourTwirl
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (πA πB πC πD : Equiv.Perm M) :
    Matrix.trace (copyObservable πA πB πC πD * fourTwirl W) =
      fourContraction W πA πB πC πD := by
  rw [fourTwirl, trace_copyObservable_fourAverage, trace_copyObservable_fourCopies]

/-- A proved difference of the literal permutation contractions establishes a
difference of the actual four-independent-frame averaged quantum matrices. -/
theorem fourTwirl_ne_of_contraction_ne
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W V : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (πA πB πC πD : Equiv.Perm M)
    (h : fourContraction W πA πB πC πD ≠ fourContraction V πA πB πC πD) :
    fourTwirl (M := M) W ≠ fourTwirl V := by
  intro he
  apply h
  rw [← trace_copyObservable_fourTwirl, ← trace_copyObservable_fourTwirl, he]

#print axioms Extensions.ObservationLocalFrames.trace_copyObservable_fourTwirl
#print axioms Extensions.ObservationLocalFrames.fourTwirl_ne_of_contraction_ne

end Extensions.ObservationLocalFrames
