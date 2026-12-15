import Extensions.ObservationLocalFrames
import Extensions.ObservationCodedLabels
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A helper-only Haar equality implies four-frame equality

This is an identity of the actual matrix-valued Haar integrals.  Regrouping
retains all systems, and Fubini evaluates the product Haar law by averaging
over C first.  No density, dimension, invariance, or stable-range premise is
needed: the implication holds for arbitrary finite complex matrices.
-/

open Finset Matrix MeasureTheory
open scoped Classical Kronecker Matrix.Norms.Elementwise

noncomputable section

namespace Extensions.ObservationFourFrameReduction

open ObservationFourContraction ObservationLocalFrames
open ObservationTensorInvariant ObservationTensorBlocks ObservationTensorHaar
open ObservationUnitaryHaar

variable {M A B C D : Type*}

/-- Put A, B and D in the retained register and C in the helper register. -/
def helperPack : FourBasis A B C D ≃ (((A × B) × D) × C) where
  toFun x := ((x.1, x.2.2), x.2.1)
  invFun x := (x.1.1, (x.2, x.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The same four-party matrix in the retained/helper coordinate system. -/
def fourHelperView (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    Matrix (((A × B) × D) × C) (((A × B) × D) × C) ℂ :=
  W.submatrix helperPack.symm helperPack.symm

/-- The complete copied indices, regrouped without a partial trace. -/
def groupedHelperPack : Grouped M A B C D ≃ ((M → (A × B) × D) × (M → C)) where
  toFun x := (fun i => ((x.1.1 i, x.1.2 i), x.2.2 i), x.2.1)
  invFun x := ((fun i => (x.1 i).1.1, fun i => (x.1 i).1.2),
    (x.2, fun i => (x.1 i).2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Basis transport of the entire helper-averaged matrix back to four labs. -/
def regroup :
    Matrix ((M → (A × B) × D) × (M → C)) ((M → (A × B) × D) × (M → C)) ℂ →ₗ[ℂ]
      Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ where
  toFun X := X.submatrix groupedHelperPack groupedHelperPack
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem regroup_jointCopyMatrix [Fintype M]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    regroup (jointCopyMatrix (I := M) (fourHelperView W)) = fourCopies W := rfl

section Finite

variable [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]

-- Match the abstract retained-index instance in `jointConjugate`.
local instance retainedDecidableEq : DecidableEq ((A × B) × D) := Classical.decEq _

local instance matrixContinuousENorm {P Q : Type*} [Fintype P] [Fintype Q] :
    ContinuousENorm (Matrix P Q ℂ) := SeminormedAddGroup.toContinuousENorm

local instance matrixSecondCountable {P Q : Type*} [Fintype P] [Fintype Q] :
    SecondCountableTopology (Matrix P Q ℂ) :=
  inferInstanceAs (SecondCountableTopology (P → Q → ℂ))

local instance unitarySecondCountable {P : Type*} [Fintype P] :
    SecondCountableTopology (Matrix.unitaryGroup P ℂ) :=
  TopologicalSpace.secondCountableTopology_induced
    (Matrix.unitaryGroup P ℂ) (Matrix P P ℂ) Subtype.val

theorem regroup_mul
    (X Y : Matrix ((M → (A × B) × D) × (M → C))
      ((M → (A × B) × D) × (M → C)) ℂ) :
    regroup (X * Y) = regroup X * regroup Y :=
  (Matrix.submatrix_mul_equiv X Y groupedHelperPack groupedHelperPack
    groupedHelperPack).symm

omit [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem regroup_conjTranspose
    (X : Matrix ((M → (A × B) × D) × (M → C))
      ((M → (A × B) × D) × (M → C)) ℂ) :
    regroup Xᴴ = (regroup X)ᴴ :=
  (Matrix.conjTranspose_submatrix X groupedHelperPack groupedHelperPack).symm

theorem regroup_helperAction (U : Matrix.unitaryGroup C ℂ) :
    regroup ((1 : Matrix (M → (A × B) × D) (M → (A × B) × D) ℂ) ⊗ₖ
      tensorPower (I := M) (U : Matrix C C ℂ)) =
      frameMatrix (M := M) ((1, 1), (U, 1)) := by
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  have he : (fun i => ((a i, b i), d i)) = (fun i => ((a' i, b' i), d' i)) ↔
      a = a' ∧ b = b' ∧ d = d' := by
    constructor
    · intro h
      exact ⟨congrArg (fun x i => (x i).1.1) h,
        congrArg (fun x i => (x i).1.2) h, congrArg (fun x i => (x i).2) h⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  simp only [regroup, LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply,
    groupedHelperPack, Equiv.coe_fn_mk, Matrix.kronecker_apply,
    frameMatrix, Submonoid.coe_one, tensorPower_one, Matrix.one_apply, he]
  split_ifs <;> simp_all

/-- A C-only physical conjugation, transported back, is literally the
four-frame conjugation with identity frames at A, B and D. -/
theorem regroup_jointConjugate (U : Matrix.unitaryGroup C ℂ)
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    regroup (jointConjugate (I := M) U (fourHelperView W)) =
      frameConjugate ((1, 1), (U, 1)) (fourCopies (M := M) W) := by
  unfold jointConjugate
  rw [regroup_mul, regroup_mul, regroup_conjTranspose,
    regroup_helperAction (M := M) (A := A) (B := B) (C := C) (D := D) U,
    regroup_jointCopyMatrix]
  rfl

/-- Basis transport commutes with the genuine C-only Haar integral. -/
theorem regroup_jointTwirl
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    regroup (jointTwirl (I := M) (fourHelperView W)) =
      ∫ U : Matrix.unitaryGroup C ℂ,
        frameConjugate ((1, 1), (U, 1)) (fourCopies (M := M) W) ∂unitaryHaar C := by
  let R := (regroup (M := M) (A := A) (B := B) (C := C) (D := D)).toContinuousLinearMap
  calc
    _ = R (∫ U : Matrix.unitaryGroup C ℂ,
        jointConjugate (I := M) U (fourHelperView W) ∂unitaryHaar C) := rfl
    _ = ∫ U : Matrix.unitaryGroup C ℂ,
        R (jointConjugate (I := M) U (fourHelperView W)) ∂unitaryHaar C :=
      (R.integral_comp_comm (integrable_jointConjugate (fourHelperView W))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with U
      exact regroup_jointConjugate U W

theorem frameConjugate_split (ab : Matrix.unitaryGroup A ℂ × Matrix.unitaryGroup B ℂ)
    (c : Matrix.unitaryGroup C ℂ) (d : Matrix.unitaryGroup D ℂ)
    (X : Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ) :
    frameConjugate (ab, (c, d)) X =
      frameConjugate (ab, (1, d)) (frameConjugate ((1, 1), (c, 1)) X) := by
  have hm : frameMatrix (M := M) (ab, (c, d)) =
      frameMatrix (ab, (1, d)) * frameMatrix ((1, 1), (c, 1)) := by
    simp [frameMatrix, ← Matrix.mul_kronecker_mul, tensorPower_one]
  unfold frameConjugate
  rw [hm, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem integrable_C_frameConjugate
    (X : Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup C ℂ =>
      frameConjugate ((1, 1), (U, 1)) X) (unitaryHaar C) :=
  integrable_of_continuous ((continuous_frameConjugate X).comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const)))

/-- For fixed A, B and D frames, the remaining C integral depends only on
the C-only joint twirl. -/
theorem integral_C_frameConjugate
    (ab : Matrix.unitaryGroup A ℂ × Matrix.unitaryGroup B ℂ)
    (d : Matrix.unitaryGroup D ℂ)
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    (∫ U : Matrix.unitaryGroup C ℂ,
      frameConjugate (ab, (U, d)) (fourCopies (M := M) W) ∂unitaryHaar C) =
      frameConjugate (ab, (1, d))
        (regroup (jointTwirl (I := M) (fourHelperView W))) := by
  let Q := frameMatrix (M := M) (ab, ((1 : Matrix.unitaryGroup C ℂ), d))
  let T := (sandwichLinear Q Qᴴ).toContinuousLinearMap
  calc
    _ = ∫ U : Matrix.unitaryGroup C ℂ,
        T (frameConjugate ((1, 1), (U, 1)) (fourCopies (M := M) W)) ∂unitaryHaar C := by
      apply integral_congr_ae
      filter_upwards [] with U
      exact frameConjugate_split ab U d (fourCopies W)
    _ = T (∫ U : Matrix.unitaryGroup C ℂ,
        frameConjugate ((1, 1), (U, 1)) (fourCopies (M := M) W) ∂unitaryHaar C) :=
      T.integral_comp_comm (integrable_C_frameConjugate (fourCopies W))
    _ = _ := by rw [← regroup_jointTwirl]; rfl

private theorem integrable_CD_frameConjugate
    (ab : Matrix.unitaryGroup A ℂ × Matrix.unitaryGroup B ℂ)
    (X : Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ) :
    Integrable (fun cd : Matrix.unitaryGroup C ℂ × Matrix.unitaryGroup D ℂ =>
      frameConjugate (ab, cd) X) ((unitaryHaar C).prod (unitaryHaar D)) := by
  exact integrableOn_univ.mp
    (((continuous_frameConjugate X).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (μ := (unitaryHaar C).prod (unitaryHaar D)) isCompact_univ)

/-- Equality after the actual C-only collective Haar average implies equality
after the actual four independent collective-frame average, at the same
copy count. This holds for arbitrary matrices in every finite dimension. -/
theorem fourTwirl_eq_of_jointTwirl_eq
    (W V : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (h : jointTwirl (I := M) (fourHelperView W) =
      jointTwirl (I := M) (fourHelperView V)) :
    fourTwirl (M := M) W = fourTwirl (M := M) V := by
  unfold fourTwirl fourAverage fourHaar
  rw [integral_prod (fun U : Frames A B C D => frameConjugate U (fourCopies (M := M) W))
      (integrable_frameConjugate (fourCopies W)),
    integral_prod (fun U : Frames A B C D => frameConjugate U (fourCopies (M := M) V))
      (integrable_frameConjugate (fourCopies V))]
  apply integral_congr_ae
  filter_upwards [] with ab
  rw [integral_prod_symm
      (fun cd : Matrix.unitaryGroup C ℂ × Matrix.unitaryGroup D ℂ =>
        frameConjugate (ab, cd) (fourCopies (M := M) W))
      (integrable_CD_frameConjugate ab (fourCopies W)),
    integral_prod_symm
      (fun cd : Matrix.unitaryGroup C ℂ × Matrix.unitaryGroup D ℂ =>
        frameConjugate (ab, cd) (fourCopies (M := M) V))
      (integrable_CD_frameConjugate ab (fourCopies V))]
  apply integral_congr_ae
  filter_upwards [] with d
  rw [integral_C_frameConjugate, integral_C_frameConjugate, h]

end Finite

/-- Specialization to the exact labelled four-laboratory `helperView` used by
the existing physical certificates, with no supplied physical assumptions. -/
theorem fourTwirl_eq_of_helperView_jointTwirl_eq
    {I J L : Type*} [Fintype M] [Fintype I] [Fintype J] [Fintype L]
    (W V : Matrix (ObservationCodedLabels.LabelCoreIndex I J L)
      (ObservationCodedLabels.LabelCoreIndex I J L) ℂ)
    (h : jointTwirl (I := M) (ObservationCodedLabels.helperView W) =
      jointTwirl (I := M) (ObservationCodedLabels.helperView V)) :
    fourTwirl (M := M) W = fourTwirl (M := M) V :=
  fourTwirl_eq_of_jointTwirl_eq W V h

#print axioms Extensions.ObservationFourFrameReduction.fourTwirl_eq_of_jointTwirl_eq
#print axioms Extensions.ObservationFourFrameReduction.fourTwirl_eq_of_helperView_jointTwirl_eq

end Extensions.ObservationFourFrameReduction
