import Extensions.ObservationExactLabelFidelity

/-!
# Actual local-frame invariance of the attained Bell optimum

An arbitrary unitary acts on the whole labelled C laboratory. The source
matrix is conjugated before any copies or Haar average are taken. An explicit
one-outcome local operation undoes that unitary before the verified decoder.
Conversely, precomposing any PPT channel by the forward local unitary gives
the matching upper bound on the unrotated source.

The statements concern actual finite-LOCC and PPT attainable-value sets.
They do not assign the underlying source's optimum to its Haar-averaged
mixture, nor assume a general measurable-policy representation theorem.
-/

open Matrix Finset
open scoped Classical Kronecker ComplexOrder MatrixOrder
noncomputable section

namespace Extensions.ObservationLocalUnitaryOptimum

open BellCompletion ObservationCodedOperators ObservationCodedStates ObservationCodedFidelity
open ObservationCodedLabels ObservationLabeledCover ObservationRealLabelQuantum
open ObservationLocalOperations ObservationFiniteLOCC ObservationOperationalDecoder
open ObservationExactLabelFidelity

section RightLocal

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

/-- Leave the first factor unchanged and rotate the second local factor. -/
def rightUnitary (A : Type) [Fintype A] [DecidableEq A]
    (U : Matrix.unitaryGroup B ℂ) :
    Matrix.unitaryGroup (A × B) ℂ :=
  ⟨(1 : Mat A) ⊗ₖ (U : Mat B),
    Matrix.kronecker_mem_unitary (unitary (Mat A)).one_mem U.property⟩

theorem rightUnitary_val (U : Matrix.unitaryGroup B ℂ) :
    (rightUnitary A U : Mat (A × B)) = (1 : Mat A) ⊗ₖ (U : Mat B) := rfl

theorem rightUnitary_inv (U : Matrix.unitaryGroup B ℂ) :
    (rightUnitary A U⁻¹ : Mat (A × B)) = (rightUnitary A U : Mat (A × B))ᴴ := by
  simp only [rightUnitary_val, Matrix.UnitaryGroup.inv_val,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rfl

/-- A deterministic right-local channel, with its one Kraus outcome retained. -/
def rightChannel (U : Matrix.unitaryGroup B ℂ) :
    Mat (A × B) →ₗ[ℂ] Mat (A × B) := sandwich (rightUnitary A U : Mat (A × B))

theorem rightChannel_inverse (U : Matrix.unitaryGroup B ℂ) (X : Mat (A × B)) :
    rightChannel U⁻¹ (rightChannel U X) = X := by
  simp only [rightChannel, sandwich_apply, rightUnitary_inv,
    Matrix.conjTranspose_conjTranspose]
  calc
    _ = ((rightUnitary A U : Mat (A × B))ᴴ * rightUnitary A U) * X *
        ((rightUnitary A U : Mat (A × B))ᴴ * rightUnitary A U) := by
      simp only [Matrix.mul_assoc]
    _ = X := by
      have h := (rightUnitary A U).property.1
      change (rightUnitary A U : Mat (A × B))ᴴ * rightUnitary A U = 1 at h
      rw [h, one_mul, mul_one]

/-- Prepending this explicit one-outcome local unitary preserves the actual
finite adaptive protocol grammar. -/
theorem precompose_right_finiteLOCC
    (U : Matrix.unitaryGroup B ℂ)
    {F : Mat (A × B) →ₗ[ℂ] Mat (C × D)} (hF : FiniteLOCC F) :
    FiniteLOCC (F.comp (rightChannel U)) := by
  have hcomplete : (∑ _s : Unit, (U : Mat B)ᴴ * U) = 1 := by
    have hu := U.property.1
    change (U : Mat B)ᴴ * U = 1 at hu
    simpa only [Finset.univ_unique, Finset.sum_singleton] using hu
  have h := FiniteLOCC.right (S := Unit) (B' := fun _ => B)
    (fun _ => (U : Mat B)) hcomplete (fun _ => F) (fun _ => hF)
  simpa only [rightStep, Finset.univ_unique, Finset.sum_singleton,
    rightChannel, rightUnitary_val] using h

theorem rightChannel_finiteLOCC (U : Matrix.unitaryGroup B ℂ) :
    FiniteLOCC (rightChannel (A := A) U) := by
  simpa only [LinearMap.id_comp] using
    precompose_right_finiteLOCC (A := A) U FiniteLOCC.done

theorem rightChannel_isPPTChannel (U : Matrix.unitaryGroup B ℂ) :
    IsPPTChannel (rightChannel (A := A) U) :=
  (rightChannel_finiteLOCC U).isPPTChannel

end RightLocal

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-- The literal C-only unitary on the canonical A,B,C,D basis. -/
def sourceCMatrix (U : Matrix.unitaryGroup (L × Helper J) ℂ) :
    Mat (LabelCoreIndex I J L) :=
  (1 : Mat (Bits I × Bits I)) ⊗ₖ ((U : Mat (L × Helper J)) ⊗ₖ (1 : Mat (Helper J)))

/-- Rotate the underlying source at laboratory C before copying or averaging. -/
def rotateC (U : Matrix.unitaryGroup (L × Helper J) ℂ)
    (W : Mat (LabelCoreIndex I J L)) : Mat (LabelCoreIndex I J L) :=
  sourceCMatrix U * W * (sourceCMatrix U)ᴴ

theorem sourceCMatrix_star_mul (U : Matrix.unitaryGroup (L × Helper J) ℂ) :
    (sourceCMatrix (I := I) U)ᴴ * sourceCMatrix U = 1 := by
  have hU := U.property.1
  change (U : Mat (L × Helper J))ᴴ * U = 1 at hU
  simp only [sourceCMatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    hU, Matrix.one_kronecker_one]
  ext x y
  by_cases hxy : x = y
  · simp only [Matrix.one_apply, if_pos hxy]
  · simp only [Matrix.one_apply, if_neg hxy]

theorem sourceCMatrix_mem_unitary (U : Matrix.unitaryGroup (L × Helper J) ℂ) :
    sourceCMatrix (I := I) U ∈ Matrix.unitaryGroup (LabelCoreIndex I J L) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  exact sourceCMatrix_star_mul U

theorem rotateC_posSemidef (U : Matrix.unitaryGroup (L × Helper J) ℂ)
    (W : Mat (LabelCoreIndex I J L)) (hW : W.PosSemidef) :
    (rotateC U W).PosSemidef := hW.mul_mul_conjTranspose_same _

theorem rotateC_trace (U : Matrix.unitaryGroup (L × Helper J) ℂ)
    (W : Mat (LabelCoreIndex I J L)) :
    Matrix.trace (rotateC U W) = Matrix.trace W := by
  have hu : (sourceCMatrix (I := I) U)ᴴ * sourceCMatrix U = 1 :=
    sourceCMatrix_star_mul U
  rw [rotateC, Matrix.trace_mul_cycle, hu, Matrix.one_mul]

/-- The same C rotation in the operational BD | AC input grouping. -/
def cChannel (U : Matrix.unitaryGroup (L × Helper J) ℂ) :
    Mat (CutSource I J L) →ₗ[ℂ] Mat (CutSource I J L) :=
  rightChannel (rightUnitary (Bits I) U)

theorem labelCut_sourceCMatrix (U : Matrix.unitaryGroup (L × Helper J) ℂ) :
    labelCut (sourceCMatrix (I := I) U) =
      (rightUnitary (Bits I × Helper J) (rightUnitary (Bits I) U) :
        Mat (CutSource I J L)) := by
  ext ⟨⟨b,d⟩,⟨a,c⟩⟩ ⟨⟨b',d'⟩,⟨a',c'⟩⟩
  simp only [labelCut, sourceCMatrix, rightUnitary_val, Matrix.submatrix_apply,
    labelCutEquiv, Equiv.coe_fn_symm_mk, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem helperView_sourceCMatrix (U : Matrix.unitaryGroup (L × Helper J) ℂ) :
    helperView (sourceCMatrix (I := I) U) =
      (1 : Mat (Retained I J)) ⊗ₖ (U : Mat (L × Helper J)) := by
  ext ⟨⟨⟨a,b⟩,d⟩,c⟩ ⟨⟨⟨a',b'⟩,d'⟩,c'⟩
  simp only [helperView, sourceCMatrix, Matrix.submatrix_apply,
    labelCorePack, Equiv.coe_fn_symm_mk, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem labelCut_rotateC (U : Matrix.unitaryGroup (L × Helper J) ℂ)
    (W : Mat (LabelCoreIndex I J L)) :
    labelCut (rotateC U W) = cChannel U (labelCut W) := by
  have he : labelCut (rotateC U W) =
      labelCut (sourceCMatrix U) * labelCut W * (labelCut (sourceCMatrix U))ᴴ := by
    simp only [rotateC, labelCut, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv]
  rw [he, labelCut_sourceCMatrix]
  rfl

/-- Exact basis transport to the source used by the persistent-frame Haar
experiment. No subsystem is traced out in this equality. -/
theorem helperView_rotateC (U : Matrix.unitaryGroup (L × Helper J) ℂ)
    (W : Mat (LabelCoreIndex I J L)) :
    helperView (rotateC U W) =
      ((1 : Mat (Retained I J)) ⊗ₖ (U : Mat (L × Helper J))) *
        helperView W *
          ((1 : Mat (Retained I J)) ⊗ₖ (U : Mat (L × Helper J)))ᴴ := by
  have he : helperView (rotateC U W) =
      helperView (sourceCMatrix U) * helperView W * (helperView (sourceCMatrix U))ᴴ := by
    simp only [rotateC, helperView, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv]
  rw [he, helperView_sourceCMatrix]

theorem cChannel_isPPTChannel (U : Matrix.unitaryGroup (L × Helper J) ℂ) :
    IsPPTChannel (cChannel (I := I) U) :=
  rightChannel_isPPTChannel (rightUnitary (Bits I) U)

theorem precompose_c_finiteLOCC (U : Matrix.unitaryGroup (L × Helper J) ℂ)
    {F : CutChannel I J L} (hF : FiniteLOCC F) :
    FiniteLOCC (F.comp (cChannel U)) :=
  precompose_right_finiteLOCC (rightUnitary (Bits I) U) hF

theorem cChannel_inverse (U : Matrix.unitaryGroup (L × Helper J) ℂ)
    (X : Mat (CutSource I J L)) : cChannel U⁻¹ (cChannel U X) = X := by
  have hi : rightUnitary (Bits I) U⁻¹ = (rightUnitary (Bits I) U)⁻¹ := by
    apply Subtype.ext
    change (rightUnitary (Bits I) U⁻¹ : Mat (Bits I × (L × Helper J))) =
      (rightUnitary (Bits I) U : Mat (Bits I × (L × Helper J)))ᴴ
    exact rightUnitary_inv U
  simp only [cChannel, hi]
  exact rightChannel_inverse _ X

/-- A C-local inverse followed by the old concrete decoder attains the same
value on every actual frame-rotated source. -/
theorem rotated_decoder_attains {H : Matrix I J Bit}
    {W : Mat (LabelCoreIndex I J L)} {v : ℝ} (h : ExactBellOptimum H W v)
    (U : Matrix.unitaryGroup (L × Helper J) ℂ) :
    FiniteLOCC ((highMap H).comp (cChannel U⁻¹)) ∧
      bellOverlap (((highMap H).comp (cChannel U⁻¹)) (labelCut (rotateC U W))) = v := by
  refine ⟨precompose_c_finiteLOCC U⁻¹ h.finiteDecoder, ?_⟩
  rw [LinearMap.comp_apply, labelCut_rotateC, cChannel_inverse]
  exact h.decoderValue

theorem rotated_ppt_upper {H : Matrix I J Bit}
    {W : Mat (LabelCoreIndex I J L)} {v : ℝ} (h : ExactBellOptimum H W v)
    (U : Matrix.unitaryGroup (L × Helper J) ℂ)
    (F : CutChannel I J L) (hF : IsPPTChannel F) :
    bellOverlap (F (labelCut (rotateC U W))) ≤ v := by
  rw [labelCut_rotateC]
  exact h.pptUpper (F.comp (cChannel U)) (hF.comp (cChannel_isPPTChannel U))

/-- The true known-source finite-local optimum is constant on the entire
C-unitary orbit; the attaining decoder is allowed to know the source. -/
theorem rotated_finiteLOCC_maximum {H : Matrix I J Bit}
    {W : Mat (LabelCoreIndex I J L)} {v : ℝ} (h : ExactBellOptimum H W v)
    (U : Matrix.unitaryGroup (L × Helper J) ℂ) :
    IsGreatest (bellValues (fun F => FiniteLOCC F) (rotateC U W)) v := by
  obtain ⟨hF, hv⟩ := rotated_decoder_attains h U
  refine ⟨⟨(highMap H).comp (cChannel U⁻¹), hF, hv⟩, ?_⟩
  rintro w ⟨F, hF, rfl⟩
  exact rotated_ppt_upper h U F hF.isPPTChannel

/-- The same orbit-invariant value is also the attained maximum over all
actual completely PPT-preserving trace-preserving completely positive maps. -/
theorem rotated_ppt_maximum {H : Matrix I J Bit}
    {W : Mat (LabelCoreIndex I J L)} {v : ℝ} (h : ExactBellOptimum H W v)
    (U : Matrix.unitaryGroup (L × Helper J) ℂ) :
    IsGreatest (bellValues (fun F => IsPPTChannel F) (rotateC U W)) v := by
  obtain ⟨hF, hv⟩ := rotated_decoder_attains h U
  refine ⟨⟨(highMap H).comp (cChannel U⁻¹), hF.isPPTChannel, hv⟩, ?_⟩
  rintro w ⟨F, hF, rfl⟩
  exact rotated_ppt_upper h U F hF

end Extensions.ObservationLocalUnitaryOptimum
