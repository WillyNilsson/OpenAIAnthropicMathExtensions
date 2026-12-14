import Extensions.ObservationExactDecoder
import Extensions.ObservationExactIntegralDecoder

/-!
# Exact Bell optimum on the literal unlabelled coded core

The source and channel input below use `coreCut`, without adjoining an
unproved trivial-label identification. The same complete local helper
measurements and phase correction attain the exact type-dependent cover
bound. The converse quantifies over actual CP/TP/completely-PPT-preserving
channels on BD | AC.
-/

noncomputable section
open Matrix Finset
open scoped Classical ComplexOrder MatrixOrder Kronecker

namespace Extensions.ObservationExactCoreOptimum

open BellCompletion
open ObservationCodedOperators ObservationCodedPreparation ObservationCodedStates
open ObservationCodedDecoder ObservationCodedFidelity ObservationCodeExistence
open ObservationCodedCover ObservationLabeledCover ObservationOperationalDecoder
open ObservationLocalOperations ObservationFiniteLOCC ObservationMeasuredLOCC
open ObservationExactDecoder ObservationExactIntegralDecoder ObservationPPTBound

variable {I J : Type} [Fintype I] [Fintype J]

/-- The literal unlabelled source in the BD | AC grouping. -/
abbrev CoreCutIndex (I J : Type) :=
  (Bits I × Helper J) × (Bits I × Helper J)

abbrev CoreChannel (I J : Type) [Fintype I] [Fintype J] :=
  Mat (CoreCutIndex I J) →ₗ[ℂ] Mat (Bits I × Bits I)

/-- C measures its actual helper register; then D measures and B corrects.
All outcomes are retained, and no label system is added. -/
def coreMap (H : Matrix I J Bit) : CoreChannel I J :=
  rightStep (fun c : Helper J => helperMeasure (T := Bits I) c)
    (fun c => afterC H c)

theorem coreMap_finiteLOCC (H : Matrix I J Bit) : FiniteLOCC (coreMap H) := by
  apply FiniteLOCC.right _ helperMeasure_complete
  intro c
  exact FiniteLOCC.left _ (leftDecoderKraus_complete H c) _ (fun _ => .done)

theorem coreMap_localIntegralClosure (H : Matrix I J Bit) :
    LocalIntegralClosure 2 (coreMap H) :=
  rightStep_localIntegralClosure (n := 1)
    (fun c : Helper J => helperMeasure (T := Bits I) c)
    (fun c => afterC H c) (fun c => afterC_localIntegralClosure H c)
    helperMeasure_complete

/-- The original decoder branch, with input regrouped as BD | AC and
the output written as BA. -/
def coreDecoderKraus (H : Matrix I J Bit) (q : RecordBasis J) :
    Matrix (Bits I × Bits I) (CoreCutIndex I J) ℂ :=
  (decoderKraus H q).submatrix (Equiv.prodComm _ _) coreCutEquiv.symm

theorem coreDecoderKraus_factor (H : Matrix I J Bit) (q : RecordBasis J) :
    coreDecoderKraus H q = leftDecoderKraus H q.1 q.2 ⊗ₖ
      helperMeasure (T := Bits I) q.1 := by
  ext ⟨b,a⟩ ⟨⟨b',d⟩,⟨a',c⟩⟩
  simp only [coreDecoderKraus, Matrix.submatrix_apply, Equiv.prodComm_apply,
    coreCutEquiv, Equiv.coe_fn_symm_mk, decoderKraus_local_form,
    Matrix.kroneckerMap_apply, leftDecoderKraus_apply, helperMeasure, basisBra,
    Matrix.one_apply]
  split_ifs <;> simp_all

theorem coreMap_apply (H : Matrix I J Bit) (W : Mat (CoreCutIndex I J)) :
    coreMap H W = ∑ q : RecordBasis J,
      coreDecoderKraus H q * W * (coreDecoderKraus H q)ᴴ := by
  simp only [coreMap, afterC, rightStep, leftStep, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.id_apply, sandwich_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  rw [coreDecoderKraus_factor]
  have hmul : (leftDecoderKraus H c d ⊗ₖ (1 : Mat (Bits I))) *
      ((1 : Mat (Bits I × Helper J)) ⊗ₖ helperMeasure (T := Bits I) c) =
        leftDecoderKraus H c d ⊗ₖ helperMeasure (T := Bits I) c := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [← hmul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Literal equality with the previously defined complete decoder. -/
theorem coreMap_coreCut (H : Matrix I J Bit) (W : Mat (CoreIndex I J)) :
    coreMap H (coreCut W) =
      (decode H W).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
  rw [coreMap_apply, decode]
  have he (q : RecordBasis J) :
      coreDecoderKraus H q * coreCut W * (coreDecoderKraus H q)ᴴ =
        (decoderKraus H q * W * (decoderKraus H q)ᴴ).submatrix
          (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    simp only [coreDecoderKraus, coreCut, Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp_rw [he]
  ext x y
  simp [Matrix.sum_apply]

theorem coreMap_overlap (H : Matrix I J Bit) (W : Mat (CoreIndex I J)) :
    bellOverlap (coreMap H (coreCut W)) = bellOverlap (decode H W) := by
  rw [coreMap_coreCut, bellOverlap_swap]

/-- Exact unconditional value on the literal unlabelled coded source. -/
theorem coreMap_exact (H : Matrix I J Bit) (t : Bool) :
    bellOverlap (coreMap H (coreCut (codedCore H t))) =
      if t then totalWeight H / (Fintype.card (Bits I) : ℝ) else 1 := by
  rw [coreMap_overlap, bellOverlap_decode_codedCore]

/-- Universal exact cover bound on the same input space, with no supplied
source normalization, trace-norm, decoder-value or rank premise. -/
theorem codedCore_ppt_bound (H : Matrix I J Bit) (t : Bool)
    (F : CoreChannel I J) (hF : IsPPTChannel F) :
    bellOverlap (F (coreCut (codedCore H t))) ≤
      if t then totalWeight H / (Fintype.card (Bits I) : ℝ) else 1 := by
  have hplus := (coreCut_posSemidef _ (typedCover_add_posSemidef H t)).nonneg
  have hminus := (coreCut_posSemidef _ (typedCover_sub_posSemidef H t)).nonneg
  change 0 ≤ coreCut (typedCover H t) + coreCut (partialTransposeBD (codedCore H t))
    at hplus
  change 0 ≤ coreCut (typedCover H t) - coreCut (partialTransposeBD (codedCore H t))
    at hminus
  rw [coreCut_partialTransposeBD] at hplus hminus
  rw [bellOverlap_eq_rt]
  calc
    _ ≤ Third.rt (coreCut (typedCover H t)) / (Fintype.card (Bits I) : ℝ) :=
      bell_overlap_le_majorant F hF.1 hF.2.1 hF.2.2 _ _ hplus hminus
    _ = _ := by
      change (Matrix.trace (coreCut (typedCover H t))).re / _ = _
      rw [coreCut_trace, typedCover_trace_re]
      cases t
      · simp [Fintype.card_ne_zero]
      · rfl

/-- Actual attainable unconditional Bell values on the unlabelled core. -/
def coreBellValues (P : CoreChannel I J → Prop)
    (H : Matrix I J Bit) (t : Bool) : Set ℝ :=
  {v | ∃ F : CoreChannel I J, P F ∧
    bellOverlap (F (coreCut (codedCore H t))) = v}

/-- Any operational class between the concrete decoder and the proved PPT
relaxation has exactly the same attained optimum on the actual core. -/
theorem codedCore_maximum (H : Matrix I J Bit) (t : Bool)
    (P : CoreChannel I J → Prop) (hdecoder : P (coreMap H))
    (hPPT : ∀ F, P F → IsPPTChannel F) :
    IsGreatest (coreBellValues P H t)
      (if t then totalWeight H / (Fintype.card (Bits I) : ℝ) else 1) := by
  refine ⟨⟨coreMap H, hdecoder, coreMap_exact H t⟩, ?_⟩
  rintro v ⟨F, hF, rfl⟩
  exact codedCore_ppt_bound H t F (hPPT F hF)

theorem codedCore_finiteLOCC_maximum (H : Matrix I J Bit) (t : Bool) :
    IsGreatest (coreBellValues (fun F => FiniteLOCC F) H t)
      (if t then totalWeight H / (Fintype.card (Bits I) : ℝ) else 1) :=
  codedCore_maximum H t _ (coreMap_finiteLOCC H) (fun _ hF => hF.isPPTChannel)

theorem codedCore_localIntegralClosure_maximum (H : Matrix I J Bit) (t : Bool) :
    IsGreatest (coreBellValues (fun F => ∃ n : ℕ, LocalIntegralClosure n F) H t)
      (if t then totalWeight H / (Fintype.card (Bits I) : ℝ) else 1) := by
  apply codedCore_maximum H t _ ⟨2, coreMap_localIntegralClosure H⟩
  rintro F ⟨n, hF⟩
  exact hF.isPPTChannel

theorem codedCore_ppt_maximum (H : Matrix I J Bit) (t : Bool) :
    IsGreatest (coreBellValues (fun F => IsPPTChannel F) H t)
      (if t then totalWeight H / (Fintype.card (Bits I) : ℝ) else 1) :=
  codedCore_maximum H t _ (coreMap_finiteLOCC H).isPPTChannel (fun _ hF => hF)

end Extensions.ObservationExactCoreOptimum
