import Extensions.ObservationFiniteLOCC
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Actual Bochner integrals of completely positive instrument branches

The outcome space and measure are arbitrary. The integrated map is
constructed from the integral of the actual Choi matrices; integrability
proves that its action is exactly the integral of the branch actions.
Positivity is preserved by the closed matrix positive cone. No PPT
property of the integrated map is assumed.
-/

noncomputable section

namespace Extensions.ObservationInstrumentIntegral

open Matrix Finset MeasureTheory BellCompletion BellChannelCore BellPPTChannel
open BellChannelRepresentation (CompletelyPositive choi fromChoi_choi
  fromChoiLinear_choi completelyPositive_fromChoi choi_nonneg)
open PPTDistillationChannel (transposeConjugate pptChoi)
open ObservationLocalOperations
open scoped MatrixOrder ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

section ChoiIntegration

variable {In Out Ω : Type} [Fintype In] [Fintype Out]
  [DecidableEq In] [DecidableEq Out] [MeasurableSpace Ω]

omit [Fintype Out] [DecidableEq Out] in
theorem choi_fromChoiLinear (J : Mat (In × Out)) :
    choi (fromChoiLinear J) = J := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [choi, fromChoiLinear, fromChoi, Matrix.single_apply, ite_and, eq_comm]

/-- Matrix action as a continuous linear function of the Choi matrix. -/
def choiAction (X : Mat In) : Mat (In × Out) →L[ℂ] Mat Out :=
  ({ toFun := fun J => fromChoi J X
     map_add' := by
       intro J K
       ext a b
       simp [fromChoi, add_mul, Finset.sum_add_distrib]
     map_smul' := by
       intro z J
       ext a b
       simp [fromChoi, Finset.mul_sum, mul_assoc] } :
    Mat (In × Out) →ₗ[ℂ] Mat Out).toContinuousLinearMap

/-- The integrated linear map, reconstructed from its actual Choi integral. -/
def integratedMap (μ : Measure Ω) (F : Ω → Mat In →ₗ[ℂ] Mat Out) :
    Mat In →ₗ[ℂ] Mat Out :=
  fromChoiLinear (∫ ω, choi (F ω) ∂μ)

theorem integratedMap_apply (μ : Measure Ω)
    (F : Ω → Mat In →ₗ[ℂ] Mat Out)
    (hint : Integrable (fun ω => choi (F ω)) μ) (X : Mat In) :
    integratedMap μ F X = ∫ ω, F ω X ∂μ := by
  change choiAction X (∫ ω, choi (F ω) ∂μ) = _
  rw [← (choiAction X).integral_comp_comm hint]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => fromChoi_choi (F ω) X

theorem integrable_action (μ : Measure Ω)
    (F : Ω → Mat In →ₗ[ℂ] Mat Out)
    (hint : Integrable (fun ω => choi (F ω)) μ) (X : Mat In) :
    Integrable (fun ω => F ω X) μ := by
  have h := (choiAction (Out := Out) X).integrable_comp hint
  simpa only [choiAction, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, fromChoi_choi] using h

/-- Actual Choi positivity proves all-ancilla complete positivity of the
integrated map. The outcome measure need not be finite or normalized. -/
theorem integratedMap_completelyPositive (μ : Measure Ω)
    (F : Ω → Mat In →ₗ[ℂ] Mat Out)
    (hF : ∀ᵐ ω ∂μ, CompletelyPositive (F ω)) :
    CompletelyPositive (integratedMap μ F) := by
  apply completelyPositive_fromChoi
  apply integral_nonneg_of_ae
  exact hF.mono fun ω hω => choi_nonneg (F ω) hω

theorem trace_integral (μ : Measure Ω) (G : Ω → Mat Out)
    (hint : Integrable G μ) :
    (∫ ω, G ω ∂μ).trace = ∫ ω, (G ω).trace ∂μ := by
  exact ((Matrix.traceLinearMap Out ℂ ℂ).toContinuousLinearMap.integral_comp_comm
    hint).symm

theorem integratedMap_trace (μ : Measure Ω)
    (F : Ω → Mat In →ₗ[ℂ] Mat Out)
    (hint : Integrable (fun ω => choi (F ω)) μ)
    (hcomplete : ∀ X, (∫ ω, (F ω X).trace ∂μ) = X.trace) (X : Mat In) :
    (integratedMap μ F X).trace = X.trace := by
  rw [integratedMap_apply μ F hint, trace_integral μ _ (integrable_action μ F hint X)]
  exact hcomplete X

end ChoiIntegration

section BipartiteIntegration

variable {A B C D Ω : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [MeasurableSpace Ω]

/-- Choi partial transpose is a continuous linear map in finite dimensions. -/
def pptChoiContinuous :
    Mat ((A × B) × (C × D)) →L[ℂ] Mat ((A × B) × (C × D)) :=
  ({ toFun := pptChoi
     map_add' := by intros; rfl
     map_smul' := by intros; rfl } :
    Mat ((A × B) × (C × D)) →ₗ[ℂ] Mat ((A × B) × (C × D))).toContinuousLinearMap

omit [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D] in
theorem choi_transposeConjugate
    (F : Mat (A × B) →ₗ[ℂ] Mat (C × D)) :
    choi (transposeConjugate F) = pptChoi (choi F) := by
  conv_lhs => rw [← fromChoiLinear_choi F]
  rw [PPTDistillationChannel.transposeConjugate_fromChoi, choi_fromChoiLinear]

/-- PPT complete positivity is preserved by the actual integrable
matrix-valued integral of branches. -/
theorem integratedMap_ppt (μ : Measure Ω)
    (F : Ω → Mat (A × B) →ₗ[ℂ] Mat (C × D))
    (hint : Integrable (fun ω => choi (F ω)) μ)
    (hF : ∀ᵐ ω ∂μ, CompletelyPositive (transposeConjugate (F ω))) :
    CompletelyPositive (transposeConjugate (integratedMap μ F)) := by
  unfold integratedMap
  rw [PPTDistillationChannel.transposeConjugate_fromChoi]
  apply completelyPositive_fromChoi
  have he : pptChoi (∫ ω, choi (F ω) ∂μ) = ∫ ω, pptChoi (choi (F ω)) ∂μ :=
    (pptChoiContinuous.integral_comp_comm hint).symm
  rw [he]
  apply integral_nonneg_of_ae
  exact hF.mono fun ω hω => by
    change 0 ≤ pptChoi (choi (F ω))
    rw [← choi_transposeConjugate]
    exact choi_nonneg _ hω

/-- A normalized instrument integral is an actual operational PPT
channel when each branch is CP and completely PPT-preserving. -/
theorem integratedMap_isPPTChannel (μ : Measure Ω)
    (F : Ω → Mat (A × B) →ₗ[ℂ] Mat (C × D))
    (hint : Integrable (fun ω => choi (F ω)) μ)
    (hcp : ∀ᵐ ω ∂μ, CompletelyPositive (F ω))
    (hppt : ∀ᵐ ω ∂μ, CompletelyPositive (transposeConjugate (F ω)))
    (hcomplete : ∀ X, (∫ ω, (F ω X).trace ∂μ) = X.trace) :
    IsPPTChannel (integratedMap μ F) :=
  ⟨integratedMap_completelyPositive μ F hcp,
    integratedMap_trace μ F hint hcomplete, integratedMap_ppt μ F hint hppt⟩

end BipartiteIntegration

end Extensions.ObservationInstrumentIntegral
