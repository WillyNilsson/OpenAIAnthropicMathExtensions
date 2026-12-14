import Extensions.ObservationInstrumentIntegral

/-!
# Recursive local integral closure inside the PPT channel class

An outcome space may be arbitrary and the outcome measure need not be
finite or normalized. Local Kraus densities obey the literal operator
normalization `∫ Lω† Lω = I`. The local instrument's own Choi density,
the effect density, and the Choi density of the continued branch must all
be integrable. Each node has a common finite output space for its local
instrument; its continuation may depend pointwise on the outcome.

The recursive channel class is indexed by a natural bound on construction
depth, so an infinite outcome space cannot introduce an unbounded-depth
well-founded construction. Complete positivity, total trace preservation,
and PPT complete positivity are conclusions, not premises.

The generic dependent-dimension integral lemmas below establish broader
algebraic bounds. The recursive closure additionally requires the
common local output space and local-instrument integrability, so a
nonmeasurable local density at a fixed node cannot be hidden by its
continuation.

This is a converse relaxation, not a certified language of globally
measurable adaptive LOCC policies. Continuation membership is pointwise;
the definition does not require the selected local operations or subtrees
to be jointly measurable in prior outcome history. The same final channel
may have an unmeasurable policy description and a measurable realization.
Representation of abstract instruments by Kraus densities, and globally
measurable adaptive-policy representation, remain separate obligations.
The genuine finite-outcome grammar is provided independently in
`ObservationFiniteLOCC`.
-/

noncomputable section

namespace Extensions.ObservationMeasuredLOCC

open Matrix Finset MeasureTheory BellCompletion
open BellChannelRepresentation (CompletelyPositive choi)
open PPTDistillationChannel (transposeConjugate)
open ObservationLocalOperations ObservationInstrumentIntegral
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker Matrix.Norms.L2Operator

section OperatorIntegrals

/-- Trace pairing as a continuous linear map of its first matrix. -/
def tracePairing {In : Type} [Fintype In] (X : Mat In) : Mat In →L[ℂ] ℂ :=
  ({ toFun := fun E => (E * X).trace
     map_add' := by intros; simp only [Matrix.add_mul, Matrix.trace_add]
     map_smul' := by
       intros
       simp only [Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply] } :
    Mat In →ₗ[ℂ] ℂ).toContinuousLinearMap

/-- Actual integrated local completeness gives total trace preservation
after arbitrary trace-preserving outcome-dependent continuations. -/
theorem adaptive_integral_trace
    {In Out Ω : Type} [Fintype In] [Fintype Out] [DecidableEq In]
    [MeasurableSpace Ω] (μ : Measure Ω)
    {Mid : Ω → Type} [∀ ω, Fintype (Mid ω)]
    (V : ∀ ω, Matrix (Mid ω) In ℂ)
    (F : ∀ ω, Mat (Mid ω) →ₗ[ℂ] Mat Out)
    (hF : ∀ ω X, (F ω X).trace = X.trace)
    (hint : Integrable (fun ω => (V ω)ᴴ * V ω) μ)
    (hcomplete : (∫ ω, (V ω)ᴴ * V ω ∂μ) = 1) (X : Mat In) :
    (∫ ω, (F ω (sandwich (V ω) X)).trace ∂μ) = X.trace := by
  calc
    (∫ ω, (F ω (sandwich (V ω) X)).trace ∂μ) =
        ∫ ω, tracePairing X ((V ω)ᴴ * V ω) ∂μ := by
          apply integral_congr_ae
          apply Filter.Eventually.of_forall
          intro ω
          change (F ω (sandwich (V ω) X)).trace = tracePairing X ((V ω)ᴴ * V ω)
          rw [hF, sandwich_apply, Matrix.trace_mul_cycle]
          rfl
    _ = tracePairing X (∫ ω, (V ω)ᴴ * V ω ∂μ) :=
      (tracePairing X).integral_comp_comm hint
    _ = X.trace := by rw [hcomplete]; simp [tracePairing]

def leftEffect {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] :
    Mat A →L[ℂ] Mat (A × B) :=
  ({ toFun := fun E => E ⊗ₖ (1 : Mat B)
     map_add' := by intros; exact Matrix.add_kronecker _ _ _
     map_smul' := by intros; exact Matrix.smul_kronecker _ _ _ } :
    Mat A →ₗ[ℂ] Mat (A × B)).toContinuousLinearMap

def rightEffect {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] :
    Mat B →L[ℂ] Mat (A × B) :=
  ({ toFun := fun E => (1 : Mat A) ⊗ₖ E
     map_add' := by intros; exact Matrix.kronecker_add _ _ _
     map_smul' := by intros; exact Matrix.kronecker_smul _ _ _ } :
    Mat B →ₗ[ℂ] Mat (A × B)).toContinuousLinearMap

theorem left_product_effect
    {A B T : Type} [Fintype A] [Fintype B] [Fintype T] [DecidableEq B]
    (L : Matrix T A ℂ) :
    (L ⊗ₖ (1 : Mat B))ᴴ * (L ⊗ₖ (1 : Mat B)) =
      leftEffect ((L)ᴴ * L) := by
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul]
  rfl

theorem right_product_effect
    {A B T : Type} [Fintype A] [Fintype B] [Fintype T] [DecidableEq A]
    (R : Matrix T B ℂ) :
    ((1 : Mat A) ⊗ₖ R)ᴴ * ((1 : Mat A) ⊗ₖ R) =
      rightEffect ((R)ᴴ * R) := by
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul]
  rfl

end OperatorIntegrals

section MeasuredSteps

/-- Generic integral of continued product Kraus branches. The trace
normalization is derived from the actual integrated effect identity. -/
theorem adaptive_product_integral_isPPTChannel
    {A B C D Ω : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [MeasurableSpace Ω] (μ : Measure Ω)
    {A' B' : Ω → Type} [∀ ω, Fintype (A' ω)] [∀ ω, Fintype (B' ω)]
    (L : ∀ ω, Matrix (A' ω) A ℂ) (R : ∀ ω, Matrix (B' ω) B ℂ)
    (F : ∀ ω, Mat (A' ω × B' ω) →ₗ[ℂ] Mat (C × D))
    (hF : ∀ ω, IsPPTChannel (F ω))
    (hchoi : Integrable (fun ω => choi ((F ω).comp (sandwich (L ω ⊗ₖ R ω)))) μ)
    (heffect : Integrable (fun ω => (L ω ⊗ₖ R ω)ᴴ * (L ω ⊗ₖ R ω)) μ)
    (hcomplete : (∫ ω, (L ω ⊗ₖ R ω)ᴴ * (L ω ⊗ₖ R ω) ∂μ) = 1) :
    IsPPTChannel (integratedMap μ fun ω => (F ω).comp (sandwich (L ω ⊗ₖ R ω))) := by
  apply integratedMap_isPPTChannel μ _ hchoi
  · exact Filter.Eventually.of_forall fun ω =>
      completelyPositive_comp _ _ (hF ω).1 (sandwich_completelyPositive _)
  · apply Filter.Eventually.of_forall
    intro ω
    rw [transposeConjugate_comp]
    exact completelyPositive_comp _ _ (hF ω).2.2 (product_sandwich_ppt _ _)
  · intro X
    exact adaptive_integral_trace μ _ _ (fun ω => (hF ω).2.1) heffect hcomplete X

def leftIntegralStep
    {A B C D Ω : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [MeasurableSpace Ω] (μ : Measure Ω) {A' : Ω → Type}
    (L : ∀ ω, Matrix (A' ω) A ℂ)
    (F : ∀ ω, Mat (A' ω × B) →ₗ[ℂ] Mat (C × D)) :
    Mat (A × B) →ₗ[ℂ] Mat (C × D) :=
  integratedMap μ fun ω => (F ω).comp (sandwich (L ω ⊗ₖ (1 : Mat B)))

def rightIntegralStep
    {A B C D Ω : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [MeasurableSpace Ω] (μ : Measure Ω) {B' : Ω → Type}
    (R : ∀ ω, Matrix (B' ω) B ℂ)
    (F : ∀ ω, Mat (A × B' ω) →ₗ[ℂ] Mat (C × D)) :
    Mat (A × B) →ₗ[ℂ] Mat (C × D) :=
  integratedMap μ fun ω => (F ω).comp (sandwich ((1 : Mat A) ⊗ₖ R ω))

theorem leftIntegralStep_isPPTChannel
    {A B C D Ω : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [MeasurableSpace Ω] (μ : Measure Ω)
    {A' : Ω → Type} [∀ ω, Fintype (A' ω)]
    (L : ∀ ω, Matrix (A' ω) A ℂ)
    (F : ∀ ω, Mat (A' ω × B) →ₗ[ℂ] Mat (C × D))
    (hF : ∀ ω, IsPPTChannel (F ω))
    (hchoi : Integrable (fun ω => choi ((F ω).comp (sandwich (L ω ⊗ₖ (1 : Mat B))))) μ)
    (heffect : Integrable (fun ω => (L ω)ᴴ * L ω) μ)
    (hcomplete : (∫ ω, (L ω)ᴴ * L ω ∂μ) = 1) :
    IsPPTChannel (leftIntegralStep μ L F) := by
  apply adaptive_product_integral_isPPTChannel μ L (fun _ => (1 : Mat B)) F hF hchoi
  · simpa only [left_product_effect] using
      (leftEffect (B := B)).integrable_comp heffect
  · simp only [left_product_effect]
    rw [(leftEffect (B := B)).integral_comp_comm heffect, hcomplete]
    exact Matrix.one_kronecker_one

theorem rightIntegralStep_isPPTChannel
    {A B C D Ω : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [MeasurableSpace Ω] (μ : Measure Ω)
    {B' : Ω → Type} [∀ ω, Fintype (B' ω)]
    (R : ∀ ω, Matrix (B' ω) B ℂ)
    (F : ∀ ω, Mat (A × B' ω) →ₗ[ℂ] Mat (C × D))
    (hF : ∀ ω, IsPPTChannel (F ω))
    (hchoi : Integrable (fun ω => choi ((F ω).comp (sandwich ((1 : Mat A) ⊗ₖ R ω)))) μ)
    (heffect : Integrable (fun ω => (R ω)ᴴ * R ω) μ)
    (hcomplete : (∫ ω, (R ω)ᴴ * R ω ∂μ) = 1) :
    IsPPTChannel (rightIntegralStep μ R F) := by
  apply adaptive_product_integral_isPPTChannel μ (fun _ => (1 : Mat A)) R F hF hchoi
  · simpa only [right_product_effect] using
      (rightEffect (A := A)).integrable_comp heffect
  · simp only [right_product_effect]
    rw [(rightEffect (A := A)).integral_comp_comm heffect, hcomplete]
    exact Matrix.one_kronecker_one

end MeasuredSteps

/-- Depth-bounded recursive channel closure under local branch integrals.
The outcome spaces and measures are unrestricted. Each node's local
density has a common finite output space and an integrable Choi matrix,
independently of the continued branch. Effect and continued-branch
integrability and local operator completeness are explicit. Continuations
belong to the class pointwise; joint measurability of policies across prior
histories is not asserted. No CP, PPT, or fidelity condition is assumed of
the final map. -/
inductive LocalIntegralClosure : ℕ →
    {A B C D : Type} →
    [Fintype A] → [Fintype B] → [Fintype C] → [Fintype D] →
    [DecidableEq A] → [DecidableEq B] → [DecidableEq C] → [DecidableEq D] →
    (Mat (A × B) →ₗ[ℂ] Mat (C × D)) → Prop where
  | done (n : ℕ) {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
      LocalIntegralClosure n (LinearMap.id : Mat (A × B) →ₗ[ℂ] Mat (A × B))
  | left (n : ℕ) {A B C D Ω : Type}
      [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      [MeasurableSpace Ω] (μ : Measure Ω)
      {A' : Type} [Fintype A'] [DecidableEq A']
      (L : Ω → Matrix A' A ℂ)
      (F : Ω → Mat (A' × B) →ₗ[ℂ] Mat (C × D))
      (hF : ∀ ω, LocalIntegralClosure n (F ω))
      (hlocal : Integrable (fun ω => choi (sandwich (L ω))) μ)
      (hchoi : Integrable (fun ω => choi ((F ω).comp (sandwich (L ω ⊗ₖ (1 : Mat B))))) μ)
      (heffect : Integrable (fun ω => (L ω)ᴴ * L ω) μ)
      (hcomplete : (∫ ω, (L ω)ᴴ * L ω ∂μ) = 1) :
      LocalIntegralClosure (n + 1) (leftIntegralStep μ L F)
  | right (n : ℕ) {A B C D Ω : Type}
      [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      [MeasurableSpace Ω] (μ : Measure Ω)
      {B' : Type} [Fintype B'] [DecidableEq B']
      (R : Ω → Matrix B' B ℂ)
      (F : Ω → Mat (A × B') →ₗ[ℂ] Mat (C × D))
      (hF : ∀ ω, LocalIntegralClosure n (F ω))
      (hlocal : Integrable (fun ω => choi (sandwich (R ω))) μ)
      (hchoi : Integrable (fun ω => choi ((F ω).comp (sandwich ((1 : Mat A) ⊗ₖ R ω)))) μ)
      (heffect : Integrable (fun ω => (R ω)ᴴ * R ω) μ)
      (hcomplete : (∫ ω, (R ω)ᴴ * R ω ∂μ) = 1) :
      LocalIntegralClosure (n + 1) (rightIntegralStep μ R F)

/-- Every channel in the explicit local integral closure is
CP, trace preserving, and completely PPT-preserving. -/
theorem LocalIntegralClosure.isPPTChannel
    {n : ℕ} {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    {F : Mat (A × B) →ₗ[ℂ] Mat (C × D)} (hF : LocalIntegralClosure n F) :
    IsPPTChannel F := by
  induction hF with
  | done => exact ObservationFiniteLOCC.FiniteLOCC.done.isPPTChannel
  | left n μ L F _ _ hchoi heffect hcomplete ih =>
      exact leftIntegralStep_isPPTChannel μ L F ih hchoi heffect hcomplete
  | right n μ R F _ _ hchoi heffect hcomplete ih =>
      exact rightIntegralStep_isPPTChannel μ R F ih hchoi heffect hcomplete

/-- The actual output of every channel in the local integral closure
obeys the same PSD-majorant Bell upper bound. This is a converse statement
and does not assert a measurable adaptive implementation. -/
theorem LocalIntegralClosure.bell_overlap_le_majorant
    {n : ℕ} {A B K : Type} [Fintype A] [Fintype B] [Fintype K]
    [DecidableEq A] [DecidableEq B] [DecidableEq K] [Nonempty K]
    {F : Mat (A × B) →ₗ[ℂ] Mat (K × K)} (hF : LocalIntegralClosure n F)
    (rho Q : Mat (A × B))
    (hplus : 0 ≤ Q + Third.pt rho) (hminus : 0 ≤ Q - Third.pt rho) :
    Third.rt ((BellChannelInput.bell : Mat (K × K)) * F rho) ≤
      Third.rt Q / (Fintype.card K : ℝ) := by
  have h := hF.isPPTChannel
  exact ObservationPPTBound.bell_overlap_le_majorant F h.1 h.2.1 h.2.2 rho Q hplus hminus

end Extensions.ObservationMeasuredLOCC
