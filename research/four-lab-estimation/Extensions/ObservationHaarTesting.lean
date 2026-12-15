import Extensions.ObservationQuantumTesting
import Extensions.ObservationTensorHaar
import Extensions.ObservationHermitianWitness

/-!
# Born laws for the actual persistent-frame Haar experiment

The source is copied first, a single unitary on the entire helper is reused
on every copy, and all other systems remain available to a collective POVM.
Positivity and normalization of the averaged matrix are derived from those
of the one-copy source. The Born-law and estimation-success integrals refer
to this same actual matrix-valued Haar average.
-/

open Matrix Finset MeasureTheory
open scoped Classical ComplexOrder MatrixOrder Kronecker Matrix.Norms.Elementwise
noncomputable section

namespace Extensions.ObservationHaarTesting

open ObservationQuantumTesting ObservationTensorInvariant ObservationTensorBlocks
open ObservationTensorHaar ObservationUnitaryHaar ObservationHermitianWitness

variable {I E H Q Ω : Type*}

local instance matrixContinuousENorm {P R : Type*} [Fintype P] [Fintype R] :
    ContinuousENorm (Matrix P R ℂ) := SeminormedAddGroup.toContinuousENorm

/-- Positivity of the literal finite tensor power, including zero copies. -/
theorem tensorPower_posSemidef [Fintype I] [Fintype Q]
    (W : Matrix Q Q ℂ) (hW : W.PosSemidef) :
    (tensorPower (I := I) W).PosSemidef := by
  let S := CFC.sqrt W
  have hS : Sᴴ = S := (CFC.sqrt_nonneg W).posSemidef.isHermitian.eq
  have he : W = Sᴴ * S := by
    rw [hS]
    exact (CFC.sqrt_mul_sqrt_self W hW.nonneg).symm
  rw [he, tensorPower_mul, ← tensorPower_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The trace of the actual finite tensor power is the corresponding power
of the one-copy trace. -/
theorem tensorPower_trace [Fintype I] [Fintype Q] (W : Matrix Q Q ℂ) :
    Matrix.trace (tensorPower (I := I) W) = Matrix.trace W ^ Fintype.card I := by
  change (∑ x : I → Q, ∏ i : I, W (x i) (x i)) =
    (∑ q : Q, W q q) ^ Fintype.card I
  calc
    _ = ∏ _i : I, ∑ q : Q, W q q :=
      (Fintype.prod_sum (fun (_i : I) (q : Q) => W q q)).symm
    _ = _ := by simp

theorem jointCopyMatrix_posSemidef [Fintype I] [Fintype E] [Fintype H]
    (W : Matrix (E × H) (E × H) ℂ) (hW : W.PosSemidef) :
    (jointCopyMatrix (I := I) W).PosSemidef :=
  (tensorPower_posSemidef (I := I) W hW).submatrix regroupCopies.symm

theorem jointCopyMatrix_trace [Fintype I] [Fintype E] [Fintype H]
    (W : Matrix (E × H) (E × H) ℂ) :
    Matrix.trace (jointCopyMatrix (I := I) W) =
      Matrix.trace W ^ Fintype.card I := by
  rw [← tensorPower_trace (I := I) W]
  exact (Equiv.sum_comp (regroupCopies (I := I) (E := E) (H := H))
    (fun z => jointCopyMatrix W z z)).symm

/-- The same helper unitary, reused on every copy, gives an actual unitary
on the grouped retained-and-helper register. -/
theorem jointFrame_star_mul [Fintype I] [Fintype E] [Fintype H]
    (U : Matrix.unitaryGroup H ℂ) :
    (((1 : Matrix (I → E) (I → E) ℂ) ⊗ₖ tensorPower (I := I) (U : Matrix H H ℂ))ᴴ *
      ((1 : Matrix (I → E) (I → E) ℂ) ⊗ₖ tensorPower (I := I) (U : Matrix H H ℂ))) = 1 := by
  have hU : (tensorPower (I := I) (U : Matrix H H ℂ))ᴴ * tensorPower U = 1 :=
    (tensorUnitary (I := I) U).property.1
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, hU]
  simp

theorem jointConjugate_posSemidef [Fintype I] [Fintype E] [Fintype H]
    (U : Matrix.unitaryGroup H ℂ) (W : Matrix (E × H) (E × H) ℂ)
    (hW : W.PosSemidef) : (jointConjugate (I := I) U W).PosSemidef :=
  (jointCopyMatrix_posSemidef W hW).mul_mul_conjTranspose_same _

theorem jointConjugate_trace [Fintype I] [Fintype E] [Fintype H]
    (U : Matrix.unitaryGroup H ℂ) (W : Matrix (E × H) (E × H) ℂ) :
    Matrix.trace (jointConjugate (I := I) U W) =
      Matrix.trace W ^ Fintype.card I := by
  unfold jointConjugate
  rw [Matrix.trace_mul_cycle, jointFrame_star_mul, Matrix.one_mul,
    jointCopyMatrix_trace]

theorem jointConjugate_isDensity [Fintype I] [Fintype E] [Fintype H]
    (U : Matrix.unitaryGroup H ℂ) (W : Matrix (E × H) (E × H) ℂ)
    (hW : IsDensity W) : IsDensity (jointConjugate (I := I) U W) := by
  refine ⟨jointConjugate_posSemidef U W hW.1, ?_⟩
  rw [jointConjugate_trace, hW.2, one_pow]

/-- Rotate the whole helper in the actual one-copy source, retaining its
entire complementary system. -/
def helperRotation [Fintype E] [Fintype H] (U : Matrix.unitaryGroup H ℂ)
    (W : Matrix (E × H) (E × H) ℂ) : Matrix (E × H) (E × H) ℂ :=
  ((1 : Matrix E E ℂ) ⊗ₖ (U : Matrix H H ℂ)) * W *
    ((1 : Matrix E E ℂ) ⊗ₖ (U : Matrix H H ℂ))ᴴ

theorem jointCopyMatrix_mul [Fintype I] [Fintype E] [Fintype H]
    (A B : Matrix (E × H) (E × H) ℂ) :
    jointCopyMatrix (I := I) (A * B) = jointCopyMatrix A * jointCopyMatrix B := by
  simp only [jointCopyMatrix_eq_reindex, tensorPower_mul, Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv _ _ regroupCopies.symm
    regroupCopies.symm regroupCopies.symm).symm

theorem jointCopyMatrix_conjTranspose [Fintype I]
    (A : Matrix (E × H) (E × H) ℂ) :
    jointCopyMatrix (I := I) Aᴴ = (jointCopyMatrix A)ᴴ := by
  ext x y
  simp only [jointCopyMatrix, copyBlock, Matrix.conjTranspose_apply, star_prod]

theorem jointCopyMatrix_helperFrame [Fintype I] [Fintype E] [Fintype H]
    (U : Matrix.unitaryGroup H ℂ) :
    jointCopyMatrix (I := I) ((1 : Matrix E E ℂ) ⊗ₖ (U : Matrix H H ℂ)) =
      (1 : Matrix (I → E) (I → E) ℂ) ⊗ₖ tensorPower (I := I) (U : Matrix H H ℂ) := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  have h := congrArg (fun A : Matrix (I → E) (I → E) ℂ => A x y)
    (tensorPower_one (I := I) (H := E))
  simp only [tensorPower] at h
  simp only [jointCopyMatrix, copyBlock, Matrix.kronecker_apply,
    Finset.prod_mul_distrib, tensorPower, h]

/-- The sampled matrix is exactly the regrouped tensor power of the source
rotated by that one fixed helper frame. No copy gets an independent frame. -/
theorem jointConjugate_eq_copies_helperRotation
    [Fintype I] [Fintype E] [Fintype H]
    (U : Matrix.unitaryGroup H ℂ) (W : Matrix (E × H) (E × H) ℂ) :
    jointConjugate (I := I) U W = jointCopyMatrix (I := I) (helperRotation U W) := by
  simp only [helperRotation, jointCopyMatrix_mul, jointCopyMatrix_conjTranspose,
    jointCopyMatrix_helperFrame, jointConjugate]

/-- A fixed-vector quadratic matrix functional is complex linear. -/
def quadraticLinear [Fintype Q] (x : Q → ℂ) : Matrix Q Q ℂ →ₗ[ℂ] ℂ where
  toFun A := star x ⬝ᵥ (A *ᵥ x)
  map_add' A B := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' c A := by simp [Matrix.smul_mulVec, dotProduct_smul]

/-- Positivity passes through an integrable matrix-valued average. This
uses the actual quadratic forms and Hermiticity, not an assumed density. -/
theorem integral_posSemidef [Fintype Q] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (f : T → Matrix Q Q ℂ) (hf : Integrable f μ)
    (hp : ∀ t, (f t).PosSemidef) : (∫ t, f t ∂μ).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨integral_isHermitian μ f hf (fun t => (hp t).isHermitian), ?_⟩
  intro x
  let L := (quadraticLinear x).toContinuousLinearMap
  change 0 ≤ L (∫ t, f t ∂μ)
  calc
    0 ≤ ∫ t, L (f t) ∂μ :=
      integral_nonneg (fun t => (hp t).dotProduct_mulVec_nonneg x)
    _ = L (∫ t, f t ∂μ) := L.integral_comp_comm hf

theorem jointTwirl_posSemidef [Fintype I] [Fintype E] [Fintype H]
    (W : Matrix (E × H) (E × H) ℂ) (hW : W.PosSemidef) :
    (jointTwirl (I := I) W).PosSemidef :=
  integral_posSemidef (unitaryHaar H) _ (integrable_jointConjugate W)
    (fun U => jointConjugate_posSemidef U W hW)

theorem jointTwirl_trace [Fintype I] [Fintype E] [Fintype H]
    (W : Matrix (E × H) (E × H) ℂ) :
    Matrix.trace (jointTwirl (I := I) W) = Matrix.trace W ^ Fintype.card I := by
  let L := (tracePairing (1 : Matrix ((I → E) × (I → H))
    ((I → E) × (I → H)) ℂ)).toContinuousLinearMap
  have he : ∀ X, L X = Matrix.trace X := by
    intro X
    change Matrix.trace (1 * X) = Matrix.trace X
    rw [Matrix.one_mul]
  calc
    _ = L (∫ U : Matrix.unitaryGroup H ℂ, jointConjugate (I := I) U W ∂unitaryHaar H) :=
      (he _).symm
    _ = ∫ U : Matrix.unitaryGroup H ℂ, L (jointConjugate (I := I) U W) ∂unitaryHaar H :=
      (L.integral_comp_comm (integrable_jointConjugate W)).symm
    _ = Matrix.trace W ^ Fintype.card I := by
      simp only [he, jointConjugate_trace]
      simp

/-- The averaged experimental input is a density matrix for every finite
number of copies, derived directly from the actual one-copy source. -/
theorem jointTwirl_isDensity [Fintype I] [Fintype E] [Fintype H]
    (W : Matrix (E × H) (E × H) ℂ) (hW : IsDensity W) :
    IsDensity (jointTwirl (I := I) W) := by
  refine ⟨jointTwirl_posSemidef W hW.1, ?_⟩
  rw [jointTwirl_trace, hW.2, one_pow]

/-- A finite real-linear functional can be integrated without changing the
physical matrix on which the POVM acts. -/
def bornLinear [Fintype Q] [Fintype Ω] (M : FinitePOVM Q Ω) (o : Ω) :
    Matrix Q Q ℂ →ₗ[ℝ] ℝ where
  toFun ρ := outcomeProbability M ρ o
  map_add' A B := by simp [outcomeProbability, Matrix.mul_add, Matrix.trace_add]
  map_smul' c A := by
    simp [outcomeProbability, Matrix.trace_smul, Complex.real_smul]

theorem integrable_outcomeProbability_jointConjugate
    [Fintype I] [Fintype E] [Fintype H] [Fintype Ω]
    (M : FinitePOVM ((I → E) × (I → H)) Ω)
    (W : Matrix (E × H) (E × H) ℂ) (o : Ω) :
    Integrable (fun U : Matrix.unitaryGroup H ℂ =>
      outcomeProbability M (jointConjugate (I := I) U W) o) (unitaryHaar H) := by
  exact (bornLinear M o).toContinuousLinearMap.integrable_comp
    (integrable_jointConjugate W)

/-- The Born law of the actual averaged matrix equals the average of the
conditional Born laws, with one helper frame held fixed across all copies. -/
theorem outcomeProbability_jointTwirl
    [Fintype I] [Fintype E] [Fintype H] [Fintype Ω]
    (M : FinitePOVM ((I → E) × (I → H)) Ω)
    (W : Matrix (E × H) (E × H) ℂ) (o : Ω) :
    outcomeProbability M (jointTwirl (I := I) W) o =
      ∫ U : Matrix.unitaryGroup H ℂ,
        outcomeProbability M (jointConjugate (I := I) U W) o ∂unitaryHaar H := by
  exact ((bornLinear M o).toContinuousLinearMap.integral_comp_comm
    (integrable_jointConjugate W)).symm

/-- The actual success event, determined by a fixed report and target value,
is also a finite real-linear functional of the input matrix. -/
def successLinear [Fintype Q] [Fintype Ω] (M : FinitePOVM Q Ω)
    (report : Ω → ℝ) (value error : ℝ) : Matrix Q Q ℂ →ₗ[ℝ] ℝ :=
  ∑ o, if |report o - value| ≤ error then bornLinear M o else 0

theorem successLinear_apply [Fintype Q] [Fintype Ω] (M : FinitePOVM Q Ω)
    (report : Ω → ℝ) (value error : ℝ) (ρ : Matrix Q Q ℂ) :
    successLinear M report value error ρ =
      successProbability M ρ report value error := by
  simp only [successLinear, LinearMap.sum_apply, successProbability]
  apply Finset.sum_congr rfl
  intro o _
  split_ifs <;> rfl

theorem integrable_successProbability_jointConjugate
    [Fintype I] [Fintype E] [Fintype H] [Fintype Ω]
    (M : FinitePOVM ((I → E) × (I → H)) Ω)
    (W : Matrix (E × H) (E × H) ℂ) (report : Ω → ℝ) (value error : ℝ) :
    Integrable (fun U : Matrix.unitaryGroup H ℂ =>
      successProbability M (jointConjugate (I := I) U W) report value error)
        (unitaryHaar H) := by
  let L := (successLinear M report value error).toContinuousLinearMap
  refine (L.integrable_comp (integrable_jointConjugate W)).congr ?_
  filter_upwards [] with U
  change successLinear M report value error (jointConjugate (I := I) U W) = _
  exact successLinear_apply M report value error _

/-- Estimation success in the actual averaged experiment is precisely the
Haar-average success over one fixed unknown helper basis reused on every copy.
This is not a pointwise guarantee for every unknown frame. -/
theorem successProbability_jointTwirl
    [Fintype I] [Fintype E] [Fintype H] [Fintype Ω]
    (M : FinitePOVM ((I → E) × (I → H)) Ω)
    (W : Matrix (E × H) (E × H) ℂ) (report : Ω → ℝ) (value error : ℝ) :
    successProbability M (jointTwirl (I := I) W) report value error =
      ∫ U : Matrix.unitaryGroup H ℂ,
        successProbability M (jointConjugate (I := I) U W) report value error
          ∂unitaryHaar H := by
  let L := (successLinear M report value error).toContinuousLinearMap
  have hL : ∀ X, L X = successProbability M X report value error := by
    intro X
    change successLinear M report value error X = _
    exact successLinear_apply M report value error X
  calc
    _ = L (jointTwirl (I := I) W) := (hL _).symm
    _ = ∫ U : Matrix.unitaryGroup H ℂ, L (jointConjugate (I := I) U W)
        ∂unitaryHaar H :=
      (L.integral_comp_comm (integrable_jointConjugate W)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with U
      exact hL _

/-- Direct physical two-point obstruction, with the density of the observed
inputs derived from the source rather than supplied as a premise. -/
theorem haar_success_obstruction
    [Fintype I] [Fintype E] [Fintype H] [Fintype Ω]
    (M : FinitePOVM ((I → E) × (I → H)) Ω)
    (W₀ W₁ : Matrix (E × H) (E × H) ℂ) (hW₀ : IsDensity W₀)
    (hsame : jointTwirl (I := I) W₀ = jointTwirl W₁)
    (report : Ω → ℝ) (value₀ value₁ error : ℝ)
    (hgap : 2 * error < |value₀ - value₁|) :
    successProbability M (jointTwirl W₀) report value₀ error +
      successProbability M (jointTwirl W₁) report value₁ error ≤ 1 :=
  equal_inputs_accuracy_obstruction M (jointTwirl_isDensity W₀ hW₀)
    hsame report value₀ value₁ error hgap

end Extensions.ObservationHaarTesting
