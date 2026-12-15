import Extensions.ObservationHaarTesting
import Extensions.ObservationLocalUnitaryOptimum
import Extensions.ObservationOneBitSource

/-!
# A finite-copy obstruction to estimating the actual Bell optimum

The pair of physical sources and its quantum operational targets are selected
internally. The observation is the full copied input averaged over one unknown
basis at C, held fixed on every copy. Every finite collective POVM and every
real reporting map obey the two-point accuracy obstruction. The target is
the known-source conversion value of the underlying source, not a conversion
value assigned to its Haar-averaged observation matrix.
-/

open Matrix Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Extensions.ObservationEstimation

-- Match the abstract copy interfaces' enumeration of finite function spaces.
local instance (m : ℕ) : DecidableEq (Fin m) := Classical.decEq (Fin m)

open ObservationCodedOperators ObservationCodedStates ObservationCodedLabels
open ObservationRealLabelQuantum ObservationOneBitSource
open ObservationQuantumTesting ObservationHaarTesting
open ObservationTensorHaar ObservationUnitaryHaar ObservationTensorBlocks
open ObservationLocalUnitaryOptimum ObservationExactLabelFidelity ObservationFiniteLOCC

/-- The exact carrier used by the inherited normalized Haar measure. -/
abbrev HaarUnitary (H : Type) [Fintype H] : Type :=
  @Matrix.unitaryGroup H (Classical.decEq H) inferInstance ℂ inferInstance inferInstance

/-- Change only the finite-instance membership proof of a unitary. Its
underlying matrix is unchanged, so the Haar measure itself is not moved. -/
def repackUnitary {Q : Type} {d0 d1 : DecidableEq Q} {f0 f1 : Fintype Q}
    (U : @Matrix.unitaryGroup Q d0 f0 ℂ _ _) :
    @Matrix.unitaryGroup Q d1 f1 ℂ _ _ :=
  ⟨U.val, by
    have hd : d0 = d1 := Subsingleton.elim _ _
    have hf : f0 = f1 := Subsingleton.elim _ _
    cases hd
    cases hf
    exact U.property⟩

theorem repackUnitary_val {Q : Type} {d0 d1 : DecidableEq Q} {f0 f1 : Fintype Q}
    (U : @Matrix.unitaryGroup Q d0 f0 ℂ _ _) :
    ((repackUnitary U : @Matrix.unitaryGroup Q d1 f1 ℂ _ _) : Matrix Q Q ℂ) =
      (U : Matrix Q Q ℂ) := rfl

variable {L : Type} [Fintype L]

/-- All retained systems and the complete C register are present in every
copy. This is a regrouping of tensor factors, not a partial trace. -/
abbrev ObservationSpace (L : Type) (m : ℕ) :=
  (Fin m → Retained (Fin 1) (Fin 1)) × (Fin m → (L × Helper (Fin 1)))

/-- The operational and Haar carriers contain the same actual unitary
matrix. Their differently represented identity matrices agree entrywise. -/
theorem helperView_rotateC_haar (U : HaarUnitary (L × Helper (Fin 1)))
    (W : Matrix (Source (Fin 1) (Fin 1) L) (Source (Fin 1) (Fin 1) L) ℂ) :
    helperView (rotateC (repackUnitary U) W) = helperRotation U (helperView W) := by
  rw [helperView_rotateC]
  unfold helperRotation
  congr 2 <;> ext x y <;>
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply] <;>
    split_ifs <;> rfl

/-- The literal C-only persistent-frame observation of the high source. -/
def observedHigh (m : ℕ) (p : L → ℝ) (c : L → Bool) :
    Matrix (ObservationSpace L m) (ObservationSpace L m) ℂ :=
  jointTwirl (I := Fin m) (helperView (realHighSource oneBitCode p c))

/-- The same observation experiment applied to the low source. -/
def observedLow (m : ℕ) (p : L → ℝ) (c : L → Bool) :
    Matrix (ObservationSpace L m) (ObservationSpace L m) ℂ :=
  jointTwirl (I := Fin m) (helperView (realLowSource oneBitCode p c))

/-- Conditional input before averaging: copies of one actual C-rotated
source. The same unitary is used on every preparation. -/
def conditionalHigh (m : ℕ) (p : L → ℝ) (c : L → Bool)
    (U : HaarUnitary (L × Helper (Fin 1))) :
    Matrix (ObservationSpace L m) (ObservationSpace L m) ℂ :=
  jointCopyMatrix (I := Fin m)
    (helperView (rotateC (repackUnitary U) (realHighSource oneBitCode p c)))

def conditionalLow (m : ℕ) (p : L → ℝ) (c : L → Bool)
    (U : HaarUnitary (L × Helper (Fin 1))) :
    Matrix (ObservationSpace L m) (ObservationSpace L m) ℂ :=
  jointCopyMatrix (I := Fin m)
    (helperView (rotateC (repackUnitary U) (realLowSource oneBitCode p c)))

theorem conditionalHigh_eq_jointConjugate (m : ℕ) (p : L → ℝ) (c : L → Bool)
    (U : HaarUnitary (L × Helper (Fin 1))) :
    conditionalHigh m p c U =
      jointConjugate (I := Fin m) U (helperView (realHighSource oneBitCode p c)) := by
  rw [jointConjugate_eq_copies_helperRotation]
  unfold conditionalHigh
  rw [helperView_rotateC_haar]

theorem conditionalLow_eq_jointConjugate (m : ℕ) (p : L → ℝ) (c : L → Bool)
    (U : HaarUnitary (L × Helper (Fin 1))) :
    conditionalLow m p c U =
      jointConjugate (I := Fin m) U (helperView (realLowSource oneBitCode p c)) := by
  rw [jointConjugate_eq_copies_helperRotation]
  unfold conditionalLow
  rw [helperView_rotateC_haar]

theorem conditionalHigh_isDensity {k : ℕ} {p : L → ℝ} {c : L → Bool}
    (h : OneBitCertificate k p c) (m : ℕ)
    (U : HaarUnitary (L × Helper (Fin 1))) :
    IsDensity (conditionalHigh m p c U) := by
  rw [conditionalHigh_eq_jointConjugate]
  exact jointConjugate_isDensity U _ ⟨h.highViewPositive, h.highViewTrace⟩

theorem conditionalLow_isDensity {k : ℕ} {p : L → ℝ} {c : L → Bool}
    (h : OneBitCertificate k p c) (m : ℕ)
    (U : HaarUnitary (L × Helper (Fin 1))) :
    IsDensity (conditionalLow m p c U) := by
  rw [conditionalLow_eq_jointConjugate]
  exact jointConjugate_isDensity U _ ⟨h.lowViewPositive, h.lowViewTrace⟩

theorem observedHigh_isDensity {k : ℕ} {p : L → ℝ} {c : L → Bool}
    (h : OneBitCertificate k p c) (m : ℕ) : IsDensity (observedHigh m p c) :=
  jointTwirl_isDensity _ ⟨h.highViewPositive, h.highViewTrace⟩

theorem observedLow_isDensity {k : ℕ} {p : L → ℝ} {c : L → Bool}
    (h : OneBitCertificate k p c) (m : ℕ) : IsDensity (observedLow m p c) :=
  jointTwirl_isDensity _ ⟨h.lowViewPositive, h.lowViewTrace⟩

/-- The complete laws agree for every allowed finite collective measurement,
including measurements entangled across all laboratories and copies. -/
theorem observed_outcome_laws_eq {k : ℕ} {p : L → ℝ} {c : L → Bool}
    (h : OneBitCertificate k p c) (m : ℕ) (hm : m ≤ k)
    {Ω : Type} [Fintype Ω] (M : FinitePOVM (ObservationSpace L m) Ω) :
    outcomeProbability M (observedHigh m p c) =
      outcomeProbability M (observedLow m p c) :=
  outcome_law_eq M (h.blindThrough m hm)

/-- Both accuracy probabilities refer to actual Born probabilities and the
exact operational values of the same internally constructed source pair. -/
theorem estimation_success_sum_le_one {k : ℕ} {p : L → ℝ} {c : L → Bool}
    (h : OneBitCertificate k p c) (m : ℕ) (hm : m ≤ k)
    {Ω : Type} [Fintype Ω] (M : FinitePOVM (ObservationSpace L m) Ω)
    (report : Ω → ℝ) :
    successProbability M (observedHigh m p c) report (highValue p c) (1 / 10) +
      successProbability M (observedLow m p c) report (lowValue p c) (1 / 10) ≤ 1 := by
  apply equal_inputs_accuracy_obstruction M (observedHigh_isDensity h m)
    (h.blindThrough m hm) report
  exact h.accuracyIntervalsDisjoint.trans_le (le_abs_self _)

theorem one_estimation_success_le_half {k : ℕ} {p : L → ℝ} {c : L → Bool}
    (h : OneBitCertificate k p c) (m : ℕ) (hm : m ≤ k)
    {Ω : Type} [Fintype Ω] (M : FinitePOVM (ObservationSpace L m) Ω)
    (report : Ω → ℝ) :
    successProbability M (observedHigh m p c) report (highValue p c) (1 / 10) ≤ 1 / 2 ∨
      successProbability M (observedLow m p c) report (lowValue p c) (1 / 10) ≤ 1 / 2 := by
  apply equal_inputs_one_success_le_half M (observedHigh_isDensity h m)
    (h.blindThrough m hm) report
  exact h.accuracyIntervalsDisjoint.trans_le (le_abs_self _)

theorem no_simultaneous_two_thirds_estimator {k : ℕ} {p : L → ℝ} {c : L → Bool}
    (h : OneBitCertificate k p c) (m : ℕ) (hm : m ≤ k)
    {Ω : Type} [Fintype Ω] (M : FinitePOVM (ObservationSpace L m) Ω)
    (report : Ω → ℝ) :
    ¬ (2 / 3 ≤ successProbability M (observedHigh m p c) report (highValue p c) (1 / 10) ∧
      2 / 3 ≤ successProbability M (observedLow m p c) report (lowValue p c) (1 / 10)) := by
  have hsum := estimation_success_sum_le_one h m hm M report
  rintro ⟨hhigh, hlow⟩
  linarith

theorem high_success_eq_haar_average (m : ℕ) (p : L → ℝ) (c : L → Bool)
    {Ω : Type} [Fintype Ω] (M : FinitePOVM (ObservationSpace L m) Ω)
    (report : Ω → ℝ) :
    successProbability M (observedHigh m p c) report (highValue p c) (1 / 10) =
      ∫ U : HaarUnitary (L × Helper (Fin 1)),
        successProbability M (conditionalHigh m p c U) report (highValue p c) (1 / 10)
          ∂unitaryHaar (L × Helper (Fin 1)) := by
  simp only [conditionalHigh_eq_jointConjugate]
  exact successProbability_jointTwirl M _ report _ _

theorem low_success_eq_haar_average (m : ℕ) (p : L → ℝ) (c : L → Bool)
    {Ω : Type} [Fintype Ω] (M : FinitePOVM (ObservationSpace L m) Ω)
    (report : Ω → ℝ) :
    successProbability M (observedLow m p c) report (lowValue p c) (1 / 10) =
      ∫ U : HaarUnitary (L × Helper (Fin 1)),
        successProbability M (conditionalLow m p c U) report (lowValue p c) (1 / 10)
          ∂unitaryHaar (L × Helper (Fin 1)) := by
  simp only [conditionalLow_eq_jointConjugate]
  exact successProbability_jointTwirl M _ report _ _

/-- A guarantee valid at every fixed C frame would also hold on the Haar
average. Thus a uniform two-thirds estimator is excluded, without claiming
that every individual frame is hard for every measurement. -/
theorem no_uniform_two_thirds_estimator {k : ℕ} {p : L → ℝ} {c : L → Bool}
    (h : OneBitCertificate k p c) (m : ℕ) (hm : m ≤ k)
    {Ω : Type} [Fintype Ω] (M : FinitePOVM (ObservationSpace L m) Ω)
    (report : Ω → ℝ) :
    ¬ ((∀ U : HaarUnitary (L × Helper (Fin 1)),
        2 / 3 ≤ successProbability M (conditionalHigh m p c U) report (highValue p c) (1 / 10)) ∧
      (∀ U : HaarUnitary (L × Helper (Fin 1)),
        2 / 3 ≤ successProbability M (conditionalLow m p c U) report (lowValue p c) (1 / 10))) := by
  rintro ⟨hh, hl⟩
  apply no_simultaneous_two_thirds_estimator h m hm M report
  constructor
  · rw [high_success_eq_haar_average]
    have hi := integrable_successProbability_jointConjugate M
      (helperView (realHighSource oneBitCode p c)) report (highValue p c) (1 / 10)
    simp only [conditionalHigh_eq_jointConjugate] at hh ⊢
    have hb := integral_mono (integrable_const (2 / 3 : ℝ)) hi hh
    simpa using hb
  · rw [low_success_eq_haar_average]
    have hi := integrable_successProbability_jointConjugate M
      (helperView (realLowSource oneBitCode p c)) report (lowValue p c) (1 / 10)
    simp only [conditionalLow_eq_jointConjugate] at hl ⊢
    have hb := integral_mono (integrable_const (2 / 3 : ℝ)) hi hl
    simpa using hb

/-- A source certificate together with an actual statistical obstruction.
The universally quantified measurement sees the whole copied system, and
the same measurement/report is used at both source hypotheses. -/
structure FidelityEstimationCertificate (k : ℕ) (p : L → ℝ) (c : L → Bool) : Prop
    extends OneBitCertificate k p c where
  highOrbitOptimum : ∀ U : HaarUnitary (L × Helper (Fin 1)),
    IsGreatest (bellValues (fun F => FiniteLOCC F)
      (rotateC (repackUnitary U) (realHighSource oneBitCode p c))) (highValue p c)
  lowOrbitOptimum : ∀ U : HaarUnitary (L × Helper (Fin 1)),
    IsGreatest (bellValues (fun F => FiniteLOCC F)
      (rotateC (repackUnitary U) (realLowSource oneBitCode p c))) (lowValue p c)
  highObservationDensity : ∀ m : ℕ, IsDensity (observedHigh m p c)
  lowObservationDensity : ∀ m : ℕ, IsDensity (observedLow m p c)
  accuracyObstruction : ∀ (m : ℕ), m ≤ k → ∀ (Ω : Type) [Fintype Ω]
    (M : FinitePOVM (ObservationSpace L m) Ω) (report : Ω → ℝ),
    successProbability M (observedHigh m p c) report (highValue p c) (1 / 10) ≤ 1 / 2 ∨
      successProbability M (observedLow m p c) report (lowValue p c) (1 / 10) ≤ 1 / 2

theorem fidelityEstimationCertificate {k : ℕ} {p : L → ℝ} {c : L → Bool}
    (h : OneBitCertificate k p c) : FidelityEstimationCertificate k p c where
  toOneBitCertificate := h
  highOrbitOptimum U := rotated_finiteLOCC_maximum h.highOptimum (repackUnitary U)
  lowOrbitOptimum U := rotated_finiteLOCC_maximum h.lowOptimum (repackUnitary U)
  highObservationDensity := observedHigh_isDensity h
  lowObservationDensity := observedLow_isDensity h
  accuracyObstruction m hm _Ω _ M report := one_estimation_success_le_half h m hm M report

/-- For every requested copy threshold, the actual code, positive normalized
labels, source density matrices, exact Bell optima, geometry, dimensions,
persistent-frame equality and finite-POVM estimation obstruction are all
obtained internally. There is no supplied indistinguishability, optimality,
measurement-probability, or source-normalization premise. -/
theorem exists_fidelity_estimation_obstruction (k : ℕ) (hk : 3 ≤ k) :
    ∃ ℓ : ℕ, ∃ p : Fin ℓ → ℝ, ∃ c : Fin ℓ → Bool,
      FidelityEstimationCertificate k p c := by
  obtain ⟨ℓ, p, c, h⟩ := exists_oneBit_certificate k hk
  exact ⟨ℓ, p, c, fidelityEstimationCertificate h⟩

#print axioms exists_fidelity_estimation_obstruction

end Extensions.ObservationEstimation
