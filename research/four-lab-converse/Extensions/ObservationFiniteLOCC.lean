import Extensions.ObservationLocalOperations

/-!
# Finite adaptive local Kraus protocols

The protocol grammar permits either party to apply a complete finite
local instrument and announce its outcome. Every continuation may depend
on that outcome, and the post-instrument local dimension may also depend
on it. Operators are rectangular, allowing local ancillary memory and
discarding. The resulting channel sums every branch unconditionally.

The theorem is about this explicit finite, fully refined Kraus-instrument
grammar. It does not assert an inclusion for continuous outcome spaces.
-/

noncomputable section

namespace Extensions.ObservationFiniteLOCC

open Matrix Finset BellCompletion ObservationLocalOperations
open BellChannelRepresentation (CompletelyPositive)
open PPTDistillationChannel (transposeConjugate)
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker

section AdaptiveSteps

/-- Completeness and trace-preserving continuations retain the entire
input trace, even with branch-dependent intermediate dimensions. -/
theorem adaptive_kraus_trace
    {In Out S : Type} [Fintype In] [Fintype Out] [Fintype S] [DecidableEq In]
    {Mid : S → Type} [∀ s, Fintype (Mid s)]
    (V : ∀ s, Matrix (Mid s) In ℂ)
    (F : ∀ s, Mat (Mid s) →ₗ[ℂ] Mat Out)
    (hF : ∀ s X, (F s X).trace = X.trace)
    (hcomplete : ∑ s, (V s)ᴴ * V s = 1) (X : Mat In) :
    (∑ s, F s (sandwich (V s) X)).trace = X.trace := by
  rw [Matrix.trace_sum]
  calc
    ∑ s, (F s (sandwich (V s) X)).trace =
        ∑ s, (((V s)ᴴ * V s) * X).trace := by
          apply Finset.sum_congr rfl
          intro s _
          rw [hF, sandwich_apply, Matrix.trace_mul_cycle]
    _ = ((∑ s, (V s)ᴴ * V s) * X).trace := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = X.trace := by rw [hcomplete, one_mul]

theorem left_complete
    {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
    [DecidableEq A] [DecidableEq B]
    {A' : S → Type} [∀ s, Fintype (A' s)]
    (L : ∀ s, Matrix (A' s) A ℂ)
    (hcomplete : ∑ s, (L s)ᴴ * L s = 1) :
    ∑ s, (L s ⊗ₖ (1 : Mat B))ᴴ * (L s ⊗ₖ (1 : Mat B)) = 1 := by
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul]
  have he : (∑ s, ((L s)ᴴ * L s) ⊗ₖ (1 : Mat B)) =
      (∑ s, (L s)ᴴ * L s) ⊗ₖ (1 : Mat B) := by
    ext p q
    simp [Matrix.sum_apply, Finset.sum_mul]
  rw [he, hcomplete, Matrix.one_kronecker_one]

theorem right_complete
    {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
    [DecidableEq A] [DecidableEq B]
    {B' : S → Type} [∀ s, Fintype (B' s)]
    (R : ∀ s, Matrix (B' s) B ℂ)
    (hcomplete : ∑ s, (R s)ᴴ * R s = 1) :
    ∑ s, ((1 : Mat A) ⊗ₖ R s)ᴴ * ((1 : Mat A) ⊗ₖ R s) = 1 := by
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul]
  have he : (∑ s, (1 : Mat A) ⊗ₖ ((R s)ᴴ * R s)) =
      (1 : Mat A) ⊗ₖ (∑ s, (R s)ᴴ * R s) := by
    ext p q
    simp [Matrix.sum_apply, Finset.mul_sum]
  rw [he, hcomplete, Matrix.one_kronecker_one]

/-- Announced left-local outcome followed by its selected continuation. -/
def leftStep
    {A B C D S : Type} [Fintype A] [Fintype B] [Fintype S] [DecidableEq B]
    {A' : S → Type}
    (L : ∀ s, Matrix (A' s) A ℂ)
    (F : ∀ s, Mat (A' s × B) →ₗ[ℂ] Mat (C × D)) :
    Mat (A × B) →ₗ[ℂ] Mat (C × D) :=
  ∑ s, (F s).comp (sandwich (L s ⊗ₖ (1 : Mat B)))

/-- Announced right-local outcome followed by its selected continuation. -/
def rightStep
    {A B C D S : Type} [Fintype A] [Fintype B] [Fintype S] [DecidableEq A]
    {B' : S → Type}
    (R : ∀ s, Matrix (B' s) B ℂ)
    (F : ∀ s, Mat (A × B' s) →ₗ[ℂ] Mat (C × D)) :
    Mat (A × B) →ₗ[ℂ] Mat (C × D) :=
  ∑ s, (F s).comp (sandwich ((1 : Mat A) ⊗ₖ R s))

theorem leftStep_isPPTChannel
    {A B C D S : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype S] [DecidableEq A] [DecidableEq B]
    {A' : S → Type} [∀ s, Fintype (A' s)]
    (L : ∀ s, Matrix (A' s) A ℂ)
    (F : ∀ s, Mat (A' s × B) →ₗ[ℂ] Mat (C × D))
    (hcomplete : ∑ s, (L s)ᴴ * L s = 1)
    (hF : ∀ s, IsPPTChannel (F s)) : IsPPTChannel (leftStep L F) := by
  refine ⟨?_, ?_, ?_⟩
  · exact completelyPositive_sum _ fun s =>
      completelyPositive_comp _ _ (hF s).1 (sandwich_completelyPositive _)
  · intro X
    simp only [leftStep, LinearMap.sum_apply, LinearMap.comp_apply]
    exact adaptive_kraus_trace _ _ (fun s => (hF s).2.1) (left_complete L hcomplete) X
  · unfold leftStep
    rw [transposeConjugate_sum]
    apply completelyPositive_sum
    intro s
    rw [transposeConjugate_comp]
    exact completelyPositive_comp _ _ (hF s).2.2 (product_sandwich_ppt _ _)

theorem rightStep_isPPTChannel
    {A B C D S : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype S] [DecidableEq A] [DecidableEq B]
    {B' : S → Type} [∀ s, Fintype (B' s)]
    (R : ∀ s, Matrix (B' s) B ℂ)
    (F : ∀ s, Mat (A × B' s) →ₗ[ℂ] Mat (C × D))
    (hcomplete : ∑ s, (R s)ᴴ * R s = 1)
    (hF : ∀ s, IsPPTChannel (F s)) : IsPPTChannel (rightStep R F) := by
  refine ⟨?_, ?_, ?_⟩
  · exact completelyPositive_sum _ fun s =>
      completelyPositive_comp _ _ (hF s).1 (sandwich_completelyPositive _)
  · intro X
    simp only [rightStep, LinearMap.sum_apply, LinearMap.comp_apply]
    exact adaptive_kraus_trace _ _ (fun s => (hF s).2.1) (right_complete R hcomplete) X
  · unfold rightStep
    rw [transposeConjugate_sum]
    apply completelyPositive_sum
    intro s
    rw [transposeConjugate_comp]
    exact completelyPositive_comp _ _ (hF s).2.2 (product_sandwich_ppt _ _)

end AdaptiveSteps

/-- Finite adaptive LOCC with fully refined finite Kraus outcomes.

Each constructor states a genuine local completeness identity. The
continuation and local intermediate Hilbert space may depend on the
announced outcome. No PPT or fidelity premise occurs in this grammar. -/
inductive FiniteLOCC :
    {A B C D : Type} →
    [Fintype A] → [Fintype B] → [Fintype C] → [Fintype D] →
    [DecidableEq A] → [DecidableEq B] → [DecidableEq C] → [DecidableEq D] →
    (Mat (A × B) →ₗ[ℂ] Mat (C × D)) → Prop where
  | done {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
      FiniteLOCC (LinearMap.id : Mat (A × B) →ₗ[ℂ] Mat (A × B))
  | left {A B C D S : Type}
      [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype S]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {A' : S → Type} [∀ s, Fintype (A' s)] [∀ s, DecidableEq (A' s)]
      (L : ∀ s, Matrix (A' s) A ℂ)
      (hcomplete : ∑ s, (L s)ᴴ * L s = 1)
      (F : ∀ s, Mat (A' s × B) →ₗ[ℂ] Mat (C × D))
      (hF : ∀ s, FiniteLOCC (F s)) : FiniteLOCC (leftStep L F)
  | right {A B C D S : Type}
      [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype S]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {B' : S → Type} [∀ s, Fintype (B' s)] [∀ s, DecidableEq (B' s)]
      (R : ∀ s, Matrix (B' s) B ℂ)
      (hcomplete : ∑ s, (R s)ᴴ * R s = 1)
      (F : ∀ s, Mat (A × B' s) →ₗ[ℂ] Mat (C × D))
      (hF : ∀ s, FiniteLOCC (F s)) : FiniteLOCC (rightStep R F)

/-- Every protocol in the explicit finite adaptive local grammar is
completely positive, trace preserving, and completely PPT-preserving. -/
theorem FiniteLOCC.isPPTChannel
    {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    {F : Mat (A × B) →ₗ[ℂ] Mat (C × D)} (hF : FiniteLOCC F) :
    IsPPTChannel F := by
  induction hF with
  | @done A₀ B₀ _ _ _ _ =>
      refine ⟨?_, ?_, ?_⟩
      · intro Anc _ _ X hX
        exact hX
      · intro X
        rfl
      · intro Anc _ _ X hX
        have he : transposeConjugate
            (LinearMap.id : Mat (A₀ × B₀) →ₗ[ℂ] Mat (A₀ × B₀)) = LinearMap.id := by
          ext X p q
          exact congrArg (fun M => M p q) (Third.pt_twice X)
        rw [he]
        exact hX
  | left L hcomplete F _ ih => exact leftStep_isPPTChannel L F hcomplete ih
  | right R hcomplete F _ ih => exact rightStep_isPPTChannel R F hcomplete ih

/-- The generic PSD-majorant bound applies directly to the actual
unconditional output of every protocol in the finite local grammar. -/
theorem FiniteLOCC.bell_overlap_le_majorant
    {A B K : Type} [Fintype A] [Fintype B] [Fintype K]
    [DecidableEq A] [DecidableEq B] [DecidableEq K] [Nonempty K]
    {F : Mat (A × B) →ₗ[ℂ] Mat (K × K)} (hF : FiniteLOCC F)
    (rho Q : Mat (A × B))
    (hplus : 0 ≤ Q + Third.pt rho) (hminus : 0 ≤ Q - Third.pt rho) :
    Third.rt ((BellChannelInput.bell : Mat (K × K)) * F rho) ≤
      Third.rt Q / (Fintype.card K : ℝ) := by
  have h := hF.isPPTChannel
  exact ObservationPPTBound.bell_overlap_le_majorant F h.1 h.2.1 h.2.2 rho Q hplus hminus

end Extensions.ObservationFiniteLOCC
