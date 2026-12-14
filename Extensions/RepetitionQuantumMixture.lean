import Extensions.RepetitionConditioning
import Extensions.RepetitionTomography
import Extensions.RepetitionClassical
import Extensions.RepetitionSelection
import Extensions.RepetitionTraceNorm

/-!
# Actual conditional quantum states and finite product mixtures

The classical conditional means are realized by positive matrix branches of
the literal local POVM. Null branches use the maximally mixed density.
-/

noncomputable section

namespace Extensions.RepetitionQuantumMixture

open Matrix Finset
open RepetitionConditioning RepetitionTomography RepetitionClassical
open scoped Classical MatrixOrder ComplexOrder Kronecker

private theorem card_fintype_irrel {A : Type} (F G : Fintype A) :
    @Fintype.card A F = @Fintype.card A G :=
  congrArg (fun T => @Fintype.card A T) (Subsingleton.elim F G)

section LocalConditioning

variable {H B Z : Type} [Fintype H] [DecidableEq H] [Fintype B] [Fintype Z]

/-- Joint Born distribution of the explicit local measurement and a helper POVM. -/
def jointLaw (ρ : Matrix (H × B) (H × B) ℂ) (E : Z → Matrix B B ℂ)
    (ω : Outcome H × Z) : ℝ := Third.rt (ρ * (effect ω.1 ⊗ₖ E ω.2))

omit [Fintype Z] in
theorem jointLaw_nonneg (ρ : Matrix (H × B) (H × B) ℂ) (hρ : 0 ≤ ρ)
    (E : Z → Matrix B B ℂ) (hE : ∀ z, 0 ≤ E z) (ω : Outcome H × Z) :
    0 ≤ jointLaw ρ E ω := by
  simpa only [Third.rt, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, jointLaw] using
    Third.tr_mono hρ ((effect_nonneg ω.1).posSemidef.kronecker (hE ω.2).posSemidef).nonneg

variable [Nonempty H]

omit [Fintype Z] in
theorem jointLaw_sum_left (ρ : Matrix (H × B) (H × B) ℂ)
    (E : Z → Matrix B B ℂ) (z : Z) :
    ∑ a : Outcome H, jointLaw ρ E (a, z) = Third.rt (conditional ρ (E z)) := by
  have hs : ∑ a : Outcome H, effect a ⊗ₖ E z = (∑ a : Outcome H, effect a) ⊗ₖ E z := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  simp only [jointLaw, Third.rt, ← Complex.re_sum, ← Matrix.trace_sum,
    ← Matrix.mul_sum, hs, sum_effect, conditional_trace]
  apply congrArg (fun M : Matrix H H ℂ => (ρ * (M ⊗ₖ E z)).trace.re)
  ext a b
  by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

theorem jointLaw_isProb (ρ : Matrix (H × B) (H × B) ℂ) (hρ : 0 ≤ ρ)
    (htrace : ρ.trace = 1) (E : Z → Matrix B B ℂ) (hE : ∀ z, 0 ≤ E z)
    (hsum : ∑ z, E z = 1) : IsProb (jointLaw ρ E) := by
  refine ⟨jointLaw_nonneg ρ hρ E hE, ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [jointLaw_sum_left]
  exact (conditional_weights ρ hρ htrace E hE hsum).2

theorem jointLaw_fiberMass (ρ : Matrix (H × B) (H × B) ℂ)
    (E : Z → Matrix B B ℂ) (z : Z) :
    fiberMass (jointLaw ρ E) Prod.snd z = Third.rt (conditional ρ (E z)) := by
  rw [fiberMass, Finset.sum_filter, Fintype.sum_prod_type]
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using jointLaw_sum_left ρ E z

omit [Nonempty H] [Fintype Z] in
theorem conditional_probabilities (ρ : Matrix (H × B) (H × B) ℂ)
    (E : Z → Matrix B B ℂ) (a : Outcome H) (z : Z) :
    probabilities (conditional ρ (E z)) a = jointLaw ρ E (a, z) := by
  unfold probabilities RepetitionTomography.measure jointLaw Third.rt
  rw [Matrix.trace_mul_comm, conditional_pairing]

omit [Nonempty H] [Fintype B] [Fintype Z] in
theorem probabilities_real_smul (c : ℝ) (A : Matrix H H ℂ) (a : Outcome H) :
    probabilities (c • A) a = c * probabilities A a := by
  simp only [probabilities, RepetitionTomography.measure, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- The actual local density after the helper outcome, with a genuine null fallback. -/
def conditionalState (ρ : Matrix (H × B) (H × B) ℂ) (E : Z → Matrix B B ℂ)
    (z : Z) : Matrix H H ℂ := normalize (conditional ρ (E z)) maximallyMixed

omit [Nonempty H] [Fintype Z] [DecidableEq H] in
theorem conditionalState_nonneg (ρ : Matrix (H × B) (H × B) ℂ) (hρ : 0 ≤ ρ)
    (E : Z → Matrix B B ℂ) (hE : ∀ z, 0 ≤ E z) (z : Z) :
    0 ≤ conditionalState ρ E z :=
  normalize_nonneg _ _ (conditional_nonneg ρ hρ _ (hE z)) maximallyMixed_nonneg

omit [Fintype Z] [DecidableEq H] in
theorem conditionalState_trace (ρ : Matrix (H × B) (H × B) ℂ) (hρ : 0 ≤ ρ)
    (E : Z → Matrix B B ℂ) (hE : ∀ z, 0 ≤ E z) (z : Z) :
    (conditionalState ρ E z).trace = 1 :=
  normalize_trace _ _ (conditional_nonneg ρ hρ _ (hE z)) maximallyMixed_trace

/-- The conditional state has exactly the classical conditional Born vector. -/
theorem conditionalState_probabilities (ρ : Matrix (H × B) (H × B) ℂ)
    (E : Z → Matrix B B ℂ) (z : Z) :
    probabilities (conditionalState ρ E z) =
      conditionalMean (jointLaw ρ E) Prod.snd
        (fun ω a => if ω.1 = a then 1 else 0)
        (fun _ => probabilities (maximallyMixed : Matrix H H ℂ)) z := by
  funext a
  unfold conditionalState RepetitionConditioning.normalize conditionalMean
  rw [jointLaw_fiberMass]
  split
  · rfl
  · rw [probabilities_real_smul, conditional_probabilities]
    congr 1
    simp [Finset.sum_filter, Fintype.sum_prod_type, mul_ite]

omit [Nonempty H] [Fintype Z] in
theorem jointLaw_real_smul (c : ℝ) (ρ : Matrix (H × B) (H × B) ℂ)
    (E : Z → Matrix B B ℂ) (ω : Outcome H × Z) :
    jointLaw (c • ρ) E ω = c * jointLaw ρ E ω := by
  simp only [jointLaw, Third.rt, Matrix.smul_mul, Matrix.trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

omit [Nonempty H] [Fintype Z] in
theorem jointLaw_sum {T : Type} [Fintype T]
    (ρ : T → Matrix (H × B) (H × B) ℂ) (E : Z → Matrix B B ℂ) (ω : Outcome H × Z) :
    jointLaw (∑ t, ρ t) E ω = ∑ t, jointLaw (ρ t) E ω := by
  simp only [jointLaw, Third.rt, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

end LocalConditioning

section Coordinates

open RepetitionSelection

variable {I K H : Type} [Fintype I] [Fintype K] [Fintype H]

/-- Lift a selected-coordinate test by identities on all omitted coordinates. -/
def coordinateLift (e : K ↪ I) (X : Matrix (K → H) (K → H) ℂ) :
    Matrix (I → H) (I → H) ℂ := by
  let : DecidableEq (Omitted e → H) := Classical.decEq _
  exact (X ⊗ₖ (1 : Matrix (Omitted e → H) (Omitted e → H) ℂ)).submatrix
    (splitWords e).symm (splitWords e).symm

theorem coordinateLift_nonneg (e : K ↪ I) (X : Matrix (K → H) (K → H) ℂ)
    (hX : 0 ≤ X) : 0 ≤ coordinateLift e X := by
  let : DecidableEq (Omitted e → H) := Classical.decEq _
  exact ((hX.posSemidef.kronecker Matrix.PosSemidef.one).submatrix (splitWords e).symm).nonneg

theorem trace_pair_submatrix_equiv {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (M N : Matrix B B ℂ) :
    (M.submatrix e e * N.submatrix e e).trace = (M * N).trace := by
  rw [Matrix.submatrix_mul_equiv]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

variable [DecidableEq I] [DecidableEq K] [DecidableEq H]

omit [DecidableEq H] in
/-- Exact trace duality for the actual selected-coordinate partial trace. -/
theorem coordinateMarginal_pairing (e : K ↪ I)
    (ρ : Matrix (I → H) (I → H) ℂ) (X : Matrix (K → H) (K → H) ℂ) :
    (coordinateMarginal e ρ * X).trace = (ρ * coordinateLift e X).trace := by
  let : DecidableEq (Omitted e → H) := Classical.decEq _
  rw [coordinateMarginal, partialTrace_pairing]
  have hl : (coordinateLift e X).submatrix (splitWords e) (splitWords e) =
      X ⊗ₖ (1 : Matrix (Omitted e → H) (Omitted e → H) ℂ) := by
    ext a b
    simp only [coordinateLift, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  exact (congrArg (fun T => (ρ.submatrix (splitWords e) (splitWords e) * T).trace)
    hl.symm).trans (trace_pair_submatrix_equiv (splitWords e) ρ (coordinateLift e X))

omit [DecidableEq K] in
/-- The literal tensor POVM factors under the selected/omitted word equivalence. -/
theorem tensorEffect_split (e : K ↪ I) (x : K → Outcome H) (z : Omitted e → Outcome H) :
    (tensorEffect (splitWords e (x, z))).submatrix (splitWords e) (splitWords e) =
      tensorEffect x ⊗ₖ tensorEffect z := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  simp only [Matrix.submatrix_apply, tensorEffect, RepetitionPolar.productMatrix,
    Matrix.kroneckerMap_apply]
  calc
    ∏ i : I, effect (splitWords e (x, z) i) (splitWords e (a, a') i) (splitWords e (b, b') i) =
        ∏ i : K ⊕ Omitted e, effect (splitWords e (x, z) (splitIndex e i))
          (splitWords e (a, a') (splitIndex e i)) (splitWords e (b, b') (splitIndex e i)) :=
      (Fintype.prod_equiv (splitIndex e) _ _ (fun _ => rfl)).symm
    _ = _ := by
      simp only [Fintype.prod_sum_type, splitIndex_inl, splitIndex_inr,
        splitWords_apply_selected, splitWords_apply_omitted]

variable [Nonempty H]

/-- Measuring an actual marginal gives the actual marginal outcome law. -/
theorem tensorMeasure_coordinateMarginal (e : K ↪ I)
    (ρ : Matrix (I → H) (I → H) ℂ) (x : K → Outcome H) :
    tensorMeasure (coordinateMarginal e ρ) x =
      ∑ z : Omitted e → Outcome H, tensorMeasure ρ (splitWords e (x, z)) := by
  let : DecidableEq (Omitted e → H) := Classical.decEq _
  have hsum : (∑ z : Omitted e → Outcome H, tensorEffect z) =
      (1 : Matrix (Omitted e → H) (Omitted e → H) ℂ) := by
    ext a b
    have h := congrArg (fun M : Matrix (Omitted e → H) (Omitted e → H) ℂ => M a b)
      (sum_tensorEffect (I := Omitted e) (H := H))
    by_cases hab : a = b <;> simpa [Matrix.sum_apply, Matrix.one_apply, hab] using h
  have hs : ∑ z : Omitted e → Outcome H, tensorEffect x ⊗ₖ tensorEffect z =
      tensorEffect x ⊗ₖ (1 : Matrix (Omitted e → H) (Omitted e → H) ℂ) := by
    calc
      _ = tensorEffect x ⊗ₖ (∑ z : Omitted e → Outcome H, tensorEffect z) := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
      _ = _ := congrArg (fun T => tensorEffect x ⊗ₖ T) hsum
  unfold tensorMeasure
  rw [Matrix.trace_mul_comm, coordinateMarginal, partialTrace_pairing]
  apply (congrArg (fun T => (ρ.submatrix (splitWords e) (splitWords e) * T).trace) hs.symm).trans
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← tensorEffect_split, trace_pair_submatrix_equiv, Matrix.trace_mul_comm]

theorem tensorProbabilities_coordinateMarginal (e : K ↪ I)
    (ρ : Matrix (I → H) (I → H) ℂ) (x : K → Outcome H) :
    tensorProbabilities (coordinateMarginal e ρ) x =
      ∑ z : Omitted e → Outcome H, tensorProbabilities ρ (splitWords e (x, z)) := by
  simp only [tensorProbabilities, tensorMeasure_coordinateMarginal, Complex.re_sum]

omit [Fintype H] [Nonempty H] in
theorem sum_splitWords_indicator {Q : Type} [Fintype Q] [DecidableEq Q] (e : K ↪ I)
    (p : (I → Q) → ℝ) (x : K → Q) :
    ∑ z : Omitted e → Q, p (splitWords e (x, z)) =
      ∑ ω : I → Q, p ω * if (fun k => ω (e k)) = x then 1 else 0 := by
  symm
  calc
    (∑ ω : I → Q, p ω * (if (fun k => ω (e k)) = x then 1 else 0)) =
        ∑ v : (K → Q) × (Omitted e → Q), p (splitWords e v) *
          (if (fun k => splitWords e v (e k)) = x then 1 else 0) :=
      (Fintype.sum_equiv (splitWords e) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [splitWords_apply_selected, mul_ite, mul_one, mul_zero]
      simp

theorem tensorProbabilities_coordinateMarginal_event (e : K ↪ I)
    (ρ : Matrix (I → H) (I → H) ℂ) (x : K → Outcome H) :
    tensorProbabilities (coordinateMarginal e ρ) x =
      ∑ ω : I → Outcome H, tensorProbabilities ρ ω *
        if (fun k => ω (e k)) = x then 1 else 0 := by
  exact (tensorProbabilities_coordinateMarginal e ρ x).trans
    (sum_splitWords_indicator e (tensorProbabilities ρ) x)

/-- Exact expectation pushforward for any selected-coordinate outcome statistic. -/
theorem coordinateMarginal_expectation (e : K ↪ I)
    (ρ : Matrix (I → H) (I → H) ℂ) (f : (K → Outcome H) → ℝ) :
    (∑ x : K → Outcome H, tensorProbabilities (coordinateMarginal e ρ) x * f x) =
      ∑ ω : I → Outcome H, tensorProbabilities ρ ω * f (fun k => ω (e k)) := by
  simp only [tensorProbabilities_coordinateMarginal, Finset.sum_mul]
  calc
    _ = ∑ v : (K → Outcome H) × (Omitted e → Outcome H),
        tensorProbabilities ρ (splitWords e v) * f v.1 :=
      (Fintype.sum_prod_type (fun v : (K → Outcome H) × (Omitted e → Outcome H) =>
        tensorProbabilities ρ (splitWords e v) * f v.1)).symm
    _ = _ := by
      apply Fintype.sum_equiv (splitWords e)
      rintro ⟨x, z⟩
      simp only [splitWords_apply_selected]

omit [Fintype K] [DecidableEq K] in
theorem tensorProbabilities_isProb (ρ : Matrix (I → H) (I → H) ℂ)
    (hρ : 0 ≤ ρ) (ht : ρ.trace = 1) : IsProb (tensorProbabilities ρ) :=
  ⟨tensorMeasure_re_nonneg ρ hρ, sum_tensorProbabilities ρ ht⟩

omit [Nonempty H] [Fintype K] in
theorem tensorProbabilities_real_smul (c : ℝ) (A : Matrix (I → H) (I → H) ℂ)
    (o : I → Outcome H) : tensorProbabilities (c • A) o = c * tensorProbabilities A o := by
  simp only [tensorProbabilities, tensorMeasure, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

omit [Nonempty H] [Fintype K] in
theorem tensorProbabilities_sum {Z : Type} [Fintype Z]
    (A : Z → Matrix (I → H) (I → H) ℂ) (o : I → Outcome H) :
    tensorProbabilities (∑ z, A z) o = ∑ z, tensorProbabilities (A z) o := by
  simp only [tensorProbabilities, tensorMeasure, Matrix.mul_sum, Matrix.trace_sum,
    Complex.re_sum]

end Coordinates

section Blocks

open RepetitionSelection

variable {J L H : Type} [Fintype J] [Fintype L] [Fintype H]
  [DecidableEq J] [DecidableEq L] [DecidableEq H]

/-- The actual two-coordinate same-outcome event is the classical agreement probability. -/
theorem agreement_pair_eq [Nonempty H] (e : Fin 2 ↪ J × L)
    (ρ : Matrix (J × L → H) (J × L → H) ℂ) :
    agreement (tensorProbabilities ρ) id (e 0) (e 1) =
      Third.rt (RepetitionTraceNorm.equalOutcomeEffect * coordinateMarginal e ρ) := by
  rw [RepetitionTraceNorm.equalOutcomeEffect_expectation]
  have h := coordinateMarginal_expectation e ρ
    (fun o => if o 0 = o 1 then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]
  unfold agreement
  apply Finset.sum_congr (by ext; simp)
  intro ω _
  by_cases ho : ω (e 0) = ω (e 1)
  · simp only [id_eq, ho, if_true, mul_one]
  · simp only [id_eq, ho, if_false, mul_zero]

/-- Choose one actual site from each block. -/
def sampleEmbedding (t : J → L) : J ↪ J × L where
  toFun j := (j, t j)
  inj' _ _ h := congrArg Prod.fst h

/-- Uniform average of the literal one-site-per-block reduced states. -/
def sampledAverage (ρ : Matrix (J × L → H) (J × L → H) ℂ) :
    Matrix (J → H) (J → H) ℂ :=
  ∑ t : J → L, (Fintype.card (J → L) : ℝ)⁻¹ • coordinateMarginal (sampleEmbedding t) ρ

omit [DecidableEq H] in
theorem sampledAverage_nonneg (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (hρ : 0 ≤ ρ) : 0 ≤ sampledAverage ρ := by
  apply Finset.sum_nonneg
  intro t _
  exact ((coordinateMarginal_nonneg (sampleEmbedding t) ρ hρ).posSemidef.smul
    (inv_nonneg.mpr (Nat.cast_nonneg _))).nonneg

omit [DecidableEq H] in
theorem sampledAverage_trace [Nonempty L] (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (htrace : ρ.trace = 1) : (sampledAverage ρ).trace = 1 := by
  simp only [sampledAverage, Matrix.trace_sum, Matrix.trace_smul,
    coordinateMarginal_trace, htrace, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Complex.real_smul, mul_one, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

/-- Sampling the actual matrix marginal has exactly the classical selected law. -/
theorem sampledAverage_probabilities [Nonempty H]
    (ρ : Matrix (J × L → H) (J × L → H) ℂ) :
    tensorProbabilities (sampledAverage ρ) = selectedLaw (tensorProbabilities ρ) id := by
  funext x
  simp only [sampledAverage, tensorProbabilities_sum, tensorProbabilities_real_smul,
    tensorProbabilities_coordinateMarginal_event, selectedLaw, id_eq]
  apply Finset.sum_congr (by ext; simp)
  intro t _
  apply congrArg₂ (· * ·)
  · exact congrArg (fun n : ℕ => (n : ℝ)⁻¹) (card_fintype_irrel _ _)
  · apply Finset.sum_congr (by ext; simp)
    intro ω _
    by_cases h : (fun j => ω (j, t j)) = x
    · have h' : (fun k => ω (sampleEmbedding t k)) = x := h
      simp only [if_pos h, if_pos h', mul_one]
    · have h' : ¬(fun k => ω (sampleEmbedding t k)) = x := h
      simp only [if_neg h, if_neg h', mul_zero]

/-- Retain one target site and the complete disjoint helper block. -/
def targetHelperEmbedding (j₁ j₂ : J) (hne : j₁ ≠ j₂) (l : L) : Unit ⊕ L ↪ J × L where
  toFun := Sum.elim (fun _ => (j₂, l)) (fun m => (j₁, m))
  inj' := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (Subsingleton.elim a b)
        | inr b => exact False.elim (hne (congrArg Prod.fst hab).symm)
    | inr a =>
        cases b with
        | inl b => exact False.elim (hne (congrArg Prod.fst hab))
        | inr b => exact congrArg Sum.inr (congrArg Prod.snd hab)

/-- Identify a one-site/helper word with its literal product basis. -/
def targetHelperWords : H × (L → H) ≃ (Unit ⊕ L → H) where
  toFun v := Sum.elim (fun _ => v.1) v.2
  invFun w := (w (.inl ()), fun l => w (.inr l))
  left_inv _ := rfl
  right_inv w := by
    funext i
    cases i with
    | inl u => cases u; rfl
    | inr _ => rfl

omit [Fintype L] [Fintype H] [DecidableEq L] [DecidableEq H] in
@[simp]
theorem targetHelperWords_inl (a : H) (z : L → H) (u : Unit) :
    targetHelperWords (a, z) (.inl u) = a := rfl

omit [Fintype L] [Fintype H] [DecidableEq L] [DecidableEq H] in
@[simp]
theorem targetHelperWords_inr (a : H) (z : L → H) (l : L) :
    targetHelperWords (a, z) (.inr l) = z l := rfl

omit [DecidableEq L] in
theorem tensorEffect_targetHelperWords (a : Outcome H) (z : L → Outcome H) :
    (tensorEffect (targetHelperWords (a, z))).submatrix targetHelperWords targetHelperWords =
      effect a ⊗ₖ tensorEffect z := by
  ext ⟨x, x'⟩ ⟨y, y'⟩
  simp only [Matrix.submatrix_apply, tensorEffect, RepetitionPolar.productMatrix,
    Fintype.prod_sum_type, targetHelperWords_inl, targetHelperWords_inr,
    Matrix.kroneckerMap_apply]
  simp

/-- Actual bipartite density on the selected target site and helper block. -/
def targetHelperState (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (j₁ j₂ : J) (hne : j₁ ≠ j₂) (l : L) : Matrix (H × (L → H)) (H × (L → H)) ℂ :=
  (coordinateMarginal (targetHelperEmbedding j₁ j₂ hne l) ρ).submatrix
    targetHelperWords targetHelperWords

omit [DecidableEq H] in
theorem targetHelperState_nonneg (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (hρ : 0 ≤ ρ) (j₁ j₂ : J) (hne : j₁ ≠ j₂) (l : L) :
    0 ≤ targetHelperState ρ j₁ j₂ hne l :=
  ((coordinateMarginal_nonneg (targetHelperEmbedding j₁ j₂ hne l) ρ hρ).posSemidef.submatrix
    targetHelperWords).nonneg

omit [DecidableEq H] in
theorem targetHelperState_trace (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (j₁ j₂ : J) (hne : j₁ ≠ j₂) (l : L) : (targetHelperState ρ j₁ j₂ hne l).trace = ρ.trace := by
  calc
    _ = (coordinateMarginal (targetHelperEmbedding j₁ j₂ hne l) ρ).trace :=
      Fintype.sum_equiv targetHelperWords _ _ (fun _ => rfl)
    _ = _ := coordinateMarginal_trace _ _

/-- Average the target position before conditioning the helper measurement. -/
def targetHelperAverage (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (j₁ j₂ : J) (hne : j₁ ≠ j₂) : Matrix (H × (L → H)) (H × (L → H)) ℂ :=
  ∑ l : L, (Fintype.card L : ℝ)⁻¹ • targetHelperState ρ j₁ j₂ hne l

omit [DecidableEq H] in
theorem targetHelperAverage_nonneg (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (hρ : 0 ≤ ρ) (j₁ j₂ : J) (hne : j₁ ≠ j₂) :
    0 ≤ targetHelperAverage ρ j₁ j₂ hne := by
  apply Finset.sum_nonneg
  intro l _
  exact ((targetHelperState_nonneg ρ hρ j₁ j₂ hne l).posSemidef.smul
    (inv_nonneg.mpr (Nat.cast_nonneg _))).nonneg

omit [DecidableEq H] in
theorem targetHelperAverage_trace [Nonempty L]
    (ρ : Matrix (J × L → H) (J × L → H) ℂ) (htrace : ρ.trace = 1)
    (j₁ j₂ : J) (hne : j₁ ≠ j₂) : (targetHelperAverage ρ j₁ j₂ hne).trace = 1 := by
  simp only [targetHelperAverage, Matrix.trace_sum, Matrix.trace_smul,
    targetHelperState_trace, htrace, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Complex.real_smul, mul_one, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem targetHelperState_jointLaw (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (j₁ j₂ : J) (hne : j₁ ≠ j₂) (l : L) (a : Outcome H) (z : L → Outcome H) :
    jointLaw (targetHelperState ρ j₁ j₂ hne l) tensorEffect (a, z) =
      tensorProbabilities (coordinateMarginal (targetHelperEmbedding j₁ j₂ hne l) ρ)
        (targetHelperWords (a, z)) := by
  unfold jointLaw Third.rt tensorProbabilities tensorMeasure targetHelperState
  rw [← tensorEffect_targetHelperWords, trace_pair_submatrix_equiv, Matrix.trace_mul_comm]

omit [Fintype J] [Fintype L] [Fintype H] [DecidableEq J] [DecidableEq L] [DecidableEq H] in
theorem targetHelper_event (ω : J × L → Outcome H)
    (j₁ j₂ : J) (hne : j₁ ≠ j₂) (l : L) (a : Outcome H) (z : L → Outcome H) :
    (fun k => ω (targetHelperEmbedding j₁ j₂ hne l k)) = targetHelperWords (a, z) ↔
      ω (j₂, l) = a ∧ (fun m => ω (j₁, m)) = z := by
  constructor
  · intro h
    exact ⟨congrFun h (.inl ()), funext (fun m => congrFun h (.inr m))⟩
  · rintro ⟨ha, hz⟩
    funext k
    cases k with
    | inl _ => exact ha
    | inr m => exact congrFun hz m

theorem targetHelperState_jointLaw_event [Nonempty H]
    (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (j₁ j₂ : J) (hne : j₁ ≠ j₂) (l : L) (a : Outcome H) (z : L → Outcome H) :
    jointLaw (targetHelperState ρ j₁ j₂ hne l) tensorEffect (a, z) =
      ∑ ω : J × L → Outcome H, tensorProbabilities ρ ω *
        if ω (j₂, l) = a ∧ (fun m => ω (j₁, m)) = z then 1 else 0 := by
  rw [targetHelperState_jointLaw, tensorProbabilities_coordinateMarginal_event]
  simp only [targetHelper_event]

/-- The complete observed word in a designated helper block. -/
def blockWord (j : J) (ω : J × L → Outcome H) : L → Outcome H := fun l => ω (j, l)

/-- The empirical reference vector measurable with respect to the helper word. -/
def wordFrequencies (z : L → Outcome H) : Outcome H → ℝ :=
  empirical (fun (ω : L → Outcome H) (i : Unit × L) => ω i.2) z ()

omit [DecidableEq L] [DecidableEq H] in
theorem wordFrequencies_isProb [Nonempty L] (z : L → Outcome H) : IsProb (wordFrequencies z) :=
  empirical_isProb _ z ()

omit [Fintype J] [Fintype H] [DecidableEq J] [DecidableEq L] [DecidableEq H] in
theorem wordFrequencies_blockWord (j : J) (ω : J × L → Outcome H) :
    wordFrequencies (blockWord j ω) = empirical id ω j := rfl

/-- Exact joint numerator: average a target site, while retaining the complete helper outcome. -/
theorem targetHelperAverage_jointLaw [Nonempty H]
    (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (j₁ j₂ : J) (hne : j₁ ≠ j₂) (a : Outcome H) (z : L → Outcome H) :
    jointLaw (targetHelperAverage ρ j₁ j₂ hne) tensorEffect (a, z) =
      ∑ ω : J × L → Outcome H with blockWord j₁ ω = z,
        tensorProbabilities ρ ω * empirical id ω j₂ a := by
  simp only [targetHelperAverage, jointLaw_sum, jointLaw_real_smul,
    targetHelperState_jointLaw_event, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_filter, empirical, id_eq]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hz : (fun m => ω (j₁, m)) = z
  · have hb : blockWord j₁ ω = z := hz
    simp only [hz, hb, and_true, if_true]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases ha : ω (j₂, l) = a
    · simp [ha]
      ring
    · simp [ha]
  · have hb : ¬blockWord j₁ ω = z := hz
    simp only [hz, hb, and_false, if_false, mul_zero, Finset.sum_const_zero]

theorem targetHelperAverage_mass [Nonempty L] [Nonempty H]
    (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (j₁ j₂ : J) (hne : j₁ ≠ j₂) (z : L → Outcome H) :
    Third.rt (conditional (targetHelperAverage ρ j₁ j₂ hne) (tensorEffect z)) =
      fiberMass (tensorProbabilities ρ) (blockWord j₁) z := by
  rw [← jointLaw_sum_left _ tensorEffect z]
  simp_rw [targetHelperAverage_jointLaw]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, (empirical_isProb id _ j₂).2, mul_one, fiberMass]
  apply Finset.sum_congr (by ext; simp)
  intro ω _
  rfl

/-- A genuine one-site state indexed by the full helper-block outcome word. -/
def blockConditionalState (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (j₁ j₂ : J) (hne : j₁ ≠ j₂) (z : L → Outcome H) : Matrix H H ℂ :=
  conditionalState (targetHelperAverage ρ j₁ j₂ hne) tensorEffect z

theorem blockConditionalState_nonneg (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (hρ : 0 ≤ ρ) (j₁ j₂ : J) (hne : j₁ ≠ j₂) (z : L → Outcome H) :
    0 ≤ blockConditionalState ρ j₁ j₂ hne z :=
  conditionalState_nonneg _ (targetHelperAverage_nonneg ρ hρ j₁ j₂ hne)
    tensorEffect tensorEffect_nonneg z

theorem blockConditionalState_trace [Nonempty H]
    (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (hρ : 0 ≤ ρ) (j₁ j₂ : J) (hne : j₁ ≠ j₂) (z : L → Outcome H) :
    (blockConditionalState ρ j₁ j₂ hne z).trace = 1 :=
  conditionalState_trace _ (targetHelperAverage_nonneg ρ hρ j₁ j₂ hne)
    tensorEffect tensorEffect_nonneg z

/-- Actual quantum realizability of the classical empirical conditional mean. -/
theorem blockConditionalState_probabilities [Nonempty L] [Nonempty H]
    (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (j₁ j₂ : J) (hne : j₁ ≠ j₂) (z : L → Outcome H) :
    probabilities (blockConditionalState ρ j₁ j₂ hne z) =
      conditionalMean (tensorProbabilities ρ) (blockWord j₁)
        (fun ω => empirical id ω j₂)
        (fun _ => probabilities (maximallyMixed : Matrix H H ℂ)) z := by
  funext a
  unfold blockConditionalState conditionalState RepetitionConditioning.normalize conditionalMean
  rw [targetHelperAverage_mass]
  split
  · rfl
  · rw [probabilities_real_smul, conditional_probabilities, targetHelperAverage_jointLaw]
    congr 1
    apply Finset.sum_congr (by ext; simp)
    intro ω _
    rfl

end Blocks

section Mixtures

variable {I H Z : Type} [Fintype I] [DecidableEq I] [Fintype H] [Fintype Z] [DecidableEq H]

/-- A finite mixture of actual identical density powers. -/
def densityPowerMixture (w : Z → ℝ) (σ : Z → Matrix H H ℂ) :
    Matrix (I → H) (I → H) ℂ :=
  ∑ z, w z • RepetitionPolar.productMatrix (fun _ : I => σ z)

omit [DecidableEq H] in
theorem densityPowerMixture_nonneg (w : Z → ℝ) (σ : Z → Matrix H H ℂ)
    (hw : ∀ z, 0 ≤ w z) (hσ : ∀ z, 0 ≤ σ z) :
    0 ≤ densityPowerMixture (I := I) w σ := by
  apply Finset.sum_nonneg
  intro z _
  exact ((RepetitionPolar.productMatrix_nonneg (fun _ : I => σ z) (fun _ => hσ z)).posSemidef.smul
    (hw z)).nonneg

omit [DecidableEq H] in
theorem densityPowerMixture_trace (w : Z → ℝ) (σ : Z → Matrix H H ℂ)
    (hw : ∑ z, w z = 1) (hσ : ∀ z, (σ z).trace = 1) :
    (densityPowerMixture (I := I) w σ).trace = 1 := by
  simp only [densityPowerMixture, Matrix.trace_sum, Matrix.trace_smul,
    RepetitionPolar.productMatrix_trace, hσ, Finset.prod_const_one, Complex.real_smul,
    mul_one, ← Complex.ofReal_sum, hw, Complex.ofReal_one]

/-- The quantum mixture measures to precisely the finite classical product mixture. -/
theorem densityPowerMixture_probabilities (w : Z → ℝ) (σ : Z → Matrix H H ℂ)
    (hσ : ∀ z, (σ z).IsHermitian) :
    tensorProbabilities (densityPowerMixture (I := I) w σ) =
      productMixture w (fun z (_ : I) => probabilities (σ z)) := by
  funext o
  simp only [densityPowerMixture, tensorProbabilities_sum, tensorProbabilities_real_smul,
    productMixture, productLaw]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  have hp : (∏ i : I, RepetitionTomography.measure (σ z) (o i)) =
      ((∏ i : I, probabilities (σ z) (o i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact (measure_real (σ z) (hσ z) (o i)).symm
  rw [tensorProbabilities, tensorMeasure_productMatrix, hp, Complex.ofReal_re]

end Mixtures

section Approximation

variable {J L H : Type} [Fintype J] [Fintype L] [Fintype H]
  [DecidableEq J] [DecidableEq L] [DecidableEq H]
  [Nonempty L] [Nonempty H]

/-- The literal helper-word probabilities form the weights of the quantum ensemble. -/
def blockWeights (ρ : Matrix (J × L → H) (J × L → H) ℂ) (j₁ : J) :
    (L → Outcome H) → ℝ := fiberMass (tensorProbabilities ρ) (blockWord j₁)

omit [Nonempty L] in
theorem blockWeights_isProb (ρ : Matrix (J × L → H) (J × L → H) ℂ)
    (hρ : 0 ≤ ρ) (htrace : ρ.trace = 1) (j₁ : J) : IsProb (blockWeights ρ j₁) :=
  fiberMass_isProb _ _ (tensorProbabilities_isProb ρ hρ htrace)

/-- Actual finite-state mixture approximation obtained from the classical block estimate.
The only homogeneity premise concerns the actual joint Born outcome law. -/
theorem block_mixture_approximation
    (ρ : Matrix (J × L → H) (J × L → H) ℂ) (hρ : 0 ≤ ρ) (htrace : ρ.trace = 1)
    (j₁ j₂ : J) (hne : j₁ ≠ j₂) (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hom : ∀ s t : J × L, s ≠ t →
      |agreement (tensorProbabilities ρ) id s t - c| ≤ δ) :
    RepetitionMarginal.traceNorm
      (sampledAverage ρ - densityPowerMixture (I := J) (blockWeights ρ j₁)
        (blockConditionalState ρ j₁ j₂ hne)) ≤
      tensorTomographyConstant J H *
        (2 * Fintype.card J *
          Real.sqrt (Fintype.card (Outcome H) * (2 / Fintype.card L + 4 * δ))) := by
  let σ := blockConditionalState ρ j₁ j₂ hne
  have hσ (z : L → Outcome H) : 0 ≤ σ z := blockConditionalState_nonneg ρ hρ j₁ j₂ hne z
  have hw := blockWeights_isProb ρ hρ htrace j₁
  have hclass := empirical_bound_fiberMixture (tensorProbabilities ρ) id
    (tensorProbabilities_isProb ρ hρ htrace) (blockWord j₁) wordFrequencies
    (fun _ => probabilities (maximallyMixed : Matrix H H ℂ))
    wordFrequencies_isProb j₁ j₂ (fun ω => wordFrequencies_blockWord j₁ ω)
    c δ hc hδ hom
  have hborn : tensorProbabilities
      (densityPowerMixture (I := J) (blockWeights ρ j₁) σ) =
      productMixture (fiberMass (tensorProbabilities ρ) (blockWord j₁))
        (fun z (_ : J) => conditionalMean (tensorProbabilities ρ) (blockWord j₁)
          (fun ω => empirical id ω j₂)
          (fun _ => probabilities (maximallyMixed : Matrix H H ℂ)) z) := by
    rw [densityPowerMixture_probabilities _ _ (fun z => (hσ z).posSemidef.isHermitian)]
    simp only [σ, blockWeights, blockConditionalState_probabilities]
  have htn := tensor_traceNorm_sub_le_probabilities (sampledAverage ρ)
    (densityPowerMixture (I := J) (blockWeights ρ j₁) σ)
    (sampledAverage_nonneg ρ hρ).posSemidef.isHermitian
    (densityPowerMixture_nonneg _ _ hw.1 hσ).posSemidef.isHermitian
  rw [sampledAverage_probabilities, hborn] at htn
  apply htn.trans
  apply mul_le_mul_of_nonneg_left ?_
    (le_of_lt (tensorTomographyConstant_pos (I := J) (H := H)))
  convert hclass using 1
  all_goals try rfl
  all_goals
    unfold l1Distance
    apply Finset.sum_congr (by ext; simp)
    intro o _
    rfl

end Approximation

end Extensions.RepetitionQuantumMixture
