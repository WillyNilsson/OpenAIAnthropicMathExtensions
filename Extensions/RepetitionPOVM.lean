import Extensions.RepetitionMeasurement
import Extensions.RepetitionLaw

/-!
# Actual finite-alphabet quantum records

Every output law is the literal Born distribution of a finite POVM repeated
over its columns. The inputs are actual density matrices on the complete
laboratory registers. The output set retains arbitrary local copy entanglement
and finite classical mixing across the laboratories.
-/

noncomputable section

namespace Extensions.RepetitionPOVM

open Matrix Finset RepetitionPolar RepetitionGram RepetitionOperational
open RepetitionPrefactor RepetitionTensorPower
open RepetitionMeasurement (columnProduct columnProduct_nonneg columnProduct_sum
  columnProduct_smul columnProduct_one columnProduct_const)
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {L K A : Type} [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]
  [Fintype A] {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- Positivity and completeness of the actual finite POVM. -/
def IsPOVM (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) : Prop :=
  (∀ a, 0 ≤ M a) ∧ ∑ a, M a = 1

/-- The accepting effect of one complete finite-alphabet record. -/
def outcomeEffect (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (y : K → A) :
    Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ :=
  columnProduct (fun k => M (y k))

omit [Fintype A] in
theorem outcomeEffect_nonneg (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : ∀ a, 0 ≤ M a) (y : K → A) : 0 ≤ outcomeEffect M y :=
  columnProduct_nonneg _ (fun k => hM (y k))

omit [DecidableEq L] [∀ l, Fintype (H l)] in
theorem outcomeEffect_sum (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : ∑ a, M a = 1) : ∑ y : K → A, outcomeEffect M y = 1 := by
  simp only [outcomeEffect]
  rw [columnProduct_sum (fun _ : K => M)]
  simp only [hM, columnProduct_one]

/-- The exact real Born probability of a complete record. -/
def probability (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (ρ : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ) (y : K → A) : ℝ :=
  Third.rt (ρ * outcomeEffect M y)

omit [Fintype A] in
theorem probability_nonneg (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : ∀ a, 0 ≤ M a)
    (ρ : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ) (hρ : 0 ≤ ρ) (y : K → A) :
    0 ≤ probability M ρ y :=
  rt_mul_nonneg _ _ hρ (outcomeEffect_nonneg M hM y)

theorem probability_isProb (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : IsPOVM M)
    (ρ : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ)
    (hρ : 0 ≤ ρ) (ht : ρ.trace = 1) : RepetitionClassical.IsProb (probability M ρ) := by
  constructor
  · exact probability_nonneg M hM.1 ρ hρ
  · simp only [probability, Third.rt, ← Complex.re_sum, ← Matrix.trace_sum,
      ← Matrix.mul_sum, outcomeEffect_sum M hM.2, Matrix.mul_one, ht, Complex.one_re]

theorem separable_probability_isProb (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : IsPOVM M)
    {ρ : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ} (hρ : ρ ∈ separableStates) :
    RepetitionClassical.IsProb (probability M ρ) :=
  probability_isProb M hM ρ (separableStates_density hρ).1 (separableStates_density hρ).2

/-- The physical record map is a real-linear map on matrices. -/
def recordLinear (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ →ₗ[ℝ] ((K → A) → ℝ) where
  toFun := probability M
  map_add' ρ σ := by
    ext y
    simp [probability, Third.rt, add_mul, Matrix.trace_add]
  map_smul' c ρ := by
    ext y
    simp [probability, Third.rt, Matrix.trace_smul]

omit [Fintype A] [∀ l, DecidableEq (H l)] in
theorem continuous_probability (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    Continuous (probability (K := K) M) := by
  unfold probability Third.rt
  fun_prop

/-- All actual record distributions obtainable from grouped separable inputs. -/
def outputSet (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) : Set ((K → A) → ℝ) :=
  (recordLinear (K := K) M) '' separableStates

omit [Fintype A] in
theorem mem_outputSet_iff (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Q : (K → A) → ℝ) :
    Q ∈ outputSet M ↔ ∃ ρ, ρ ∈ separableStates ∧ probability M ρ = Q := Iff.rfl

omit [Fintype A] in
theorem outputSet_convex (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    Convex ℝ (outputSet (K := K) M) :=
  (convex_convexHull ℝ _).linear_image (recordLinear M)

theorem outputSet_isProb (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : IsPOVM M) {Q : (K → A) → ℝ} (hQ : Q ∈ outputSet M) :
    RepetitionClassical.IsProb Q := by
  obtain ⟨ρ, hρ, rfl⟩ := hQ
  exact separable_probability_isProb M hM hρ

/-- The exact one-column exponential score of an arbitrary finite POVM. -/
def tilted (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (v : A → ℝ) :
    Matrix (∀ l, H l) (∀ l, H l) ℂ := ∑ a, Real.exp (v a) • M a

omit [Fintype L] [DecidableEq L] [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)] in
theorem tilted_nonneg (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : ∀ a, 0 ≤ M a) (v : A → ℝ) : 0 ≤ tilted M v :=
  Finset.sum_nonneg fun a _ => ((hM a).posSemidef.smul (Real.exp_nonneg _)).nonneg

omit [Fintype L] [DecidableEq L] [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)] in
theorem tilted_transpose (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : ∀ a, (M a)ᵀ = M a) (v : A → ℝ) : (tilted M v)ᵀ = tilted M v := by
  simp only [tilted, Matrix.transpose_sum, Matrix.transpose_smul, hM]

/-- The exponential moment of the complete actual classical record. -/
def moment (Q : (K → A) → ℝ) (v : A → ℝ) : ℝ :=
  ∑ y : K → A, Q y * Real.exp (∑ k, v (y k))

omit [∀ l, DecidableEq (H l)] in
/-- The complete Born moment equals the score of the literal copied tilted
observable, with no supplied moment-generating-function premise. -/
theorem moment_identity (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (ρ : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ) (v : A → ℝ) :
    moment (probability M ρ) v = Third.rt (ρ * copies (K := K) (tilted M v)) := by
  have ho : (∑ y : K → A, Real.exp (∑ k, v (y k)) • outcomeEffect M y) =
      copies (K := K) (tilted M v) := by
    simp only [Real.exp_sum, outcomeEffect, ← columnProduct_smul]
    rw [columnProduct_sum (fun _ : K => fun a : A => Real.exp (v a) • M a)]
    exact columnProduct_const _
  rw [← ho]
  simp only [moment, Matrix.mul_sum, Third.rt, Matrix.trace_sum, Complex.re_sum,
    Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, probability]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Every actual separable output law obeys the proved conjugate-pair moment
bound, even when the POVM effects have complex entries. -/
theorem moment_le_pairValue (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : ∀ a, 0 ≤ M a) (v : A → ℝ) (n : ℕ)
    {Q : (Fin n → A) → ℝ} (hQ : Q ∈ outputSet M) :
    moment Q v ≤ RepetitionPurification.pairValue (tilted M v) ^ n := by
  obtain ⟨ρ, hρ, rfl⟩ := hQ
  rw [show (recordLinear M) ρ = probability M ρ from rfl, moment_identity]
  exact RepetitionLaw.separable_repetition_bound _ (tilted_nonneg M hM v) n hρ

end Extensions.RepetitionPOVM
