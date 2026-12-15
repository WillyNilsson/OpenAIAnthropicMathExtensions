import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# Actual finite quantum measurements and two-point estimation

A measurement consists of positive semidefinite effects summing to the
identity. Its probabilities are the Born trace pairings with the actual
input matrix. Equal density matrices give identical complete outcome laws;
two disjoint accuracy intervals cannot each have probability greater than
one half under that common law. No distinction is assumed merely from
different parameter values.
-/

open Matrix Finset
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

namespace Extensions.ObservationQuantumTesting

variable {Q Ω : Type*} [Fintype Q] [Fintype Ω]

/-- A genuine finite-outcome POVM on the complete input space. No locality,
product, projectivity or nonadaptive restriction is imposed. -/
structure FinitePOVM (Q Ω : Type*) [Fintype Q] [Fintype Ω] where
  effect : Ω → Matrix Q Q ℂ
  positive : ∀ o, (effect o).PosSemidef
  complete : ∑ o, effect o = 1

/-- A normalized positive complex matrix, with its ordinary matrix trace. -/
def IsDensity (ρ : Matrix Q Q ℂ) : Prop := ρ.PosSemidef ∧ Matrix.trace ρ = 1

/-- The literal Born probability of one reported measurement outcome. -/
def outcomeProbability (M : FinitePOVM Q Ω) (ρ : Matrix Q Q ℂ) (o : Ω) : ℝ :=
  (Matrix.trace (M.effect o * ρ)).re

/-- The probability of estimating the target value within the stated
absolute error, using an arbitrary real report attached to each outcome. -/
def successProbability (M : FinitePOVM Q Ω) (ρ : Matrix Q Q ℂ)
    (report : Ω → ℝ) (value error : ℝ) : ℝ :=
  ∑ o, if |report o - value| ≤ error then outcomeProbability M ρ o else 0

/-- Positivity of the trace pairing of two positive matrices. -/
theorem trace_product_nonneg (A B : Matrix Q Q ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (Matrix.trace (A * B)).re := by
  have h := (Complex.nonneg_iff.mp
    (hB.conjTranspose_mul_mul_same (CFC.sqrt A)).trace_nonneg).1
  rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq,
    Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self A hA.nonneg] at h
  exact h

theorem outcomeProbability_nonneg (M : FinitePOVM Q Ω)
    {ρ : Matrix Q Q ℂ} (hρ : ρ.PosSemidef) (o : Ω) :
    0 ≤ outcomeProbability M ρ o :=
  trace_product_nonneg _ _ (M.positive o) hρ

/-- Every outcome is included; normalization follows from POVM completeness. -/
theorem sum_outcomeProbability (M : FinitePOVM Q Ω) (ρ : Matrix Q Q ℂ) :
    ∑ o, outcomeProbability M ρ o = (Matrix.trace ρ).re := by
  simp only [outcomeProbability, ← Complex.re_sum, ← Matrix.trace_sum,
    ← Matrix.sum_mul, M.complete, Matrix.one_mul]

theorem sum_outcomeProbability_eq_one (M : FinitePOVM Q Ω)
    {ρ : Matrix Q Q ℂ} (hρ : IsDensity ρ) :
    ∑ o, outcomeProbability M ρ o = 1 := by
  rw [sum_outcomeProbability, hρ.2]
  rfl

theorem successProbability_nonneg (M : FinitePOVM Q Ω)
    {ρ : Matrix Q Q ℂ} (hρ : ρ.PosSemidef)
    (report : Ω → ℝ) (value error : ℝ) :
    0 ≤ successProbability M ρ report value error := by
  apply Finset.sum_nonneg
  intro o _
  split_ifs
  · exact outcomeProbability_nonneg M hρ o
  · exact le_rfl

theorem successProbability_le_one (M : FinitePOVM Q Ω)
    {ρ : Matrix Q Q ℂ} (hρ : IsDensity ρ)
    (report : Ω → ℝ) (value error : ℝ) :
    successProbability M ρ report value error ≤ 1 := by
  calc
    _ ≤ ∑ o, outcomeProbability M ρ o := by
      apply Finset.sum_le_sum
      intro o _
      split_ifs
      · exact le_rfl
      · exact outcomeProbability_nonneg M hρ.1 o
    _ = 1 := sum_outcomeProbability_eq_one M hρ

/-- Equality of inputs gives equality of the entire measurement law. -/
theorem outcome_law_eq (M : FinitePOVM Q Ω)
    {ρ σ : Matrix Q Q ℂ} (h : ρ = σ) :
    outcomeProbability M ρ = outcomeProbability M σ := by rw [h]

/-- The same report cannot lie in both separated accuracy intervals. -/
theorem separated_accuracy_events (value₀ value₁ error x : ℝ)
    (hgap : 2 * error < |value₀ - value₁|) :
    ¬ (|x - value₀| ≤ error ∧ |x - value₁| ≤ error) := by
  rintro ⟨h₀, h₁⟩
  have ht := abs_sub_le value₀ x value₁
  rw [abs_sub_comm value₀ x] at ht
  linarith

/-- For the same actual density matrix, the two disjoint success events
have total probability at most one. -/
theorem disjoint_success_sum_le_one (M : FinitePOVM Q Ω)
    {ρ : Matrix Q Q ℂ} (hρ : IsDensity ρ)
    (report : Ω → ℝ) (value₀ value₁ error : ℝ)
    (hgap : 2 * error < |value₀ - value₁|) :
    successProbability M ρ report value₀ error +
      successProbability M ρ report value₁ error ≤ 1 := by
  rw [successProbability, successProbability, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ o, outcomeProbability M ρ o := by
      apply Finset.sum_le_sum
      intro o _
      have hdis := separated_accuracy_events value₀ value₁ error (report o) hgap
      have hp := outcomeProbability_nonneg M hρ.1 o
      by_cases h₀ : |report o - value₀| ≤ error
      · by_cases h₁ : |report o - value₁| ≤ error
        · exact (hdis ⟨h₀, h₁⟩).elim
        · simp only [if_pos h₀, if_neg h₁, add_zero, le_refl]
      · by_cases h₁ : |report o - value₁| ≤ error
        · simp only [if_neg h₀, if_pos h₁, zero_add, le_refl]
        · simpa only [if_neg h₀, if_neg h₁, add_zero] using hp
    _ = 1 := sum_outcomeProbability_eq_one M hρ

/-- The two-hypothesis obstruction uses literal source matrices and actual
Born probabilities, and allows every collective finite POVM. -/
theorem equal_inputs_accuracy_obstruction (M : FinitePOVM Q Ω)
    {ρ σ : Matrix Q Q ℂ} (hρ : IsDensity ρ) (hsame : ρ = σ)
    (report : Ω → ℝ) (value₀ value₁ error : ℝ)
    (hgap : 2 * error < |value₀ - value₁|) :
    successProbability M ρ report value₀ error +
      successProbability M σ report value₁ error ≤ 1 := by
  rw [← hsame]
  exact disjoint_success_sum_le_one M hρ report value₀ value₁ error hgap

/-- At least one of the two actual hypotheses has success probability at
most one half. This is a minimax statement for this two-point family. -/
theorem equal_inputs_one_success_le_half (M : FinitePOVM Q Ω)
    {ρ σ : Matrix Q Q ℂ} (hρ : IsDensity ρ) (hsame : ρ = σ)
    (report : Ω → ℝ) (value₀ value₁ error : ℝ)
    (hgap : 2 * error < |value₀ - value₁|) :
    successProbability M ρ report value₀ error ≤ 1 / 2 ∨
      successProbability M σ report value₁ error ≤ 1 / 2 := by
  have h := equal_inputs_accuracy_obstruction M hρ hsame report value₀ value₁ error hgap
  by_contra hn
  push Not at hn
  linarith

/-- In particular, a two-thirds guarantee cannot hold at both hypotheses. -/
theorem equal_inputs_not_two_thirds (M : FinitePOVM Q Ω)
    {ρ σ : Matrix Q Q ℂ} (hρ : IsDensity ρ) (hsame : ρ = σ)
    (report : Ω → ℝ) (value₀ value₁ error : ℝ)
    (hgap : 2 * error < |value₀ - value₁|) :
    ¬ (2 / 3 ≤ successProbability M ρ report value₀ error ∧
      2 / 3 ≤ successProbability M σ report value₁ error) := by
  have h := equal_inputs_accuracy_obstruction M hρ hsame report value₀ value₁ error hgap
  rintro ⟨h₀, h₁⟩
  linarith

end Extensions.ObservationQuantumTesting
