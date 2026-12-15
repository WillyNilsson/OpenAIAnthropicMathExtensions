import Extensions.BellMeanEndpoints
import Extensions.BellExponentialTilt
import Extensions.BellBinomialTail

/-!
# Measurement tests and deterministic Bell targets

The finite error objective charges all probability outside the target
support. Every event difference is therefore a lower bound. Fourier
inversion bounds the probability of each individual Bell word and gives
the exact deterministic strong-converse estimate.
-/

noncomputable section

namespace Extensions.BellConverseEndpoints

open Matrix Finset BellWalsh BellAsymptotic BellMeanEndpoints BellCompletion
open BellFourierFilter BellExponentialTilt
open BellProgramCompactness (error feasible)
open scoped MatrixOrder ComplexOrder

variable {n : ℕ}

theorem event_difference_le_error (p q : Word n → ℝ)
    (hp : ∑ s, p s = 1) (A : Finset (Word n)) :
    (∑ s ∈ A, p s) - (∑ s ∈ A, q s) ≤ error p q := by
  have hpoint (s : Word n) :
      2 * (if s ∈ A then p s-q s else 0) ≤ |p s-q s|+(p s-q s) := by
    split_ifs
    · linarith [le_abs_self (p s-q s)]
    · linarith [neg_abs_le (p s-q s)]
  have hsum := Finset.sum_le_sum (fun s (_ : s ∈ (univ : Finset (Word n))) => hpoint s)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hp, Finset.sum_ite_mem, Finset.univ_inter] at hsum
  unfold error
  linarith

theorem pointValue_le_budget_div (q : Word n → ℝ) (s : Word n) :
    q s ≤ fourierBudget q / dimension n := by
  have hdim := dimension_pos n
  have hi := transform_inversion q s
  have hs : (dimension n)*q s ≤ fourierBudget q := by
    calc
      _ = ∑ u, transform q u * character s u := by
        simpa only [transform, character_symm] using hi.symm
      _ ≤ ∑ u, |transform q u * character s u| :=
        Finset.sum_le_sum (fun u _ => le_abs_self _)
      _ = fourierBudget q := by
        simp only [abs_mul, character_abs, mul_one, fourierBudget]
  exact (le_div_iff₀ hdim).mpr (by simpa only [mul_comm] using hs)

theorem pointLaw_error_lower (q : Word n → ℝ) (s : Word n) :
    1 - fourierBudget q / dimension n ≤ error (pointLaw s) q := by
  have he := event_difference_le_error (pointLaw s) q (pointLaw_isLaw s).2 {s}
  simp [pointLaw] at he
  have hq := pointValue_le_budget_div q s
  linarith

theorem feasible_pointLaw_error_lower (q : Word n → ℝ) (s : Word n)
    {M : ℝ} (hB : fourierBudget q ≤ M) :
    1-M/(2 : ℝ)^n ≤ error (pointLaw s) q := by
  have h := pointLaw_error_lower q s
  have hq := div_le_div_of_nonneg_right hB (dimension_pos n).le
  change fourierBudget q/(2 : ℝ)^n ≤ M/(2 : ℝ)^n at hq
  change 1-fourierBudget q/(2 : ℝ)^n ≤ _ at h
  linarith

/-- Every actual completely PPT-preserving preparation of a deterministic
Bell word has error at least one minus its resource rank divided by the
full Bell dimension. -/
theorem operational_pointLaw_error_lower (n M : ℕ) (hM : 1 ≤ M)
    (s : Word (n+1)) (F : QuantumMap n M) (hF : IsPPTMap F) :
    1-(M : ℝ)/(2 : ℝ)^(n+1) ≤
      BellTraceNorm.traceDistance (mixture (pointLaw s)) (F BellChannelInput.bell) := by
  have hfeas := operational_born_feasible n M hM F hF
  exact (feasible_pointLaw_error_lower _ s hfeas.2.2).trans
    (operational_born_error_lower n M hM (pointLaw s) (pointLaw_isLaw s) F hF)

/-- The actual Bell-basis projection onto the high-count event. -/
def countTest (n : ℕ) (t : ℝ) : Mat (Word n × Word n) :=
  ∑ s ∈ univ.filter (fun s : Word n => (n : ℝ) * t ≤ (plusCount s : ℝ)),
    bellProjector s

theorem countTest_nonneg (n : ℕ) (t : ℝ) : 0 ≤ countTest n t :=
  Finset.sum_nonneg fun s _ => bellProjector_nonneg s

theorem countTest_isHermitian (n : ℕ) (t : ℝ) : (countTest n t).IsHermitian :=
  (countTest_nonneg n t).posSemidef.isHermitian

theorem countTest_idempotent (n : ℕ) (t : ℝ) :
    countTest n t * countTest n t = countTest n t := by
  simp only [countTest, Finset.sum_mul, Finset.mul_sum, bellProjector_mul]
  apply Finset.sum_congr rfl
  intro s hs
  simp [hs]

theorem countTest_le_one (n : ℕ) (t : ℝ) : countTest n t ≤ 1 := by
  have hsum : countTest n t ≤ ∑ s : Word n, bellProjector s := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro s _ _
    exact bellProjector_nonneg s
  rw [sum_bellProjector] at hsum
  exact hsum.trans (sub_nonneg.mp one_sub_equalWord_nonneg)

theorem countTest_effect (n : ℕ) (t : ℝ) : 0 ≤ countTest n t ∧ countTest n t ≤ 1 :=
  ⟨countTest_nonneg n t, countTest_le_one n t⟩

theorem countTest_acceptance (n : ℕ) (t : ℝ) (ρ : Mat (Word n × Word n)) :
    Third.rt (countTest n t * ρ) = upperTail (born ρ) t := by
  simp [countTest, upperTail, born, Matrix.sum_mul, Third.rt, Matrix.trace_sum]

theorem countTest_target_acceptance (p : ℝ) (n : ℕ) (t : ℝ) :
    Third.rt (countTest n t * mixture (BellTensorPower.productLaw p n)) =
      1 - BellBinomialTail.lowerCountMass p n t := by
  rw [countTest_acceptance]
  have hborn : born (mixture (BellTensorPower.productLaw p n)) =
      BellTensorPower.productLaw p n := by funext s; exact born_mixture _ s
  rw [hborn, upperTail_eq_sum_ite]
  have hsum : (∑ s : Word n,
      if (n : ℝ) * t ≤ (plusCount s : ℝ) then BellTensorPower.productLaw p n s else 0) +
      BellBinomialTail.lowerCountMass p n t = 1 := by
    rw [BellBinomialTail.lowerCountMass, ← Finset.sum_add_distrib,
      ← BellTensorPower.productLaw_sum p n]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : (n : ℝ) * t ≤ (plusCount s : ℝ)
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  linarith

theorem countTest_rejection (n : ℕ) (t : ℝ) (ρ : Mat (Word n × Word n)) :
    Third.rt ((1 - countTest n t) * ρ) = Third.rt ρ - upperTail (born ρ) t := by
  rw [sub_mul, one_mul]
  have hrt : Third.rt (ρ - countTest n t * ρ) =
      Third.rt ρ - Third.rt (countTest n t * ρ) := by
    simp [Third.rt, Matrix.trace_sub]
  rw [hrt, countTest_acceptance]

theorem countTest_target_rejection (p : ℝ) (n : ℕ) (t : ℝ) :
    Third.rt ((1 - countTest n t) * mixture (BellTensorPower.productLaw p n)) =
      BellBinomialTail.lowerCountMass p n t := by
  rw [sub_mul, one_mul]
  have hrt : Third.rt (mixture (BellTensorPower.productLaw p n) -
      countTest n t * mixture (BellTensorPower.productLaw p n)) =
      Third.rt (mixture (BellTensorPower.productLaw p n)) -
        Third.rt (countTest n t * mixture (BellTensorPower.productLaw p n)) := by
    simp [Third.rt, Matrix.trace_sub]
  rw [hrt, countTest_target_acceptance, mixture_rt, BellTensorPower.productLaw_sum]
  ring

theorem countTest_tensor_acceptance (p : ℝ) (n : ℕ) (t : ℝ) :
    Third.rt (countTest n t * BellTensorPower.groupedTensor p n) =
      1 - BellBinomialTail.lowerCountMass p n t := by
  rw [BellTensorPower.groupedTensor_eq_mixture, countTest_target_acceptance]

theorem countTest_tensor_rejection (p : ℝ) (n : ℕ) (t : ℝ) :
    Third.rt ((1 - countTest n t) * BellTensorPower.groupedTensor p n) =
      BellBinomialTail.lowerCountMass p n t := by
  rw [BellTensorPower.groupedTensor_eq_mixture, countTest_target_rejection]

theorem countTest_one_tail (q : Word n → ℝ) : upperTail q 1 = q (zeroWord n) := by
  have he (s : Word n) : (n : ℝ) * 1 ≤ (plusCount s : ℝ) ↔ s = zeroWord n := by
    rw [mul_one, Nat.cast_le, ← plusCount_eq_size_iff]
    have hle := BellBlockLaws.plusCount_le s
    omega
  rw [upperTail_eq_sum_ite]
  simp only [he]
  simp

theorem lowerCountMass_one (n : ℕ) : BellBinomialTail.lowerCountMass 1 n 1 = 0 := by
  unfold BellBinomialTail.lowerCountMass
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : s = zeroWord n
  · simp [hs, plusCount, zeroWord]
  · simp [productLaw_one, pointLaw, hs]

theorem traceDistance_le_one_of_states {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ σ : Mat ι) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (mρ : Third.rt ρ = 1) (mσ : Third.rt σ = 1) :
    BellTraceNorm.traceDistance ρ σ ≤ 1 := by
  have h := BellTraceNorm.traceNorm_le_of_psd_decomposition (ρ - σ) ρ σ hρ hσ rfl
  rw [mρ, mσ] at h
  unfold BellTraceNorm.traceDistance
  linarith

end Extensions.BellConverseEndpoints
