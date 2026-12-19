import Extensions.RepetitionCountLaw

/-!
# A positive diagonal component in the pair law

For a pair probability with positive diagonal, the coefficient below gives
an explicit decomposition into a diagonal draw and a residual pair draw.
Both component laws have the original one-site marginal.
-/

noncomputable section

namespace Extensions.RepetitionCountLaw

open Finset RepetitionClassical
open scoped Classical

variable {A : Type*} [Fintype A]

def diagonalLaw (r : A → ℝ) (z : A × A) : ℝ := if z.1 = z.2 then r z.1 else 0

theorem diagonalLaw_marginal (r : A → ℝ) (a : A) :
    ∑ b, diagonalLaw r (a, b) = r a := by
  simp [diagonalLaw]

theorem diagonalLaw_isProb (r : A → ℝ) (hr : IsProb r) : IsProb (diagonalLaw r) := by
  refine ⟨fun z => ?_, ?_⟩
  · dsimp [diagonalLaw]
    split_ifs
    · exact hr.1 z.1
    · rfl
  simp only [Fintype.sum_prod_type, diagonalLaw_marginal]
  exact hr.2

theorem prob_le_one (r : A → ℝ) (hr : IsProb r) (a : A) : r a ≤ 1 :=
  (Finset.single_le_sum (fun b _ => hr.1 b) (mem_univ a)).trans_eq hr.2

def diagonalWeight (μ : A × A → ℝ) : ℝ := (∏ a, μ (a, a)) / 2

theorem diagonalWeight_pos (μ : A × A → ℝ) (hμ : ∀ a, 0 < μ (a, a)) :
    0 < diagonalWeight μ := div_pos (Finset.prod_pos fun a _ => hμ a) (by norm_num)

theorem diagonalWeight_le_half (μ : A × A → ℝ) (hμ : IsProb μ) :
    diagonalWeight μ ≤ 1 / 2 := by
  exact div_le_div_of_nonneg_right (Finset.prod_le_one
    (fun a _ => hμ.1 (a, a)) (fun a _ => prob_le_one μ hμ (a, a))) (by norm_num)

theorem diagonalWeight_lt_one (μ : A × A → ℝ) (hμ : IsProb μ) : diagonalWeight μ < 1 :=
  lt_of_le_of_lt (diagonalWeight_le_half μ hμ) (by norm_num)

theorem diagonalWeight_le_diagonal (μ : A × A → ℝ) (hμ : IsProb μ) (a : A) :
    diagonalWeight μ ≤ μ (a, a) := by
  have hp : ∏ i, μ (i, i) ≤ μ (a, a) := by
    rw [← Finset.mul_prod_erase univ (fun i => μ (i, i)) (mem_univ a)]
    exact mul_le_of_le_one_right (hμ.1 (a, a)) (Finset.prod_le_one
      (fun i _ => hμ.1 (i, i)) (fun i _ => prob_le_one μ hμ (i, i)))
  have hnn : 0 ≤ ∏ i, μ (i, i) := Finset.prod_nonneg fun i _ => hμ.1 (i, i)
  unfold diagonalWeight
  linarith

def residualPair (μ : A × A → ℝ) (r : A → ℝ) (z : A × A) : ℝ :=
  (μ z - diagonalWeight μ * diagonalLaw r z) / (1 - diagonalWeight μ)

theorem residualPair_nonneg (μ : A × A → ℝ) (r : A → ℝ)
    (hμ : IsProb μ) (hr : IsProb r) (z : A × A) : 0 ≤ residualPair μ r z := by
  have hw : 0 ≤ diagonalWeight μ :=
    div_nonneg (Finset.prod_nonneg fun i _ => hμ.1 (i, i)) (by norm_num)
  apply div_nonneg _ (sub_nonneg.mpr (diagonalWeight_lt_one μ hμ).le)
  apply sub_nonneg.mpr
  rcases z with ⟨i, j⟩
  by_cases hij : i = j
  · subst j
    simp only [diagonalLaw]
    exact (mul_le_of_le_one_right hw (prob_le_one r hr i)).trans
      (diagonalWeight_le_diagonal μ hμ i)
  · simp only [diagonalLaw, if_neg hij, mul_zero]
    exact hμ.1 (i, j)

theorem residualPair_marginal (μ : A × A → ℝ) (r : A → ℝ)
    (hμ : IsProb μ) (hm : ∀ i, ∑ j, μ (i, j) = r i) (i : A) :
    ∑ j, residualPair μ r (i, j) = r i := by
  have hw : 1 - diagonalWeight μ ≠ 0 := ne_of_gt (sub_pos.mpr (diagonalWeight_lt_one μ hμ))
  simp only [residualPair, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hm, diagonalLaw_marginal]
  field_simp

theorem residualPair_isProb (μ : A × A → ℝ) (r : A → ℝ)
    (hμ : IsProb μ) (hr : IsProb r) (hm : ∀ i, ∑ j, μ (i, j) = r i) :
    IsProb (residualPair μ r) := by
  refine ⟨residualPair_nonneg μ r hμ hr, ?_⟩
  simp only [Fintype.sum_prod_type, residualPair_marginal μ r hμ hm]
  exact hr.2

theorem diagonal_decomposition (μ : A × A → ℝ) (r : A → ℝ)
    (hμ : IsProb μ) (z : A × A) :
    diagonalWeight μ * diagonalLaw r z +
      (1 - diagonalWeight μ) * residualPair μ r z = μ z := by
  have hw : 1 - diagonalWeight μ ≠ 0 := ne_of_gt (sub_pos.mpr (diagonalWeight_lt_one μ hμ))
  rw [residualPair, mul_div_cancel₀ _ hw]
  ring

theorem residualPair_symmetric (μ : A × A → ℝ) (r : A → ℝ)
    (hs : ∀ i j, μ (i, j) = μ (j, i)) (i j : A) :
    residualPair μ r (i, j) = residualPair μ r (j, i) := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp only [residualPair, diagonalLaw, if_neg hij, if_neg (Ne.symm hij), hs i j]

end Extensions.RepetitionCountLaw
