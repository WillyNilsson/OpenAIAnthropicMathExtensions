import Extensions.RepetitionWernerRate
import Extensions.RepetitionTail

/-!
# Dimension-uniform sharpness of the half exponent

The actual antisymmetric accepting effect has one-copy support exactly one
half, while its attained two-copy acceptance approaches one half as the local
dimension grows. Consequently every proposed universal coefficient strictly
larger than one half fails for a literal two-copy binary experiment.

This establishes the uniform-coefficient assertion. The stronger manuscript
construction for every prescribed pair of thresholds uses random projectors
and is not asserted by this module.
-/

noncomputable section

namespace Extensions.RepetitionWernerSharpness

open Matrix Finset Filter RepetitionGram RepetitionMarginal RepetitionOperational
open RepetitionPrefactor RepetitionWernerBridge RepetitionWernerValues RepetitionWernerRate
open scoped Classical MatrixOrder ComplexOrder Kronecker Topology

section OneColumn

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The literal single-column swap expectation on two local vectors. -/
theorem swap_expectation (x y : D → ℂ) :
    WernerQuantum.expectation (fun p : D × D => x p.1 * y p.2)
      (WernerQuantum.permutationMatrix Prod.swap) = ‖star x ⬝ᵥ y‖ ^ 2 := by
  rw [WernerQuantum.expectation_permutation]
  have he :
      (∑ p : D × D, star (x p.1 * y p.2) * (x p.2 * y p.1)) =
        (star x ⬝ᵥ y) * star (star x ⬝ᵥ y) := by
    simp only [Fintype.sum_prod_type, dotProduct, Pi.star_apply, star_sum,
      star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∑ p : D × D, star (x p.1 * y p.2) * (x p.2 * y p.1)).re = _
  rw [he, Complex.star_def, Complex.mul_conj]
  simp only [Complex.ofReal_re, Complex.sq_norm]

/-- The one-copy antisymmetric score is the familiar literal overlap formula. -/
theorem antisymmetric_expectation (x y : D → ℂ) :
    WernerQuantum.expectation (fun p : D × D => x p.1 * y p.2)
      WernerQuantum.antisymmetricProjector =
        (vecSq x * vecSq y - ‖star x ⬝ᵥ y‖ ^ 2) / 2 := by
  rw [antisymmetric_eq_oneColumn]
  simp only [WernerQuantum.oneColumnScore, WernerQuantum.expectation_sub,
    WernerQuantum.expectation_real_smul]
  rw [WernerQuantum.expectation_one, swap_expectation]
  change (1 / 2 : ℝ) * vecSq (fun p : D × D => x p.1 * y p.2) -
    (1 / 2 : ℝ) * ‖star x ⬝ᵥ y‖ ^ 2 = _
  rw [RepetitionRate.vecSq_tensorVector]
  ring

/-- Orthogonal basis letters attain one half, and no normalized complex product
input can exceed it. -/
theorem antisymmetric_one_optimum (hd : 2 ≤ Fintype.card D) :
    IsGreatest (productScores (antisymmetric (D := D))) (1 / 2) := by
  constructor
  · obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card
      (lt_of_lt_of_le (by decide : 1 < 2) hd)
    let x : Fin 2 → D → ℂ := ![Pi.single i 1, Pi.single j 1]
    have hx : ∀ l, vecSq (x l) = 1 := by
      intro l
      fin_cases l <;> simp [x, vecSq, Pi.single_apply, apply_ite]
    refine ⟨x, hx, ?_⟩
    rw [antisymmetric, qform_embed, antisymmetric_expectation, hx 0, hx 1]
    have he : star (x 0) ⬝ᵥ x 1 = 0 := by
      simp [x, dotProduct, Pi.single_apply, hij.symm]
    rw [he]
    norm_num
  · rintro r ⟨x, hx, rfl⟩
    rw [antisymmetric, qform_embed, antisymmetric_expectation, hx 0, hx 1]
    nlinarith [sq_nonneg ‖star (x 0) ⬝ᵥ x 1‖]

theorem support_antisymmetric_one (hd : 2 ≤ Fintype.card D) :
    support (antisymmetric (D := D)) = 1 / 2 :=
  support_eq_of_isGreatest _ (by norm_num) (antisymmetric_one_optimum hd)

/-- The operator in the counterexample is an actual accepting effect. -/
theorem antisymmetric_le_one : antisymmetric (D := D) ≤ 1 := by
  have he : embed (WernerQuantum.symmetricProjector (D := D)) + antisymmetric = 1 := by
    change (WernerQuantum.symmetricProjector + WernerQuantum.antisymmetricProjector).submatrix
      (finTwoArrowEquiv D) (finTwoArrowEquiv D) = 1
    rw [WernerQuantum.projectors_sum, Matrix.submatrix_one_equiv]
  have hp := embed_nonneg (WernerQuantum.symmetricProjector (D := D))
    WernerQuantum.symmetricProjector_posSemidef.nonneg
  have hid : (1 : Matrix (Fin 2 → D) (Fin 2 → D) ℂ) - antisymmetric =
      embed WernerQuantum.symmetricProjector := by rw [← he]; abel
  exact sub_nonneg.mp (hid.symm ▸ hp)

end OneColumn

/-- The attained pair acceptance approaches one half through valid finite
dimensions d=n+2. -/
theorem tendsto_antisymmetricValue :
    Tendsto (fun n : ℕ => antisymmetricValue (n + 2)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hi : Tendsto (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 2).2 tendsto_one_div_atTop_nhds_zero_nat
  have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hi.const_mul (1 / 2 : ℝ))
  convert h using 1
  · ext n
    dsimp only [antisymmetricValue]
    have hn : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  · norm_num

theorem exists_antisymmetricValue_gt {r : ℝ} (hr : r < 1 / 2) :
    ∃ d : ℕ, 2 ≤ d ∧ r < antisymmetricValue d := by
  obtain ⟨n, hn⟩ := ((tendsto_order.1 tendsto_antisymmetricValue).1 r hr).exists
  exact ⟨n + 2, by omega, hn⟩

/-- No coefficient above one half can satisfy the manuscript's tail bound
uniformly over finite-dimensional real effects. The counterexample uses the
literal binary outcome law at two copies and threshold one. -/
theorem exists_larger_coefficient_counterexample (α : ℝ) (hα : 1 / 2 < α) :
    ∃ d : ℕ, 2 ≤ d ∧
      ∃ ρ : Matrix (Fin 2 → Fin 2 → Fin d) (Fin 2 → Fin 2 → Fin d) ℂ,
        0 ≤ antisymmetric (D := Fin d) ∧ antisymmetric (D := Fin d) ≤ 1 ∧
        (antisymmetric (D := Fin d))ᵀ = antisymmetric ∧
        support (antisymmetric (D := Fin d)) = 1 / 2 ∧
        ρ ∈ separableStates ∧
        Real.exp (-α * 2 * RepetitionTail.binaryRelativeEntropy
          1 (support (antisymmetric (D := Fin d)))) <
            RepetitionMeasurement.tailProbability (antisymmetric (D := Fin d)) ρ 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp : Real.exp (-α * 2 * Real.log 2) < 1 / 2 := by
    have he : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    rw [← he]
    apply Real.exp_lt_exp.mpr
    nlinarith
  obtain ⟨d, hd, hv⟩ := exists_antisymmetricValue_gt hexp
  have hd' : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  obtain ⟨ρ, hρ, he⟩ := (antisymmetric_separable_even_optimum (D := Fin d) hd' 1).1
  refine ⟨d, hd, ρ, antisymmetric_nonneg, antisymmetric_le_one,
    antisymmetric_transpose, support_antisymmetric_one hd', hρ, ?_⟩
  rw [RepetitionMeasurement.tail_one, support_antisymmetric_one hd']
  have hp : Third.rt (ρ * copies (K := Fin 2) (antisymmetric (D := Fin d))) =
      antisymmetricValue d := by
    change Third.rt (ρ * copies (K := Fin (2 * 1)) (antisymmetric (D := Fin d))) =
      antisymmetricValue (Fintype.card (Fin d)) ^ 1 at he
    simpa only [Nat.mul_one, pow_one, Fintype.card_fin] using he
  rw [hp]
  convert hv using 1
  simp only [RepetitionTail.binaryRelativeEntropy, sub_self, zero_mul, add_zero,
    one_mul]
  norm_num

end Extensions.RepetitionWernerSharpness
