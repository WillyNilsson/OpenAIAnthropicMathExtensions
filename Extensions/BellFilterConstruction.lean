import Extensions.BellFourierFilter
import Mathlib.Algebra.Field.GeomSum

/-!
# The concrete nonnegative Bell count filter

This is the actual even power of a normalized finite exponential sum, with
its positive center, bounded finite-frequency expansion and Fourier cost.
-/

noncomputable section

namespace Extensions.BellFilterConstruction

open Finset BellWalsh BellFourierFilter
open scoped ComplexConjugate

variable {n : ℕ}

theorem expPhase_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    expPhase (∑ a ∈ S, f a) = ∏ a ∈ S, expPhase (f a) := by
  simp [expPhase, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

theorem expPhase_nat_mul (k : ℕ) (x : ℝ) :
    expPhase ((k : ℝ) * x) = expPhase x ^ k := by
  unfold expPhase
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

theorem conj_expPhase (x : ℝ) : conj (expPhase x) = expPhase (-x) := by
  unfold expPhase
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.ofReal_neg, neg_mul]

def dirichletMean (q : ℕ) (x : ℝ) : ℂ :=
  (q : ℂ)⁻¹ * ∑ k : Fin q, expPhase ((k : ℝ) * x)

theorem dirichletMean_zero {q : ℕ} (hq : 0 < q) : dirichletMean q 0 = 1 := by
  simp [dirichletMean, expPhase_zero, hq.ne']

theorem norm_dirichletMean_le_one (q : ℕ) (x : ℝ) : ‖dirichletMean q x‖ ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq, dirichletMean]
  have hs : ‖∑ k : Fin q, expPhase ((k : ℝ) * x)‖ ≤ (q : ℝ) := by
    calc
      _ ≤ ∑ k : Fin q, ‖expPhase ((k : ℝ) * x)‖ := norm_sum_le _ _
      _ = _ := by simp [norm_expPhase]
  calc
    ‖dirichletMean q x‖ = (q : ℝ)⁻¹ * ‖∑ k : Fin q, expPhase ((k : ℝ) * x)‖ := by
      simp [dirichletMean]
    _ ≤ (q : ℝ)⁻¹ * (q : ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq)

theorem conj_dirichletMean (q : ℕ) (x : ℝ) :
    conj (dirichletMean q x) = dirichletMean q (-x) := by
  simp only [dirichletMean, map_mul, map_inv₀, map_natCast, map_sum, conj_expPhase]
  congr 2
  funext k
  congr 1
  ring

def countFilter (q r : ℕ) (θ j₀ j : ℝ) : ℝ :=
  ‖dirichletMean q (θ * (j - j₀))‖ ^ (2 * r)

theorem countFilter_nonneg (q r : ℕ) (θ j₀ j : ℝ) :
    0 ≤ countFilter q r θ j₀ j := by
  unfold countFilter
  positivity

theorem countFilter_le_one (q r : ℕ) (θ j₀ j : ℝ) :
    countFilter q r θ j₀ j ≤ 1 := by
  exact pow_le_one₀ (norm_nonneg _) (norm_dirichletMean_le_one _ _)

theorem countFilter_center {q : ℕ} (hq : 0 < q) (r : ℕ) (θ j₀ : ℝ) :
    countFilter q r θ j₀ j₀ = 1 := by
  simp [countFilter, dirichletMean_zero hq]

abbrev Sample (q r : ℕ) := Fin r → Fin q

def sampleSum {q r : ℕ} (a : Sample q r) : ℝ := ∑ i, (a i : ℝ)

theorem sampleSum_nonneg {q r : ℕ} (a : Sample q r) : 0 ≤ sampleSum a := by
  exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem sampleSum_le {q r : ℕ} (a : Sample q r) :
    sampleSum a ≤ (r : ℝ) * (q - 1 : ℕ) := by
  calc
    _ ≤ ∑ _i : Fin r, ((q - 1 : ℕ) : ℝ) := by
      exact Finset.sum_le_sum fun i _ =>
        Nat.cast_le.mpr (Nat.le_pred_of_lt (a i).isLt)
    _ = _ := by simp

theorem abs_sampleSum_sub_le {q r : ℕ} (a b : Sample q r) :
    |sampleSum a - sampleSum b| ≤ (r : ℝ) * (q - 1 : ℕ) := by
  rw [abs_le]
  constructor <;> linarith [sampleSum_nonneg a, sampleSum_nonneg b,
    sampleSum_le a, sampleSum_le b]

theorem sum_phase_pow (q r : ℕ) (x : ℝ) :
    (∑ k : Fin q, expPhase ((k : ℝ) * x)) ^ r =
      ∑ a : Sample q r, expPhase (sampleSum a * x) := by
  calc
    _ = ∏ _i : Fin r, ∑ k : Fin q, expPhase ((k : ℝ) * x) := by simp
    _ = ∑ a : Sample q r, ∏ i : Fin r, expPhase ((a i : ℝ) * x) :=
      Fintype.prod_sum (fun (_i : Fin r) (k : Fin q) => expPhase ((k : ℝ) * x))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← expPhase_sum]
      congr 1
      exact (Finset.sum_mul _ _ _).symm

theorem dirichletMean_pow (q r : ℕ) (x : ℝ) :
    dirichletMean q x ^ r =
      ((q : ℂ)⁻¹) ^ r * ∑ a : Sample q r, expPhase (sampleSum a * x) := by
  rw [dirichletMean, mul_pow, sum_phase_pow]

theorem ofReal_norm_even_pow (z : ℂ) (r : ℕ) :
    ((‖z‖ ^ (2 * r) : ℝ) : ℂ) = z ^ r * conj z ^ r := by
  rw [pow_mul, Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self, mul_pow]
  ring

def filterFrequency {q r : ℕ} (θ : ℝ) (ab : Sample q r × Sample q r) : ℝ :=
  θ * (sampleSum ab.1 - sampleSum ab.2)

def filterCoefficient (q r : ℕ) (θ j₀ : ℝ) (ab : Sample q r × Sample q r) : ℂ :=
  ((q : ℂ)⁻¹) ^ (2 * r) * expPhase (-(filterFrequency θ ab * j₀))

theorem countFilter_expansion (q r : ℕ) (θ j₀ j : ℝ) :
    (countFilter q r θ j₀ j : ℂ) =
      ∑ ab : Sample q r × Sample q r,
        filterCoefficient q r θ j₀ ab * expPhase (filterFrequency θ ab * j) := by
  unfold countFilter
  rw [ofReal_norm_even_pow, conj_dirichletMean, dirichletMean_pow, dirichletMean_pow]
  rw [Fintype.sum_prod_type]
  simp only [filterCoefficient, filterFrequency]
  calc
    ((q : ℂ)⁻¹ ^ r * ∑ a : Sample q r, expPhase (sampleSum a * (θ * (j - j₀)))) *
        ((q : ℂ)⁻¹ ^ r * ∑ b : Sample q r, expPhase (sampleSum b * -(θ * (j - j₀)))) =
        ((q : ℂ)⁻¹ ^ (2 * r)) *
          (∑ a : Sample q r, ∑ b : Sample q r,
            expPhase (sampleSum a * (θ * (j - j₀))) *
              expPhase (sampleSum b * -(θ * (j - j₀)))) := by
      rw [← Finset.sum_mul_sum]
      simp only [two_mul, pow_add]
      ring
    _ = ∑ a : Sample q r, ∑ b : Sample q r,
        (q : ℂ)⁻¹ ^ (2 * r) *
          expPhase (-(θ * (sampleSum a - sampleSum b) * j₀)) *
            expPhase (θ * (sampleSum a - sampleSum b) * j) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [mul_assoc, mul_assoc]
      congr 1
      rw [← expPhase_add, ← expPhase_add]
      congr 1
      ring

theorem abs_filterFrequency_le {q r : ℕ} (θ : ℝ) (ab : Sample q r × Sample q r) :
    |filterFrequency θ ab| ≤ |θ| * (r : ℝ) * (q - 1 : ℕ) := by
  unfold filterFrequency
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_sampleSum_sub_le _ _) (abs_nonneg _)

theorem norm_filterCoefficient (q r : ℕ) (θ j₀ : ℝ) (ab : Sample q r × Sample q r) :
    ‖filterCoefficient q r θ j₀ ab‖ = ((q : ℝ)⁻¹) ^ (2 * r) := by
  simp [filterCoefficient, norm_expPhase]

theorem sum_norm_filterCoefficient {q : ℕ} (hq : 0 < q) (r : ℕ) (θ j₀ : ℝ) :
    ∑ ab : Sample q r × Sample q r, ‖filterCoefficient q r θ j₀ ab‖ = 1 := by
  have hcard : (Fintype.card (Sample q r × Sample q r) : ℝ) = (q : ℝ) ^ (2 * r) := by
    simp [Sample, pow_mul, pow_two]
    ring
  simp only [norm_filterCoefficient, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hcard]
  rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne'))]

theorem fourierBudget_filter_mul_le {q : ℕ} (hq : 0 < q)
    (r : ℕ) (θ j₀ : ℝ) (μ : Word n → ℝ) :
    fourierBudget (fun s => countFilter q r θ j₀ (plusCount s : ℝ) * μ s) ≤
      Real.exp ((n : ℝ) * (|θ| * (r : ℝ) * (q - 1 : ℕ)) / 2) * fourierBudget μ := by
  have h := complexBudget_bounded_frequencies_le
    (filterCoefficient q r θ j₀) (filterFrequency θ) (realLift μ)
    1 (|θ| * (r : ℝ) * (q - 1 : ℕ))
    (le_of_eq (sum_norm_filterCoefficient hq r θ j₀))
    (abs_filterFrequency_le θ)
  rw [one_mul, complexBudget_realLift] at h
  rw [← complexBudget_realLift]
  convert h using 1
  congr 1
  funext s
  simp only [realLift, Complex.ofReal_mul, countFilter_expansion]

theorem fourierBudget_normalized_filter_le {q : ℕ} (hq : 0 < q)
    (r : ℕ) (θ j₀ : ℝ) (μ : Word n → ℝ) {Z : ℝ} (hZ : 0 < Z) :
    fourierBudget (fun s => countFilter q r θ j₀ (plusCount s : ℝ) * μ s / Z) ≤
      Real.exp ((n : ℝ) * (|θ| * (r : ℝ) * (q - 1 : ℕ)) / 2) * fourierBudget μ / Z := by
  rw [fourierBudget_div_pos _ hZ]
  exact div_le_div_of_nonneg_right (fourierBudget_filter_mul_le hq r θ j₀ μ) hZ.le

theorem fourierBudget_filter_pi_le {q : ℕ} (hq : 0 < q)
    (r : ℕ) (N j₀ : ℝ) (hN : 0 < N) (hn : (n : ℝ) ≤ N) (μ : Word n → ℝ) :
    fourierBudget (fun s => countFilter q r (Real.pi / N) j₀ (plusCount s : ℝ) * μ s) ≤
      Real.exp (Real.pi * (r : ℝ) * (q : ℝ) / 2) * fourierBudget μ := by
  refine (fourierBudget_filter_mul_le hq r (Real.pi / N) j₀ μ).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  apply Real.exp_le_exp.mpr
  rw [abs_div, abs_of_pos Real.pi_pos, abs_of_pos hN]
  have hnπ : (n : ℝ) * (Real.pi / N) ≤ Real.pi := by
    calc
      _ ≤ N * (Real.pi / N) :=
        mul_le_mul_of_nonneg_right hn (div_nonneg Real.pi_pos.le hN.le)
      _ = _ := mul_div_cancel₀ _ hN.ne'
  have hpred : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
  calc
    (n : ℝ) * (Real.pi / N * (r : ℝ) * (q - 1 : ℕ)) / 2 =
        ((n : ℝ) * (Real.pi / N) * (r : ℝ) * (q - 1 : ℕ)) / 2 := by ring
    _ ≤ (Real.pi * (r : ℝ) * (q - 1 : ℕ)) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnπ (Nat.cast_nonneg r)) (Nat.cast_nonneg _)
    _ ≤ (Real.pi * (r : ℝ) * (q : ℝ)) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hpred (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg r))

theorem fourierBudget_normalized_filter_pi_le {q : ℕ} (hq : 0 < q)
    (r : ℕ) (N j₀ : ℝ) (hN : 0 < N) (hn : (n : ℝ) ≤ N)
    (μ : Word n → ℝ) {Z : ℝ} (hZ : 0 < Z) :
    fourierBudget (fun s => countFilter q r (Real.pi / N) j₀ (plusCount s : ℝ) * μ s / Z) ≤
      Real.exp (Real.pi * (r : ℝ) * (q : ℝ) / 2) * fourierBudget μ / Z := by
  rw [fourierBudget_div_pos _ hZ]
  exact div_le_div_of_nonneg_right (fourierBudget_filter_pi_le hq r N j₀ hN hn μ) hZ.le

theorem norm_expPhase_sub_one (x : ℝ) :
    ‖expPhase x - 1‖ = 2 * |Real.sin (x / 2)| := by
  unfold expPhase
  rw [mul_comm (x : ℂ) Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
  simp [Real.norm_eq_abs]

theorem phase_denominator_lower (x : ℝ) (hx : |x| ≤ Real.pi) :
    2 * |x| / Real.pi ≤ ‖expPhase x - 1‖ := by
  have hxhalf : |x / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hx (by norm_num)
  rw [norm_expPhase_sub_one]
  calc
    2 * |x| / Real.pi = 2 * (2 / Real.pi * |x / 2|) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ 2 * |Real.sin (x / 2)| :=
      mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hxhalf) (by norm_num)

theorem phase_geometric_sum (q : ℕ) (x : ℝ) :
    (∑ k : Fin q, expPhase ((k : ℝ) * x)) * (expPhase x - 1) =
      expPhase ((q : ℝ) * x) - 1 := by
  simp only [expPhase_nat_mul]
  rw [Fin.sum_univ_eq_sum_range]
  exact geom_sum_mul _ _

theorem norm_phase_sum_le (q : ℕ) (x : ℝ)
    (hx : 0 < |x|) (hπ : |x| ≤ Real.pi) :
    ‖∑ k : Fin q, expPhase ((k : ℝ) * x)‖ ≤ Real.pi / |x| := by
  have h : ‖∑ k : Fin q, expPhase ((k : ℝ) * x)‖ * (2 * |x| / Real.pi) ≤ 2 := by
    calc
      _ ≤ ‖∑ k : Fin q, expPhase ((k : ℝ) * x)‖ * ‖expPhase x - 1‖ :=
        mul_le_mul_of_nonneg_left (phase_denominator_lower x hπ) (norm_nonneg _)
      _ = ‖expPhase ((q : ℝ) * x) - 1‖ := by
        rw [← norm_mul, phase_geometric_sum]
      _ ≤ ‖expPhase ((q : ℝ) * x)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_expPhase, norm_one]; norm_num
  have h' : ‖∑ k : Fin q, expPhase ((k : ℝ) * x)‖ * (2 * |x|) ≤ 2 * Real.pi := by
    apply (div_le_iff₀ Real.pi_pos).mp
    simpa only [mul_div_assoc] using h
  apply (le_div_iff₀ hx).mpr
  nlinarith

theorem norm_dirichletMean_tail {q : ℕ} (hq : 0 < q) (x : ℝ)
    (hx : 0 < |x|) (hπ : |x| ≤ Real.pi) :
    ‖dirichletMean q x‖ ≤ Real.pi / ((q : ℝ) * |x|) := by
  calc
    ‖dirichletMean q x‖ = ‖∑ k : Fin q, expPhase ((k : ℝ) * x)‖ / (q : ℝ) := by
      simp [dirichletMean, div_eq_mul_inv, mul_comm]
    _ ≤ (Real.pi / |x|) / (q : ℝ) :=
      div_le_div_of_nonneg_right (norm_phase_sum_le q x hx hπ)
        (Nat.cast_pos.mpr hq).le
    _ = _ := by rw [div_div, mul_comm |x| (q : ℝ)]

theorem countFilter_tail {q : ℕ} (hq : 0 < q) (r : ℕ)
    (N j₀ j : ℝ) (hN : 0 < N) (hd : 0 < |j - j₀|) (hdN : |j - j₀| ≤ N) :
    countFilter q r (Real.pi / N) j₀ j ≤
      (N / ((q : ℝ) * |j - j₀|)) ^ (2 * r) := by
  have habs : |Real.pi / N * (j - j₀)| = Real.pi / N * |j - j₀| := by
    rw [abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_pos hN]
  have hx : 0 < |Real.pi / N * (j - j₀)| := by
    rw [habs]
    exact mul_pos (div_pos Real.pi_pos hN) hd
  have hxπ : |Real.pi / N * (j - j₀)| ≤ Real.pi := by
    rw [habs]
    calc
      _ ≤ Real.pi / N * N :=
        mul_le_mul_of_nonneg_left hdN (div_nonneg Real.pi_pos.le hN.le)
      _ = _ := div_mul_cancel₀ _ hN.ne'
  have h := norm_dirichletMean_tail hq (Real.pi / N * (j - j₀)) hx hxπ
  have heq : Real.pi / ((q : ℝ) * |Real.pi / N * (j - j₀)|) =
      N / ((q : ℝ) * |j - j₀|) := by
    rw [habs]
    field_simp [hN.ne', Real.pi_ne_zero]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.trans_eq heq) _

theorem countFilter_window_tail {q : ℕ} (hq : 0 < q) (r : ℕ)
    (N W j₀ j : ℝ) (hN : 0 < N) (hW : 0 < W)
    (hWd : W ≤ |j - j₀|) (hdN : |j - j₀| ≤ N) :
    countFilter q r (Real.pi / N) j₀ j ≤ (N / ((q : ℝ) * W)) ^ (2 * r) := by
  refine (countFilter_tail hq r N j₀ j hN (hW.trans_le hWd) hdN).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_left hN.le
  · positivity
  · exact mul_le_mul_of_nonneg_left hWd (Nat.cast_nonneg q)

end Extensions.BellFilterConstruction
