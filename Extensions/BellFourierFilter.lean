import Extensions.BellWalsh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fourier cost of actual Bell count filters

The complex budget below extends the literal Walsh budget used by the finite
operational theorem. Character multiplication, count modulation and finite
trigonometric combinations are proved on the actual Boolean law.
-/

noncomputable section

namespace Extensions.BellFourierFilter

open Finset BellWalsh

variable {n : ℕ}

def complexTransform (q : Word n → ℂ) (u : Word n) : ℂ :=
  ∑ s, q s * (character s u : ℂ)

def complexBudget (q : Word n → ℂ) : ℝ :=
  ∑ u, ‖complexTransform q u‖

def realLift (q : Word n → ℝ) : Word n → ℂ := fun s => (q s : ℂ)

theorem complexTransform_realLift (q : Word n → ℝ) (u : Word n) :
    complexTransform (realLift q) u = (transform q u : ℂ) := by
  simp [complexTransform, realLift, transform]

theorem complexBudget_realLift (q : Word n → ℝ) :
    complexBudget (realLift q) = fourierBudget q := by
  simp [complexBudget, complexTransform_realLift, fourierBudget, Complex.norm_real,
    Real.norm_eq_abs]

theorem complexBudget_nonneg (q : Word n → ℂ) : 0 ≤ complexBudget q :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem complexTransform_add (q r : Word n → ℂ) (u : Word n) :
    complexTransform (fun s => q s + r s) u =
      complexTransform q u + complexTransform r u := by
  simp [complexTransform, add_mul, Finset.sum_add_distrib]

theorem complexTransform_mul_const (c : ℂ) (q : Word n → ℂ) (u : Word n) :
    complexTransform (fun s => c * q s) u = c * complexTransform q u := by
  simp [complexTransform, mul_assoc, Finset.mul_sum]

theorem complexBudget_add_le (q r : Word n → ℂ) :
    complexBudget (fun s => q s + r s) ≤ complexBudget q + complexBudget r := by
  simp only [complexBudget, complexTransform_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => norm_add_le _ _

theorem complexBudget_mul_const (c : ℂ) (q : Word n → ℂ) :
    complexBudget (fun s => c * q s) = ‖c‖ * complexBudget q := by
  simp [complexBudget, complexTransform_mul_const, Finset.mul_sum]

theorem complexTransform_sum {α : Type*} (S : Finset α)
    (q : α → Word n → ℂ) (u : Word n) :
    complexTransform (fun s => ∑ a ∈ S, q a s) u =
      ∑ a ∈ S, complexTransform (q a) u := by
  simp only [complexTransform, Finset.sum_mul]
  exact Finset.sum_comm

theorem complexBudget_sum_le {α : Type*} (S : Finset α)
    (q : α → Word n → ℂ) :
    complexBudget (fun s => ∑ a ∈ S, q a s) ≤
      ∑ a ∈ S, complexBudget (q a) := by
  classical
  simp only [complexBudget, complexTransform_sum]
  calc
    ∑ u, ‖∑ a ∈ S, complexTransform (q a) u‖ ≤
        ∑ u, ∑ a ∈ S, ‖complexTransform (q a) u‖ :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ = _ := Finset.sum_comm

theorem complexTransform_character_mul (v : Word n) (q : Word n → ℂ)
    (u : Word n) :
    complexTransform (fun s => (character s v : ℂ) * q s) u =
      complexTransform q (xor v u) := by
  unfold complexTransform
  apply Finset.sum_congr rfl
  intro s _
  rw [character_xor, Complex.ofReal_mul]
  ring

theorem complexBudget_character_mul (v : Word n) (q : Word n → ℂ) :
    complexBudget (fun s => (character s v : ℂ) * q s) = complexBudget q := by
  simp only [complexBudget, complexTransform_character_mul]
  exact sum_xor (R := ℝ) v (fun u => ‖complexTransform q u‖)

theorem complexBudget_affine_character_le (a b : ℂ) (v : Word n)
    (q : Word n → ℂ) :
    complexBudget (fun s => (a + b * (character s v : ℂ)) * q s) ≤
      (‖a‖ + ‖b‖) * complexBudget q := by
  have h := complexBudget_add_le (fun s => a * q s)
    (fun s => b * ((character s v : ℂ) * q s))
  simp only [complexBudget_mul_const, complexBudget_character_mul] at h
  convert h using 1 <;> first | congr 1; funext s; ring | ring

theorem complexBudget_affine_product_le {α : Type*} (S : Finset α)
    (a b : α → ℂ) (v : α → Word n) (q : Word n → ℂ) :
    complexBudget (fun s => (∏ i ∈ S, (a i + b i * (character s (v i) : ℂ))) * q s) ≤
      (∏ i ∈ S, (‖a i‖ + ‖b i‖)) * complexBudget q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [complexBudget]
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    calc
      complexBudget (fun s => (a i + b i * (character s (v i) : ℂ)) *
          (∏ j ∈ S, (a j + b j * (character s (v j) : ℂ))) * q s) =
          complexBudget (fun s => (a i + b i * (character s (v i) : ℂ)) *
            ((∏ j ∈ S, (a j + b j * (character s (v j) : ℂ))) * q s)) := by
        congr 1; funext s; ring
      _ ≤ (‖a i‖ + ‖b i‖) *
          complexBudget (fun s => (∏ j ∈ S, (a j + b j * (character s (v j) : ℂ))) * q s) :=
        complexBudget_affine_character_le _ _ _ _
      _ ≤ (‖a i‖ + ‖b i‖) *
          ((∏ j ∈ S, (‖a j‖ + ‖b j‖)) * complexBudget q) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

def plusCount (s : Word n) : ℕ := ∑ i, if s i then 0 else 1

def singleBit (i : Fin n) : Word n := fun j => if j = i then true else false

theorem character_singleBit (s : Word n) (i : Fin n) :
    character s (singleBit i) = bitCharacter (s i) true := by
  classical
  unfold character
  rw [Finset.prod_eq_single i]
  · simp [singleBit]
  · intro j _ hj
    simp [singleBit, hj, bitCharacter]
  · simp

def expPhase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem expPhase_zero : expPhase 0 = 1 := by simp [expPhase]

theorem expPhase_add (x y : ℝ) : expPhase (x + y) = expPhase x * expPhase y := by
  simp [expPhase, add_mul, Complex.exp_add]

theorem norm_expPhase (t : ℝ) : ‖expPhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

def bitPhase (θ : ℝ) (b : Bool) : ℂ := if b then 1 else expPhase θ

theorem bitPhase_exp (θ : ℝ) (b : Bool) :
    bitPhase θ b = expPhase (θ * ((if b then 0 else 1 : ℕ) : ℝ)) := by
  cases b <;> simp [bitPhase, expPhase_zero]

theorem countPhase_eq_prod (θ : ℝ) (s : Word n) :
    expPhase (θ * (plusCount s : ℝ)) = ∏ i, bitPhase θ (s i) := by
  simp only [plusCount, Nat.cast_sum, bitPhase_exp]
  simp only [expPhase, Complex.ofReal_mul, Complex.ofReal_sum]
  rw [Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]

def phaseA (θ : ℝ) : ℂ := expPhase (θ / 2) * (Real.cos (θ / 2) : ℂ)

def phaseB (θ : ℝ) : ℂ := expPhase (θ / 2) * ((Real.sin (θ / 2) : ℂ) * Complex.I)

theorem bitPhase_affine (θ : ℝ) (b : Bool) :
    bitPhase θ b = phaseA θ + phaseB θ * (bitCharacter b true : ℂ) := by
  have hp : expPhase (θ / 2) =
      (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * Complex.I := by
    unfold expPhase
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hm : expPhase (-(θ / 2)) =
      (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I := by
    unfold expPhase
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  cases b
  · simp only [bitPhase, Bool.false_eq_true, ↓reduceIte, bitCharacter, Bool.false_and,
      Bool.false_eq_true, Complex.ofReal_one, mul_one]
    calc
      expPhase θ = expPhase (θ / 2 + θ / 2) := by congr 1; ring
      _ = expPhase (θ / 2) * expPhase (θ / 2) := expPhase_add _ _
      _ = _ := by rw [hp]; unfold phaseA phaseB; rw [hp]; ring
  · simp only [bitPhase, ↓reduceIte, bitCharacter, Bool.true_and,
      Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one]
    calc
      (1 : ℂ) = expPhase (θ / 2 + -(θ / 2)) := by simp [expPhase_zero]
      _ = expPhase (θ / 2) * expPhase (-(θ / 2)) := expPhase_add _ _
      _ = _ := by rw [hm]; unfold phaseA phaseB; ring

theorem norm_phaseA (θ : ℝ) : ‖phaseA θ‖ = |Real.cos (θ / 2)| := by
  unfold phaseA
  rw [norm_mul, norm_expPhase, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem norm_phaseB (θ : ℝ) : ‖phaseB θ‖ = |Real.sin (θ / 2)| := by
  unfold phaseB
  rw [norm_mul, norm_mul, norm_expPhase, Complex.norm_I, mul_one, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

def modulate (θ : ℝ) (q : Word n → ℂ) : Word n → ℂ :=
  fun s => expPhase (θ * (plusCount s : ℝ)) * q s

theorem complexBudget_modulate_le (θ : ℝ) (q : Word n → ℂ) :
    complexBudget (modulate θ q) ≤
      (|Real.cos (θ / 2)| + |Real.sin (θ / 2)|) ^ n * complexBudget q := by
  have h := complexBudget_affine_product_le (Finset.univ : Finset (Fin n))
    (fun _ => phaseA θ) (fun _ => phaseB θ) singleBit q
  change complexBudget (fun s => expPhase (θ * (plusCount s : ℝ)) * q s) ≤ _
  simpa only [countPhase_eq_prod, bitPhase_affine, character_singleBit,
    norm_phaseA, norm_phaseB, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using h

theorem trig_cost_le_exp (θ : ℝ) :
    |Real.cos (θ / 2)| + |Real.sin (θ / 2)| ≤ Real.exp (|θ| / 2) := by
  calc
    |Real.cos (θ / 2)| + |Real.sin (θ / 2)| ≤ 1 + |θ / 2| :=
      add_le_add (Real.abs_cos_le_one _) Real.abs_sin_le_abs
    _ = 1 + |θ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp (|θ| / 2) := by linarith [Real.add_one_le_exp (|θ| / 2)]

theorem complexBudget_modulate_exp_le (θ : ℝ) (q : Word n → ℂ) :
    complexBudget (modulate θ q) ≤
      Real.exp ((n : ℝ) * |θ| / 2) * complexBudget q := by
  refine (complexBudget_modulate_le θ q).trans ?_
  apply mul_le_mul_of_nonneg_right _ (complexBudget_nonneg q)
  calc
    (|Real.cos (θ / 2)| + |Real.sin (θ / 2)|) ^ n ≤
        Real.exp (|θ| / 2) ^ n :=
      pow_le_pow_left₀ (by positivity) (trig_cost_le_exp θ) n
    _ = Real.exp ((n : ℝ) * |θ| / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem complexBudget_finite_modulations_le {α : Type*} [Fintype α]
    (c : α → ℂ) (θ : α → ℝ) (q : Word n → ℂ) :
    complexBudget (fun s => (∑ a, c a * expPhase (θ a * (plusCount s : ℝ))) * q s) ≤
      (∑ a, ‖c a‖ * Real.exp ((n : ℝ) * |θ a| / 2)) * complexBudget q := by
  classical
  have h := complexBudget_sum_le (Finset.univ : Finset α)
    (fun a s => c a * modulate (θ a) q s)
  calc
    complexBudget (fun s => (∑ a, c a * expPhase (θ a * (plusCount s : ℝ))) * q s) =
        complexBudget (fun s => ∑ a, c a * modulate (θ a) q s) := by
      congr 1; funext s
      simp [modulate, Finset.sum_mul, mul_assoc]
    _ ≤ ∑ a, complexBudget (fun s => c a * modulate (θ a) q s) := h
    _ = ∑ a, ‖c a‖ * complexBudget (modulate (θ a) q) := by
      simp only [complexBudget_mul_const]
    _ ≤ ∑ a, ‖c a‖ *
        (Real.exp ((n : ℝ) * |θ a| / 2) * complexBudget q) := by
      exact Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (complexBudget_modulate_exp_le (θ a) q) (norm_nonneg _)
    _ = _ := by simp only [← mul_assoc, ← Finset.sum_mul]

theorem complexBudget_bounded_frequencies_le {α : Type*} [Fintype α]
    (c : α → ℂ) (θ : α → ℝ) (q : Word n → ℂ) (C Ω : ℝ)
    (hc : ∑ a, ‖c a‖ ≤ C) (hθ : ∀ a, |θ a| ≤ Ω) :
    complexBudget (fun s => (∑ a, c a * expPhase (θ a * (plusCount s : ℝ))) * q s) ≤
      C * Real.exp ((n : ℝ) * Ω / 2) * complexBudget q := by
  refine (complexBudget_finite_modulations_le c θ q).trans ?_
  apply mul_le_mul_of_nonneg_right _ (complexBudget_nonneg q)
  calc
    ∑ a, ‖c a‖ * Real.exp ((n : ℝ) * |θ a| / 2) ≤
        ∑ a, ‖c a‖ * Real.exp ((n : ℝ) * Ω / 2) := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hθ a) (Nat.cast_nonneg n)) (by norm_num)
    _ = (∑ a, ‖c a‖) * Real.exp ((n : ℝ) * Ω / 2) := by rw [Finset.sum_mul]
    _ ≤ C * Real.exp ((n : ℝ) * Ω / 2) :=
      mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)

theorem fourierBudget_div_pos (q : Word n → ℝ) {Z : ℝ} (hZ : 0 < Z) :
    fourierBudget (fun s => q s / Z) = fourierBudget q / Z := by
  unfold fourierBudget transform
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, abs_div, abs_of_pos hZ]

end Extensions.BellFourierFilter
