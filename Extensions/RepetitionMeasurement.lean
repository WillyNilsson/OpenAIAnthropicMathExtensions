import Extensions.RepetitionOperational
import Extensions.RepetitionClassical

/-!
# Actual binary measurements on repeated quantum scores

Outcome probabilities are the literal Born traces of the repeated binary
POVM. The moment generating function is proved equal to the copied tilted
observable; a scalar exponential-moment premise is not substituted for it.
-/
noncomputable section
namespace Extensions.RepetitionMeasurement
open Matrix Finset RepetitionPolar RepetitionGram RepetitionOperational
open RepetitionPrefactor
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {L K : Type} [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]
    {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- An actual product of possibly different column operators, regrouped by laboratory. -/
def columnProduct (A : K → Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ :=
  (productMatrix A).submatrix (regroupEquiv (K := K) (H := H))
    (regroupEquiv (K := K) (H := H))

theorem columnProduct_nonneg (A : K → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hA : ∀ i, 0 ≤ A i) : 0 ≤ columnProduct A :=
  ((productMatrix_nonneg A hA).posSemidef.submatrix _).nonneg

omit [DecidableEq L] [DecidableEq K] [∀ l, Fintype (H l)] in
theorem columnProduct_one :
    columnProduct (fun _ : K => (1 : Matrix (∀ l, H l) (∀ l, H l) ℂ)) = 1 := by
  rw [columnProduct, RepetitionFiniteAssembly.productMatrix_one, Matrix.submatrix_one_equiv]

omit [Fintype L] [DecidableEq L] [DecidableEq K] [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)] in
theorem columnProduct_const (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    columnProduct (fun _ : K => Y) = copies (K := K) Y := rfl

omit [Fintype L] [DecidableEq L] [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)] in
theorem columnProduct_sum {Q : Type} [Fintype Q]
    (A : K → Q → Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    (∑ y : K → Q, columnProduct (fun i => A i (y i))) =
      columnProduct (fun i => ∑ q, A i q) := by
  ext x z
  simp only [Matrix.sum_apply, columnProduct, Matrix.submatrix_apply, productMatrix]
  exact (Fintype.prod_sum (fun i q => A i q (fun l => x l i) (fun l => z l i))).symm

omit [Fintype L] [DecidableEq L] [DecidableEq K] [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)] in
theorem columnProduct_smul (c : K → ℝ)
    (A : K → Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    columnProduct (fun i => c i • A i) = (∏ i, c i) • columnProduct A := by
  ext x y
  simp only [columnProduct, Matrix.submatrix_apply, productMatrix, Matrix.smul_apply,
    Complex.real_smul, Finset.prod_mul_distrib, Complex.ofReal_prod]

/-- The two effects of the unmodified accepting measurement. -/
def binaryEffect (M : Matrix (∀ l, H l) (∀ l, H l) ℂ) (b : Bool) :
    Matrix (∀ l, H l) (∀ l, H l) ℂ := if b then M else 1 - M

omit [DecidableEq L] [∀ l, Fintype (H l)] in
theorem binaryEffect_nonneg (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : 0 ≤ M) (hM1 : M ≤ 1) (b : Bool) : 0 ≤ binaryEffect M b := by
  cases b
  · exact sub_nonneg.mpr hM1
  · exact hM

omit [DecidableEq L] [∀ l, Fintype (H l)] in
theorem binaryEffect_sum (M : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    ∑ b : Bool, binaryEffect M b = 1 := by
  simp only [Fintype.sum_bool, binaryEffect, Bool.false_eq_true, if_false, if_true]
  abel

/-- The complete outcome's literal effect, including arbitrary local copy entanglement. -/
def outcomeEffect (M : Matrix (∀ l, H l) (∀ l, H l) ℂ) (y : K → Bool) :
    Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ :=
  columnProduct (fun i => binaryEffect M (y i))

theorem outcomeEffect_nonneg (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : 0 ≤ M) (hM1 : M ≤ 1) (y : K → Bool) : 0 ≤ outcomeEffect M y :=
  columnProduct_nonneg _ (fun i => binaryEffect_nonneg M hM hM1 (y i))

omit [DecidableEq L] [∀ l, Fintype (H l)] in
theorem outcomeEffect_sum (M : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    ∑ y : K → Bool, outcomeEffect M y = 1 := by
  simp only [outcomeEffect]
  rw [columnProduct_sum (fun _ : K => binaryEffect M)]
  simp only [binaryEffect_sum, columnProduct_one]

/-- Literal Born probability of a complete binary record. -/
def probability (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (ρ : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ) (y : K → Bool) : ℝ :=
  Third.rt (ρ * outcomeEffect M y)

theorem probability_isProb (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : 0 ≤ M) (hM1 : M ≤ 1)
    (ρ : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ)
    (hρ : 0 ≤ ρ) (ht : ρ.trace = 1) : RepetitionClassical.IsProb (probability M ρ) := by
  constructor
  · intro y
    exact RepetitionTensorPower.rt_mul_nonneg _ _ hρ (outcomeEffect_nonneg M hM hM1 y)
  · simp only [probability, Third.rt, ← Complex.re_sum, ← Matrix.trace_sum,
      ← Matrix.mul_sum, outcomeEffect_sum, Matrix.mul_one, ht, Complex.one_re]

/-- The actual number of successes in the outcome record. -/
def successCount (y : K → Bool) : ℕ := ∑ i, if y i then 1 else 0

/-- The moment-generating observable of one original measurement. -/
def tilted (M : Matrix (∀ l, H l) (∀ l, H l) ℂ) (u : ℝ) :
    Matrix (∀ l, H l) (∀ l, H l) ℂ := 1 + (Real.exp u - 1) • M

omit [DecidableEq K] in
theorem exp_successCount (y : K → Bool) (u : ℝ) :
    Real.exp (u * successCount y) = ∏ i, (if y i then Real.exp u else 1) := by
  have he : u * (successCount y : ℝ) = ∑ i, if y i then u else 0 := by
    simp only [successCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [he, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  cases y i <;> simp

omit [DecidableEq L] [∀ l, Fintype (H l)] in
theorem tilted_binary_sum (M : Matrix (∀ l, H l) (∀ l, H l) ℂ) (u : ℝ) :
    (∑ b : Bool, (if b then Real.exp u else 1) • binaryEffect M b) = tilted M u := by
  simp only [Fintype.sum_bool, binaryEffect, Bool.false_eq_true, if_false, if_true,
    one_smul, tilted, sub_smul, one_smul]
  abel

/-- The complete Born moment equals the score of the literal copied tilted observable. -/
theorem moment_identity (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (ρ : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ) (u : ℝ) :
    (∑ y : K → Bool, probability M ρ y * Real.exp (u * successCount y)) =
      Third.rt (ρ * copies (K := K) (tilted M u)) := by
  have ho : (∑ y : K → Bool, Real.exp (u * successCount y) • outcomeEffect M y) =
      copies (K := K) (tilted M u) := by
    simp only [exp_successCount, outcomeEffect, ← columnProduct_smul]
    rw [columnProduct_sum (fun _ : K => fun b : Bool =>
      (if b then Real.exp u else 1) • binaryEffect M b)]
    simp only [tilted_binary_sum, columnProduct_const]
  rw [← ho]
  simp only [Matrix.mul_sum, Third.rt, Matrix.trace_sum, Complex.re_sum,
    Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, probability]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- The probability of at least the displayed fraction of successes. -/
def tailProbability (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (ρ : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ) (t : ℝ) : ℝ :=
  ∑ y : K → Bool, if (Fintype.card K : ℝ) * t ≤ successCount y then probability M ρ y else 0

/-- Finite exponential Markov bound on the actual binary quantum outcome law. -/
theorem tail_le_moment (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : 0 ≤ M) (hM1 : M ≤ 1)
    (ρ : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ) (hρ : 0 ≤ ρ)
    (t u : ℝ) (hu : 0 ≤ u) :
    tailProbability M ρ t ≤ Real.exp (-u * (Fintype.card K : ℝ) * t) *
      ∑ y : K → Bool, probability M ρ y * Real.exp (u * successCount y) := by
  rw [tailProbability, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have hp : 0 ≤ probability M ρ y :=
    RepetitionTensorPower.rt_mul_nonneg _ _ hρ (outcomeEffect_nonneg M hM hM1 y)
  split_ifs with h
  · have he : 1 ≤ Real.exp (u * ((successCount y : ℝ) - (Fintype.card K : ℝ) * t)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hu (sub_nonneg.mpr h))
    calc
      probability M ρ y ≤ probability M ρ y *
          Real.exp (u * ((successCount y : ℝ) - (Fintype.card K : ℝ) * t)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he hp
      _ = _ := by
        rw [show -u * (Fintype.card K : ℝ) * t = -(u * ((Fintype.card K : ℝ) * t)) by ring]
        rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
        congr 2
        ring
  · positivity

omit [DecidableEq K] in
theorem full_success_iff (y : K → Bool) :
    (Fintype.card K : ℝ) ≤ successCount y ↔ y = fun _ => true := by
  have hc : successCount y = (univ.filter (fun i => y i = true)).card := by
    simp only [successCount, Finset.sum_boole, Nat.cast_id]
  rw [hc, Nat.cast_le]
  have hle := Finset.card_filter_le (univ : Finset K) (fun i => y i = true)
  constructor
  · intro h
    have he : (univ.filter (fun i => y i = true)).card = univ.card :=
      le_antisymm hle h
    have hall := Finset.card_filter_eq_iff.mp he
    funext i
    exact hall i (mem_univ i)
  · intro h
    subst y
    simp

/-- The maximal-success tail is exactly the literal all-accepting Born score. -/
theorem tail_one (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (ρ : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ) :
    tailProbability M ρ 1 = Third.rt (ρ * copies (K := K) M) := by
  simp only [tailProbability, mul_one, full_success_iff, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, probability, outcomeEffect, binaryEffect, columnProduct_const]

#print axioms tail_le_moment

#print axioms probability_isProb
#print axioms moment_identity
end Extensions.RepetitionMeasurement
