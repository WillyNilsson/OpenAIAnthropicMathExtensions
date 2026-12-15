import Extensions.RepetitionCountMultinomial
import Extensions.RepetitionRelativeEntropy
import Extensions.RepetitionIidMoments
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Uniform local multinomial estimates from the actual factorial formula

Only a bounded Stirling remainder is needed. The normalization and finite
word-count identity come from RepetitionCountMultinomial.
-/

noncomputable section
namespace Extensions.RepetitionCountStirling
open Finset RepetitionClassical RepetitionCountLaw RepetitionRelativeEntropy
open scoped Classical

def factorialCore (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log n - n + Real.log n / 2

theorem factorialCore_le (n : ℕ) (hn : 0 < n) :
    factorialCore n ≤ Real.log (n.factorial : ℝ) := by
  have h := Stirling.le_log_factorial_stirling (Nat.ne_zero_of_lt hn)
  have hp : 0 ≤ Real.log (2 * Real.pi) / 2 := by
    apply div_nonneg _ (by norm_num)
    exact Real.log_nonneg (by nlinarith [Real.two_le_pi])
  unfold factorialCore
  linarith

theorem log_factorial_le_core (n : ℕ) (hn : 0 < n) :
    Real.log (n.factorial : ℝ) ≤ factorialCore n + 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  change Real.log (Stirling.stirlingSeq (k+1)) ≤ Real.log (Stirling.stirlingSeq 1) at h
  have hn0 : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
    Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))),
    Real.log_exp, Real.log_sqrt (by norm_num : (0:ℝ)≤2),
    Real.log_mul (by norm_num : (2:ℝ)≠0) hn0,
    Real.log_div hn0 (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h
  unfold factorialCore
  simp only [Nat.succ_eq_add_one]
  linarith

variable {A : Type*} [Fintype A]

def countEntropy (n : ℕ) (r : A → ℝ) (k : A → ℕ) : ℝ :=
  kl (fun a => (k a : ℝ)) (fun a => (n : ℝ) * r a)

theorem countEntropy_nonneg (n : ℕ) (hn : 0 < n)
    (r : A → ℝ) (hr : IsProb r) (hrpos : ∀ a, 0 < r a)
    (k : Counts (A := A) n) : 0 ≤ countEntropy n r k.1 := by
  have hs : Supports (fun a => (k.1 a : ℝ)) (fun a => (n:ℝ)*r a) :=
    supports_of_pos _ _ (fun a => mul_pos (Nat.cast_pos.mpr hn) (hrpos a))
  have h := kl_lower_mass (fun a => (k.1 a : ℝ)) (fun a => (n:ℝ)*r a)
    (fun a => Nat.cast_nonneg _) (fun a => mul_nonneg (Nat.cast_nonneg _) (hr.1 a)) hs
  have hk : (∑ a, (k.1 a : ℝ)) = n := by exact_mod_cast k.2
  simpa only [countEntropy, hk, ← Finset.mul_sum, hr.2, mul_one, sub_self] using h

theorem cell_upper_quadratic (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    p * (Real.log p - Real.log q) ≤ (p-q) + (p-q)^2/q := by
  by_cases hp0 : p=0
  · subst p
    simp only [zero_mul, zero_sub, neg_sq]
    have he : q^2/q=q := by field_simp
    rw [he]
    linarith
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hp' hq)) hp
  rw [Real.log_div hp0 (ne_of_gt hq)] at h
  have he : p*(p/q-1) = (p-q)+(p-q)^2/q := by field_simp; ring
  rwa [he] at h

theorem countEntropy_le_chiSquare (n : ℕ) (hn : 0 < n)
    (r : A → ℝ) (hr : IsProb r) (hrpos : ∀ a, 0 < r a)
    (k : Counts (A := A) n) :
    countEntropy n r k.1 ≤ ∑ a, ((k.1 a:ℝ)-(n:ℝ)*r a)^2/((n:ℝ)*r a) := by
  have hk : (∑ a, (k.1 a : ℝ)) = n := by exact_mod_cast k.2
  calc
    _ ≤ ∑ a, (((k.1 a:ℝ)-(n:ℝ)*r a)+
        ((k.1 a:ℝ)-(n:ℝ)*r a)^2/((n:ℝ)*r a)) :=
      Finset.sum_le_sum fun a _ => cell_upper_quadratic _ _ (Nat.cast_nonneg _)
        (mul_pos (Nat.cast_pos.mpr hn) (hrpos a))
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hk,
        ← Finset.mul_sum, hr.2, mul_one, sub_self, zero_add]

def countMass {n : ℕ} (r : A → ℝ) (k : Counts (A := A) n) : ℝ :=
  (Nat.multinomial univ k.1 : ℝ) * ∏ a, r a ^ k.1 a

theorem countMass_eq_countLaw {I : Type*} [Fintype I] [DecidableEq I]
    (r : A → ℝ) (k : Counts (A := A) (Fintype.card I)) :
    countMass r k = countLaw (iid (I := I) r) k := (countLaw_iid r k).symm

theorem countMass_pos {n : ℕ} (r : A → ℝ) (hr : ∀ a, 0 < r a)
    (k : Counts (A := A) n) : 0 < countMass r k :=
  mul_pos (by exact_mod_cast Nat.multinomial_pos univ k.1)
    (Finset.prod_pos fun a _ => pow_pos (hr a) _)

theorem log_multinomial {n : ℕ} (k : Counts (A := A) n) :
    Real.log (Nat.multinomial univ k.1 : ℝ) =
      Real.log (n.factorial : ℝ) - ∑ a, Real.log ((k.1 a).factorial : ℝ) := by
  have he : (∏ a, ((k.1 a).factorial : ℝ)) * (Nat.multinomial univ k.1 : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast (Nat.multinomial_spec univ k.1).trans (congrArg Nat.factorial k.2)
  have h := congrArg Real.log he
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun a _ => by exact_mod_cast Nat.factorial_ne_zero (k.1 a)))
    (by exact_mod_cast Nat.ne_zero_of_lt (Nat.multinomial_pos univ k.1)),
    Real.log_prod (fun a _ => by exact_mod_cast Nat.factorial_ne_zero (k.1 a))] at h
  linarith

theorem log_countMass {n : ℕ} (r : A → ℝ) (hr : ∀ a, 0 < r a)
    (k : Counts (A := A) n) :
    Real.log (countMass r k) = Real.log (n.factorial : ℝ) -
      ∑ a, Real.log ((k.1 a).factorial : ℝ) + ∑ a, (k.1 a : ℝ) * Real.log (r a) := by
  rw [countMass, Real.log_mul
    (by exact_mod_cast Nat.ne_zero_of_lt (Nat.multinomial_pos univ k.1))
    (ne_of_gt (Finset.prod_pos fun a _ => pow_pos (hr a) _)),
    log_multinomial, Real.log_prod (fun a _ => pow_ne_zero _ (ne_of_gt (hr a)))]
  simp only [Real.log_pow]

theorem countEntropy_formula (n : ℕ) (hn : 0 < n)
    (r : A → ℝ) (hr : ∀ a, 0 < r a) (k : Counts (A := A) n) :
    countEntropy n r k.1 = (∑ a, (k.1 a : ℝ) * Real.log (k.1 a)) -
      (n : ℝ)*Real.log n - ∑ a, (k.1 a : ℝ)*Real.log (r a) := by
  have hk : (∑ a, (k.1 a : ℝ)) = n := by exact_mod_cast k.2
  simp only [countEntropy, kl, Real.log_mul (ne_of_gt (Nat.cast_pos.mpr hn))
    (ne_of_gt (hr _)), mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, hk]
  ring

theorem sum_factorialCore {n : ℕ} (k : Counts (A := A) n) :
    (∑ a, factorialCore (k.1 a)) =
      (∑ a, (k.1 a : ℝ)*Real.log (k.1 a)) - n + (∑ a, Real.log (k.1 a))/2 := by
  have hk : (∑ a, (k.1 a : ℝ)) = n := by exact_mod_cast k.2
  simp only [factorialCore, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, hk]

/-- A two-sided local estimate before bounding the coordinate logarithms. -/
theorem log_countMass_bounds (n : ℕ) (hn : 0 < n)
    (r : A → ℝ) (hr : ∀ a, 0 < r a) (k : Counts (A := A) n)
    (hkpos : ∀ a, 0 < k.1 a) :
    -countEntropy n r k.1 + Real.log n / 2 - (∑ a, Real.log (k.1 a))/2 - Fintype.card A
      ≤ Real.log (countMass r k) ∧
    Real.log (countMass r k) ≤
      -countEntropy n r k.1 + Real.log n / 2 - (∑ a, Real.log (k.1 a))/2 + 1 := by
  have hnlo := factorialCore_le n hn
  have hnhi := log_factorial_le_core n hn
  have hklo := Finset.sum_le_sum (s := (univ : Finset A))
    (fun a _ => factorialCore_le (k.1 a) (hkpos a))
  have hkhi := Finset.sum_le_sum (s := (univ : Finset A))
    (fun a _ => log_factorial_le_core (k.1 a) (hkpos a))
  rw [Finset.sum_add_distrib, sum_factorialCore] at hkhi
  rw [sum_factorialCore] at hklo
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hkhi
  rw [log_countMass r hr k, countEntropy_formula n hn r hr k]
  unfold factorialCore at hnlo hnhi
  constructor <;> linarith

/-- Uniform Gaussian-scale prefactor lower bound for every positive count vector. -/
theorem log_countMass_lower (n : ℕ) (hn : 0 < n)
    (r : A → ℝ) (hr : ∀ a, 0 < r a) (k : Counts (A := A) n)
    (hkpos : ∀ a, 0 < k.1 a) :
    -countEntropy n r k.1 - ((Fintype.card A : ℝ)-1)/2 * Real.log n - Fintype.card A
      ≤ Real.log (countMass r k) := by
  have hlog : (∑ a, Real.log (k.1 a)) ≤ (Fintype.card A : ℝ)*Real.log n := by
    calc
      _ ≤ ∑ _a : A, Real.log n := by
        apply Finset.sum_le_sum
        intro a _
        apply Real.log_le_log (Nat.cast_pos.mpr (hkpos a))
        exact_mod_cast ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq k.2)
      _ = _ := by simp
  have h := (log_countMass_bounds n hn r hr k hkpos).1
  nlinarith

/-- The complementary upper estimate in a fixed interior neighborhood. -/
theorem log_countMass_upper (n : ℕ) (hn : 0 < n)
    (r : A → ℝ) (hr : ∀ a, 0 < r a) (k : Counts (A := A) n)
    (η : ℝ) (hη : 0 < η) (hk : ∀ a, η*(n:ℝ) ≤ k.1 a) :
    Real.log (countMass r k) ≤ -countEntropy n r k.1 -
      ((Fintype.card A : ℝ)-1)/2 * Real.log n - (Fintype.card A : ℝ)/2*Real.log η + 1 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkpos : ∀ a, 0 < k.1 a := fun a => by
    exact_mod_cast (lt_of_lt_of_le (mul_pos hη hn') (hk a))
  have hlog : (Fintype.card A : ℝ)*(Real.log η + Real.log n) ≤
      ∑ a, Real.log (k.1 a) := by
    calc
      _ = ∑ _a : A, Real.log (η*(n:ℝ)) := by
        rw [Real.log_mul (ne_of_gt hη) (ne_of_gt hn')]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ => Real.log_le_log (mul_pos hη hn') (hk a)
  have h := (log_countMass_bounds n hn r hr k hkpos).2
  nlinarith

theorem countEntropy_le_quadratic (n : ℕ) (hn : 0 < n)
    (r : A → ℝ) (hr : IsProb r) (k : Counts (A := A) n)
    (η : ℝ) (hη : 0 < η) (hrlo : ∀ a, η ≤ r a) :
    countEntropy n r k.1 ≤
      (∑ a, ((k.1 a:ℝ)-(n:ℝ)*r a)^2)/((n:ℝ)*η) := by
  have hrpos : ∀ a, 0 < r a := fun a => hη.trans_le (hrlo a)
  apply (countEntropy_le_chiSquare n hn r hr hrpos k).trans
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun a _ => div_le_div_of_nonneg_left (sq_nonneg _)
    (mul_pos (Nat.cast_pos.mpr hn) hη)
    (mul_le_mul_of_nonneg_left (hrlo a) (Nat.cast_nonneg _))

/-- The local lower mass bound with the actual squared count deviation. -/
theorem countMass_gaussian_lower (n : ℕ) (hn : 0 < n)
    (r : A → ℝ) (hr : IsProb r) (k : Counts (A := A) n)
    (hkpos : ∀ a, 0 < k.1 a) (η : ℝ) (hη : 0 < η) (hrlo : ∀ a, η ≤ r a) :
    Real.exp (-(∑ a, ((k.1 a:ℝ)-(n:ℝ)*r a)^2)/((n:ℝ)*η) -
      ((Fintype.card A : ℝ)-1)/2*Real.log n - Fintype.card A) ≤ countMass r k := by
  have hrpos : ∀ a, 0 < r a := fun a => hη.trans_le (hrlo a)
  have hlo := log_countMass_lower n hn r hrpos k hkpos
  have hquad := countEntropy_le_quadratic n hn r hr k η hη hrlo
  calc
    _ ≤ Real.exp (Real.log (countMass r k)) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    _ = _ := Real.exp_log (countMass_pos r hrpos k)

/-- Uniform upper prefactor on an interior set of empirical distributions. -/
theorem log_countMass_upper_prefactor (n : ℕ) (hn : 0 < n)
    (r : A → ℝ) (hr : IsProb r) (hrpos : ∀ a, 0 < r a)
    (k : Counts (A := A) n) (η : ℝ) (hη : 0 < η)
    (hk : ∀ a, η*(n:ℝ) ≤ k.1 a) :
    Real.log (countMass r k) ≤ -((Fintype.card A : ℝ)-1)/2*Real.log n -
      (Fintype.card A : ℝ)/2*Real.log η + 1 := by
  have h := log_countMass_upper n hn r hrpos k η hη hk
  have he := countEntropy_nonneg n hn r hr hrpos k
  linarith

end Extensions.RepetitionCountStirling
