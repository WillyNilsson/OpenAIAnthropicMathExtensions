import Extensions.ObservationLabelLowerAlgebra
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The actual finite polynomial witness for the label lower bound

The heavy negative labels determine a squared vanishing polynomial. Together
with an interval cutoff this yields the full moment/Cauchy--Schwarz lower
bound. The cutoff parameter in the intermediate theorem is discharged by the
explicit Chebyshev construction in the final existence/optimality module.
-/

noncomputable section
open scoped BigOperators
open Finset Polynomial

namespace Extensions.ObservationLabelLowerWitness

open ObservationRealLabelConditions ObservationLabelLowerAlgebra

variable {L : Type} [Fintype L]

def heavyLabels (p : L → ℝ) (c : L → Bool) (a : ℝ) : Finset L :=
  (negativeLabels c).filter (fun l => a < p l)

def vanisher (p : L → ℝ) (c : L → Bool) (a : ℝ) : Polynomial ℝ :=
  ∏ l ∈ heavyLabels p c a, (1 - C (p l)⁻¹ * X) ^ 2

theorem mem_heavyLabels (p : L → ℝ) (c : L → Bool) (a : ℝ) (l : L) :
    l ∈ heavyLabels p c a ↔ c l = false ∧ a < p l := by
  simp [heavyLabels, mem_negativeLabels]

theorem linear_natDegree_le (r : ℝ) : (1 - C r * X).natDegree ≤ 1 := by
  apply (Polynomial.natDegree_sub_le (1 : Polynomial ℝ) (C r * X)).trans
  apply max_le
  · simp
  · simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le r 1

theorem vanisher_natDegree_le (p : L → ℝ) (c : L → Bool) (a : ℝ) :
    (vanisher p c a).natDegree ≤ 2 * (heavyLabels p c a).card := by
  calc
    _ ≤ ∑ l ∈ heavyLabels p c a, ((1 - C (p l)⁻¹ * X) ^ 2).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _l ∈ heavyLabels p c a, 2 := by
      apply Finset.sum_le_sum
      intro l _
      simpa using Polynomial.natDegree_pow_le_of_le 2 (linear_natDegree_le (p l)⁻¹)
    _ = _ := by simp [Nat.mul_comm]

theorem vanisher_eval (p : L → ℝ) (c : L → Bool) (a x : ℝ) :
    (vanisher p c a).eval x = ∏ l ∈ heavyLabels p c a, (1 - (p l)⁻¹ * x) ^ 2 := by
  simp [vanisher, Polynomial.eval_prod]

theorem vanisher_eval_zero (p : L → ℝ) (c : L → Bool) (a : ℝ) :
    (vanisher p c a).eval 0 = 1 := by
  simp [vanisher_eval]

theorem vanisher_eval_nonneg (p : L → ℝ) (c : L → Bool) (a x : ℝ) :
    0 ≤ (vanisher p c a).eval x := by
  rw [vanisher_eval]
  exact Finset.prod_nonneg (fun _ _ => sq_nonneg _)

theorem vanisher_eval_le_one (p : L → ℝ) (c : L → Bool)
    {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a) :
    (vanisher p c a).eval x ≤ 1 := by
  rw [vanisher_eval]
  apply Finset.prod_le_one (fun _ _ => sq_nonneg _)
  intro l hl
  have hlp := (mem_heavyLabels p c a l).mp hl
  have hp0 : 0 < p l := lt_trans ha hlp.2
  have hratio0 : 0 ≤ (p l)⁻¹ * x := mul_nonneg (inv_nonneg.mpr hp0.le) hx
  have hratio1 : (p l)⁻¹ * x ≤ 1 := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_one hp0).mpr (hxa.trans hlp.2.le)
  nlinarith

theorem vanisher_eval_heavy (p : L → ℝ) (c : L → Bool)
    {a : ℝ} (ha : 0 < a) {l : L} (hl : l ∈ heavyLabels p c a) :
    (vanisher p c a).eval (p l) = 0 := by
  rw [vanisher_eval]
  apply Finset.prod_eq_zero hl
  have hp0 : p l ≠ 0 := (lt_trans ha ((mem_heavyLabels p c a l).mp hl).2).ne'
  simp [hp0]

theorem heavy_card_le (p : L → ℝ) (c : L → Bool)
    (hp : ∀ l, 0 ≤ p l) {h : ℕ} (hh : 1 ≤ h) (hb : 0 < falseMass p c) :
    (heavyLabels p c (falseMass p c / h)).card ≤ h := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hsum : ((heavyLabels p c (falseMass p c / h)).card : ℝ) *
      (falseMass p c / h) ≤ falseMass p c := by
    calc
      _ = ∑ _l ∈ heavyLabels p c (falseMass p c / h), falseMass p c / h := by simp
      _ ≤ ∑ l ∈ heavyLabels p c (falseMass p c / h), p l := by
        apply Finset.sum_le_sum
        intro l hl
        exact ((mem_heavyLabels p c (falseMass p c / h) l).mp hl).2.le
      _ ≤ ∑ l ∈ negativeLabels c, p l := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro l _ _
        exact hp l
      _ = falseMass p c := (falseMass_eq_sum p c).symm
  have hmul : ((heavyLabels p c (falseMass p c / h)).card : ℝ) * falseMass p c ≤
      falseMass p c * h := by
    apply (div_le_iff₀ hh0).mp
    simpa [mul_div_assoc] using hsum
  have hreal : ((heavyLabels p c (falseMass p c / h)).card : ℝ) ≤ h := by
    nlinarith
  exact_mod_cast hreal

/-- The complete finite witness argument. The only intermediate analytic input
is the displayed cutoff contract; the actual Chebyshev polynomial supplies it
in the unconditional endpoint. Neither Q nor its heavy-root bound is assumed. -/
theorem lower_bound_of_cutoff {k h : ℕ} (p : L → ℝ) (c : L → Bool)
    (hp : ∀ l, 0 ≤ p l) (htotal : ∑ l, p l = 1)
    (hmom : ∀ j, 2 ≤ j → j ≤ k → signedMoment p c j = 0)
    (hh : 1 ≤ h) (hhk : 4 * h ≤ k) (hbmax : falseMass p c ≤ 1 / 4)
    (V : Polynomial ℝ) (hVzero : V.eval 0 = 1) (hVdegree : V.natDegree ≤ h - 1)
    (hVnonneg : ∀ x : ℝ, 0 ≤ x → x ≤ falseMass p c / h → 0 ≤ V.eval x)
    (hVle : ∀ x : ℝ, 0 ≤ x → x ≤ falseMass p c / h → V.eval x ≤ 1)
    (hVcut : ∀ x : ℝ, 0 ≤ x → x ≤ falseMass p c / h →
      x * (V.eval x) ^ 2 ≤ (falseMass p c / h) / (h : ℝ) ^ 2) :
    (1 - 2 * falseMass p c) ^ 2 ≤
      (Fintype.card L : ℝ) * falseMass p c ^ 2 / (h : ℝ) ^ 3 := by
  let b := falseMass p c
  let a := b / (h : ℝ)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hb : 0 < b := falseMass_pos p c hp htotal (hmom 2 le_rfl (by omega))
  have ha : 0 < a := div_pos hb hh0
  let Q := vanisher p c a
  let W := Q * V ^ 2
  let J := (1 - C a⁻¹ * X) * W
  let small := (positiveLabels c).filter (fun l => p l ≤ a)
  have hQdegree : Q.natDegree ≤ 2 * h := by
    exact (vanisher_natDegree_le p c a).trans
      (Nat.mul_le_mul_left 2 (heavy_card_le p c hp hh hb))
  have hVsqdegree : (V ^ 2).natDegree ≤ 2 * (h - 1) :=
    Polynomial.natDegree_pow_le_of_le 2 hVdegree
  have hWdegree : W.natDegree ≤ 2 * h + 2 * (h - 1) :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hQdegree hVsqdegree)
  have hJdegree : J.natDegree + 1 ≤ k := by
    have hlinear := linear_natDegree_le a⁻¹
    have hprod : J.natDegree ≤ (1 - C a⁻¹ * X).natDegree + W.natDegree :=
      Polynomial.natDegree_mul_le
    omega
  have hKdegree : (X ^ 2 * W).natDegree ≤ k := by
    have hx : (X ^ 2 : Polynomial ℝ).natDegree = 2 := by simp
    have hprod : (X ^ 2 * W).natDegree ≤ (X ^ 2 : Polynomial ℝ).natDegree + W.natDegree :=
      Polynomial.natDegree_mul_le
    omega
  have hQnonneg : ∀ x : ℝ, 0 ≤ Q.eval x := fun x => vanisher_eval_nonneg p c a x
  have hQle : ∀ x : ℝ, 0 ≤ x → x ≤ a → Q.eval x ≤ 1 :=
    fun _ hx hxa => vanisher_eval_le_one p c ha hx hxa
  have hQheavy : ∀ l, c l = false → a < p l → Q.eval (p l) = 0 := by
    intro l hl hla
    exact vanisher_eval_heavy p c ha ((mem_heavyLabels p c a l).mpr ⟨hl, hla⟩)
  have hWeval : ∀ x : ℝ, W.eval x = Q.eval x * (V.eval x) ^ 2 := by
    intro x
    simp only [W, Polynomial.eval_mul, Polynomial.eval_pow]
  have hJeval : ∀ x : ℝ, J.eval x = (1 - x / a) * W.eval x := by
    intro x
    simp only [J, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, div_eq_mul_inv]
    ring
  have hWnonneg : ∀ x : ℝ, 0 ≤ W.eval x := by
    intro x
    rw [hWeval]
    exact mul_nonneg (hQnonneg x) (sq_nonneg _)
  have hWle : ∀ x : ℝ, 0 ≤ x → x ≤ a → W.eval x ≤ 1 := by
    intro x hx hxa
    have hV0 := hVnonneg x hx hxa
    have hV1 := hVle x hx hxa
    have hVsq : (V.eval x) ^ 2 ≤ 1 := by nlinarith
    rw [hWeval]
    calc
      _ ≤ (1 : ℝ) * 1 := mul_le_mul (hQle x hx hxa) hVsq (sq_nonneg _) zero_le_one
      _ = 1 := by ring
  have hJnonneg : ∀ x : ℝ, 0 ≤ x → x ≤ a → 0 ≤ J.eval x := by
    intro x _ hxa
    rw [hJeval]
    exact mul_nonneg (sub_nonneg.mpr ((div_le_one ha).mpr hxa)) (hWnonneg x)
  have hJnonpos : ∀ x : ℝ, a ≤ x → J.eval x ≤ 0 := by
    intro x hax
    rw [hJeval]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((one_le_div ha).mpr hax)) (hWnonneg x)
  have hJsq : ∀ x : ℝ, 0 ≤ x → x ≤ a → (J.eval x) ^ 2 ≤ W.eval x := by
    intro x hx hxa
    have hJ0 := hJnonneg x hx hxa
    have hJW : J.eval x ≤ W.eval x := by
      rw [hJeval]
      have hu : 1 - x / a ≤ 1 := sub_le_self _ (div_nonneg hx ha.le)
      simpa using mul_le_mul_of_nonneg_right hu (hWnonneg x)
    have hJ1 : J.eval x ≤ 1 := hJW.trans (hWle x hx hxa)
    nlinarith
  have hWcut : ∀ x : ℝ, 0 ≤ x → x ≤ a → x * W.eval x ≤ a / (h : ℝ) ^ 2 := by
    intro x hx hxa
    calc
      _ = Q.eval x * (x * (V.eval x) ^ 2) := by rw [hWeval]; ring
      _ ≤ 1 * (x * (V.eval x) ^ 2) :=
        mul_le_mul_of_nonneg_right (hQle x hx hxa) (mul_nonneg hx (sq_nonneg _))
      _ ≤ a / (h : ℝ) ^ 2 := by simpa using hVcut x hx hxa
  have hJzero : J.eval 0 = 1 := by
    simp [J, W, Q, vanisher_eval_zero, hVzero]
  have hmass := polynomial_mass_identity p c htotal hmom J hJdegree hJzero
  have hneg : 0 ≤ ∑ l ∈ negativeLabels c, p l * J.eval (p l) := by
    apply Finset.sum_nonneg
    intro l hl
    by_cases hla : p l ≤ a
    · exact mul_nonneg (hp l) (hJnonneg (p l) (hp l) hla)
    · have hq := hQheavy l ((mem_negativeLabels c l).mp hl) (lt_of_not_ge hla)
      simp [hJeval, hWeval, hq]
  have hrestrict : (∑ l ∈ positiveLabels c, p l * J.eval (p l)) ≤
      ∑ l ∈ small, p l * J.eval (p l) := by
    dsimp only [small]
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro l _
    by_cases hla : p l ≤ a
    · simp [hla]
    · simp only [hla, if_false]
      exact mul_nonpos_of_nonneg_of_nonpos (hp l) (hJnonpos (p l) (le_of_not_ge hla))
  have hgap : 1 - 2 * b ≤ ∑ l ∈ small, p l * J.eval (p l) := by
    dsimp [b]
    linarith
  have hgap0 : 0 ≤ 1 - 2 * b := by dsimp [b]; linarith
  have hsum0 : 0 ≤ ∑ l ∈ small, p l * J.eval (p l) := hgap0.trans hgap
  have hgap_sq : (1 - 2 * b) ^ 2 ≤ (∑ l ∈ small, p l * J.eval (p l)) ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hgap) (add_nonneg hsum0 hgap0)
    nlinarith
  have hCS : (∑ l ∈ small, p l * J.eval (p l)) ^ 2 ≤
      (small.card : ℝ) * ∑ l ∈ small, p l ^ 2 * W.eval (p l) := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul small
      (r := fun l => p l * J.eval (p l)) (f := fun _ => (1 : ℝ))
      (g := fun l => p l ^ 2 * W.eval (p l))
      (fun _ _ => zero_le_one)
      (fun l _ => mul_nonneg (sq_nonneg _) (hWnonneg (p l))) (fun l hl => ?_)
    · simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h
    · have hla : p l ≤ a := (Finset.mem_filter.mp hl).2
      calc
        _ = p l ^ 2 * (J.eval (p l)) ^ 2 := by ring
        _ ≤ p l ^ 2 * W.eval (p l) :=
          mul_le_mul_of_nonneg_left (hJsq (p l) (hp l) hla) (sq_nonneg _)
        _ = _ := by ring
  have hKzero : (X ^ 2 * W).coeff 0 = 0 := by simp
  have hKone : (X ^ 2 * W).coeff 1 = 0 := by
    simp [sq, mul_assoc, Polynomial.coeff_X_mul]
  have hmatch : (∑ l ∈ positiveLabels c, p l ^ 2 * W.eval (p l)) =
      ∑ l ∈ negativeLabels c, p l ^ 2 * W.eval (p l) := by
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using
      polynomial_moment_eq p c hmom (X ^ 2 * W) hKdegree hKzero hKone
  have hsmall : (∑ l ∈ small, p l ^ 2 * W.eval (p l)) ≤
      ∑ l ∈ positiveLabels c, p l ^ 2 * W.eval (p l) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro l _ _
    exact mul_nonneg (sq_nonneg _) (hWnonneg (p l))
  have hnegative : (∑ l ∈ negativeLabels c, p l ^ 2 * W.eval (p l)) ≤
      b * (a / (h : ℝ) ^ 2) := by
    calc
      _ ≤ ∑ l ∈ negativeLabels c, p l * (a / (h : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro l hl
        by_cases hla : p l ≤ a
        · calc
            _ = p l * (p l * W.eval (p l)) := by ring
            _ ≤ p l * (a / (h : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (hWcut (p l) (hp l) hla) (hp l)
        · have hq := hQheavy l ((mem_negativeLabels c l).mp hl) (lt_of_not_ge hla)
          rw [hWeval, hq, zero_mul, mul_zero]
          exact mul_nonneg (hp l) (div_nonneg ha.le (sq_nonneg _))
      _ = b * (a / (h : ℝ) ^ 2) := by rw [← Finset.sum_mul, ← falseMass_eq_sum p c]
  have hsmall0 : 0 ≤ ∑ l ∈ small, p l ^ 2 * W.eval (p l) :=
    Finset.sum_nonneg (fun l _ => mul_nonneg (sq_nonneg _) (hWnonneg (p l)))
  have hcard : (small.card : ℝ) ≤ (Fintype.card L : ℝ) := by
    exact_mod_cast Finset.card_le_univ small
  have hnormal : b * (a / (h : ℝ) ^ 2) = b ^ 2 / (h : ℝ) ^ 3 := by
    dsimp [a]
    field_simp [hh0.ne']
  change (1 - 2 * b) ^ 2 ≤ (Fintype.card L : ℝ) * b ^ 2 / (h : ℝ) ^ 3
  calc
    _ ≤ (∑ l ∈ small, p l * J.eval (p l)) ^ 2 := hgap_sq
    _ ≤ (small.card : ℝ) * ∑ l ∈ small, p l ^ 2 * W.eval (p l) := hCS
    _ ≤ (Fintype.card L : ℝ) * ∑ l ∈ small, p l ^ 2 * W.eval (p l) :=
      mul_le_mul_of_nonneg_right hcard hsmall0
    _ ≤ (Fintype.card L : ℝ) * ∑ l ∈ positiveLabels c, p l ^ 2 * W.eval (p l) :=
      mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)
    _ = (Fintype.card L : ℝ) * ∑ l ∈ negativeLabels c, p l ^ 2 * W.eval (p l) := by
      rw [hmatch]
    _ ≤ (Fintype.card L : ℝ) * (b * (a / (h : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hnegative (Nat.cast_nonneg _)
    _ = _ := by rw [hnormal]; ring

end Extensions.ObservationLabelLowerWitness
