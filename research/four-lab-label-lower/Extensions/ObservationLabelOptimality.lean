import Extensions.ObservationLabelLowerBound
import Extensions.ObservationFourLabPolynomial

/-!
# Attained minima and matching uniform label-count bounds

The two finite minimization problems, with and without a nonzero next
moment, have the same uniform cubic order. The upper construction and
universal lower bound are both derived. Quantum dimension optimality beyond
this complementary-label class is not asserted.
-/

namespace Extensions.ObservationLabelOptimality

open scoped Classical
open ObservationRealLabelConditions ObservationLabelAdmissible ObservationLabelLowerBound
open ObservationCodedOperators ObservationCodeExistence ObservationRealLabelQuantum
open ObservationFourLabConverse ObservationFourLabPolynomial

theorem exists_minimum_count_bounds (k : ℕ) (δ : ℝ)
    (hk : 3 ≤ k) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) :
    ∃ ℓ : ℕ, FeasibleCount k δ ℓ ∧
      (∀ m : ℕ, FeasibleCount k δ m → ℓ ≤ m) ∧
      (k : ℝ)^3 / (2048 * δ^2) ≤ (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ 131072 * (k : ℝ)^3 / δ^2 := by
  obtain ⟨ℓ, hℓ, hmin⟩ := exists_minimum_count k δ hk hδ hδmax
  obtain ⟨m, hm, hupper⟩ := exists_exact_count_upper k δ hk hδ hδmax
  refine ⟨ℓ, hℓ, hmin, feasible_count_lower hk hδ hδmax hℓ, ?_⟩
  have hle : (ℓ : ℝ) ≤ m := by exact_mod_cast hmin m hm.feasible
  exact hle.trans hupper

theorem exists_exact_minimum_count_bounds (k : ℕ) (δ : ℝ)
    (hk : 3 ≤ k) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) :
    ∃ ℓ : ℕ, ExactFeasibleCount k δ ℓ ∧
      (∀ m : ℕ, ExactFeasibleCount k δ m → ℓ ≤ m) ∧
      (k : ℝ)^3 / (2048 * δ^2) ≤ (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ 131072 * (k : ℝ)^3 / δ^2 := by
  obtain ⟨ℓ, hℓ, hmin⟩ := exists_exact_minimum_count k δ hk hδ hδmax
  obtain ⟨m, hm, hupper⟩ := exists_exact_count_upper k δ hk hδ hδmax
  refine ⟨ℓ, hℓ, hmin, feasible_count_lower hk hδ hδmax hℓ.feasible, ?_⟩
  have hle : (ℓ : ℝ) ≤ m := by exact_mod_cast hmin m hm
  exact hle.trans hupper

/-- At the operational parameter delta=d^-2 the necessary label count is
cubic in k and quartic in the terminal Hilbert-space dimension. -/
theorem operational_label_count_lower {L : Type} [Fintype L]
    {k : ℕ} {d : ℝ} {p : L → ℝ} {c : L → Bool}
    (hk : 3 ≤ k) (hd : 2 ≤ d) (hfamily : MomentFamily k (1 / d^2) p c) :
    (k : ℝ)^3 * d^4 / 2048 ≤ (Fintype.card L : ℝ) := by
  have hd0 : 0 < d := by linarith
  have hδ : 0 < 1 / d^2 := by positivity
  have hδmax : 1 / d^2 ≤ 1 / 4 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith
  have heq : (k : ℝ)^3 / (2048 * (1 / d^2)^2) = (k : ℝ)^3 * d^4 / 2048 := by
    field_simp [hd0.ne']
  rw [← heq]
  exact label_count_lower_bound hk hδ hδmax hfamily

/-- This lower dimension applies to the actual complementary-label register.
It is a consequence of its moment conditions, not a bound for unrestricted
quantum constructions. -/
theorem helper_dimension_lower_bound {I J L : Type}
    [Fintype I] [Fintype J] [Fintype L]
    {k : ℕ} {p : L → ℝ} {c : L → Bool}
    (hk : 3 ≤ k) (hd : 2 ≤ (Fintype.card (Bits I) : ℝ))
    (hJ : Fintype.card J = 4 * Fintype.card I)
    (hfamily : MomentFamily k (1 / (Fintype.card (Bits I) : ℝ)^2) p c) :
    (k : ℝ)^3 * (Fintype.card (Bits I) : ℝ)^12 / 2048 ≤
      (Fintype.card (L × Helper J) : ℝ) := by
  have hlower := operational_label_count_lower hk hd hfamily
  have hmul := mul_le_mul_of_nonneg_right hlower
    (pow_nonneg (Nat.cast_nonneg (Fintype.card (Bits I))) 8)
  rw [real_helperC_dimension (I := I) hJ, Nat.cast_mul, Nat.cast_pow]
  calc
    _ = ((k : ℝ)^3 * (Fintype.card (Bits I) : ℝ)^4 / 2048) *
        (Fintype.card (Bits I) : ℝ)^8 := by ring
    _ ≤ _ := hmul

/-- The same actual four-laboratory family has the full previously verified
quantum certificate and matching lower label/helper-size orders. All code,
label, moment and size witnesses are selected inside this endpoint. -/
theorem exists_fourLab_with_matching_label_bounds (n k : ℕ)
    (hn : 1 ≤ n) (hk : 3 ≤ k) :
    ∃ ℓ : ℕ, ∃ H : Code n, ∃ p : Fin ℓ → ℝ, ∃ c : Fin ℓ → Bool,
      OptimizedFourLabCertificate n k H p c ∧
      (k : ℝ)^3 * ((2 : ℝ)^n)^4 / 2048 ≤ (ℓ : ℝ) ∧
      (k : ℝ)^3 * ((2 : ℝ)^n)^12 / 2048 ≤
        (Fintype.card (Fin ℓ × Helper (Fin (4 * n))) : ℝ) := by
  obtain ⟨ℓ, H, p, c, hc⟩ := exists_fourLab_polynomial_separation n k hn hk
  have hd : (2 : ℝ) ≤ 2 ^ n := by
    have hpow : 2 ≤ 2 ^ n := by
      calc
        2 = 2 ^ (1 : ℕ) := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast hpow
  have hfamily : MomentFamily k (1 / ((2 : ℝ)^n)^2) p c := by
    simpa only [Bits, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_pow, Nat.cast_ofNat] using momentFamily_of_labelConditions hc.labelConditions
  refine ⟨ℓ, H, p, c, hc, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using operational_label_count_lower hk hd hfamily
  · have hhelp := helper_dimension_lower_bound (I := Fin n) (J := Fin (4 * n))
      (L := Fin ℓ) (p := p) (c := c) hk
      (by simpa only [Bits, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        Nat.cast_pow, Nat.cast_ofNat] using hd)
      (by simp only [Fintype.card_fin])
      (by simpa only [Bits, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        Nat.cast_pow, Nat.cast_ofNat] using hfamily)
    simpa only [Bits, Helper, LocalHelper, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_pow, Nat.cast_ofNat] using hhelp

end Extensions.ObservationLabelOptimality
