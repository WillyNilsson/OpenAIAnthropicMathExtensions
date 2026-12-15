import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
An independently written downstream bridge from an explicit abc inequality.
The upstream abc theorem is an explicit hypothesis, not an axiom or an import.
This file contains no source copied from the Alpoge proof archive.

The implication abc => Fermat-Catalan finiteness is classical (Darmon-Granville).
Our purpose is to extract and verify a concrete bound from the published constant.
-/

namespace AlpogeResearch

open scoped BigOperators

def radical (a : ℕ) : ℕ := ∏ p ∈ a.primeFactors, p

def binaryTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ binaryTower k x

def ExplicitABC : Prop := ∀ (n a b c : ℕ),
  0 < a → 0 < b → a.Coprime b → a + b = c →
  (c : ℝ) ≤ (binaryTower 3 (12 * n + 90) : ℝ) *
    (radical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))

/-- The largest reciprocal sum strictly below one is attained at (2,3,7). -/
theorem reciprocal_gap_ordered {p q r : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q)
    (hqr : q ≤ r)
    (h : (1 : ℝ) / p + 1 / q + 1 / r < 1) :
    (1 : ℝ) / p + 1 / q + 1 / r ≤ 41 / 42 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rcases (show p = 2 ∨ p = 3 ∨ 4 ≤ p by omega) with hp2 | hp3 | hp4
  · subst p
    rcases (show q = 2 ∨ q = 3 ∨ q = 4 ∨ 5 ≤ q by omega) with hq2 | hq3 | hq4 | hq5
    · subst q
      have hpos : (0 : ℝ) < 1 / r := one_div_pos.mpr hr0
      norm_num at h
      linarith
    · subst q
      have hr7 : 7 ≤ r := by
        by_contra hn
        have hr6 : r ≤ 6 := by omega
        have hlow : (1 : ℝ) / 6 ≤ 1 / r :=
          one_div_le_one_div_of_le hr0 (by exact_mod_cast hr6)
        norm_num at h hlow
        linarith
      have hhigh : (1 : ℝ) / r ≤ 1 / 7 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr7)
      norm_num at hhigh ⊢
      linarith
    · subst q
      have hr5 : 5 ≤ r := by
        by_contra hn
        have hr4 : r = 4 := by omega
        subst r
        norm_num at h
      have hhigh : (1 : ℝ) / r ≤ 1 / 5 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr5)
      norm_num at hhigh ⊢
      linarith
    · have hqhigh : (1 : ℝ) / q ≤ 1 / 5 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq5)
      have hrhigh : (1 : ℝ) / r ≤ 1 / 5 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans hq5 hqr))
      norm_num at hqhigh hrhigh ⊢
      linarith
  · subst p
    have hr4 : 4 ≤ r := by
      by_contra hn
      have hr3 : r = 3 := by omega
      have hq3 : q = 3 := by omega
      subst r
      subst q
      norm_num at h
    have hqhigh : (1 : ℝ) / q ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hpq)
    have hrhigh : (1 : ℝ) / r ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr4)
    norm_num at hqhigh hrhigh ⊢
    linarith
  · have hphigh : (1 : ℝ) / p ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp4)
    have hqhigh : (1 : ℝ) / q ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans hp4 hpq))
    have hrhigh : (1 : ℝ) / r ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans (le_trans hp4 hpq) hqr))
    linarith

theorem reciprocal_gap {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h : (1 : ℝ) / p + 1 / q + 1 / r < 1) :
    (1 : ℝ) / p + 1 / q + 1 / r ≤ 41 / 42 := by
  rcases le_total p q with hpq | hqp
  · rcases le_total q r with hqr | hrq
    · exact reciprocal_gap_ordered hp hpq hqr h
    · rcases le_total p r with hpr | hrp
      · have := reciprocal_gap_ordered hp hpr hrq (by linarith : (1 : ℝ) / p + 1 / r + 1 / q < 1)
        linarith
      · have := reciprocal_gap_ordered hr hrp hpq (by linarith : (1 : ℝ) / r + 1 / p + 1 / q < 1)
        linarith
  · rcases le_total p r with hpr | hrp
    · have := reciprocal_gap_ordered hq hqp hpr (by linarith : (1 : ℝ) / q + 1 / p + 1 / r < 1)
      linarith
    · rcases le_total q r with hqr | hrq
      · have := reciprocal_gap_ordered hq hqr hrp (by linarith : (1 : ℝ) / q + 1 / r + 1 / p < 1)
        linarith
      · have := reciprocal_gap_ordered hr hrq hqp (by linarith : (1 : ℝ) / r + 1 / q + 1 / p < 1)
        linarith

theorem power_gap_bound {C K s : ℝ} (hC : 0 < C) (hs : s < 1)
    (h : C ≤ K * C ^ s) : C ≤ K ^ (1 / (1 - s)) := by
  have hbase : C ^ (1 - s) ≤ K := by
    rw [Real.rpow_sub hC, Real.rpow_one]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hC s)).mpr h
  have hexp : 0 ≤ 1 / (1 - s) := by positivity
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hC.le (1 - s)) hbase hexp
  rw [← Real.rpow_mul hC.le, mul_one_div_cancel (by linarith : 1 - s ≠ 0), Real.rpow_one] at hpow
  exact hpow

theorem root_bound {x C : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp : 0 < p)
    (h : x ^ p ≤ C) : x ≤ C ^ (1 / (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hpow := Real.rpow_le_rpow (pow_nonneg hx p) h (by positivity : 0 ≤ 1 / (p : ℝ))
  rw [← Real.rpow_natCast_mul hx, mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
  exact hpow

theorem radical_power_product {x y z p q r : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    radical (x ^ p * y ^ q * z ^ r) ≤ x * y * z := by
  have hfac : (x ^ p * y ^ q * z ^ r).primeFactors = (x * y * z).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_pow x hp.ne', Nat.primeFactors_pow y hq.ne', Nat.primeFactors_pow z hr.ne',
      Nat.primeFactors_mul (by positivity) hz.ne', Nat.primeFactors_mul hx.ne' hy.ne']
  unfold radical
  rw [hfac]
  exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)

/-- Every primitive hyperbolic perfect-power value triple is explicitly bounded.
The bound is numerical but far too large for exhaustive computation. -/
theorem effective_fermat_catalan (hABC : ExplicitABC)
    {x y z p q r : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hcop : x.Coprime y) (heq : x ^ p + y ^ q = z ^ r)
    (hs : (1 : ℝ) / p + 1 / q + 1 / r < 1) :
    ((z ^ r : ℕ) : ℝ) ≤ (binaryTower 3 582 : ℝ) ^ (1764 : ℕ) := by
  let C : ℝ := ((z ^ r : ℕ) : ℝ)
  let K : ℝ := (binaryTower 3 582 : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : 1 ≤ C := by
    dsimp [C]
    exact_mod_cast (show 1 ≤ z ^ r from Nat.succ_le_of_lt (pow_pos hz r))
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hxC : (x : ℝ) ^ p ≤ C := by
    dsimp [C]
    exact_mod_cast (show x ^ p ≤ z ^ r by omega)
  have hyC : (y : ℝ) ^ q ≤ C := by
    dsimp [C]
    exact_mod_cast (show y ^ q ≤ z ^ r by omega)
  have hzC : (z : ℝ) ^ r ≤ C := by simp [C]
  have hxb := root_bound (by positivity) (by omega : 0 < p) hxC
  have hyb := root_bound (by positivity) (by omega : 0 < q) hyC
  have hzb := root_bound (by positivity) (by omega : 0 < r) hzC
  have hxyz : (x : ℝ) * y * z ≤ C ^ ((1 : ℝ) / p + 1 / q + 1 / r) := by
    rw [Real.rpow_add hC, Real.rpow_add hC]
    exact mul_le_mul (mul_le_mul hxb hyb (by positivity) (Real.rpow_nonneg hC.le _))
      hzb (by positivity) (mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg hC.le _))
  have hrad : (radical (x ^ p * y ^ q * z ^ r) : ℝ) ≤ C ^ ((1 : ℝ) / p + 1 / q + 1 / r) := by
    have hnat := radical_power_product hx hy hz (by omega : 0 < p) (by omega : 0 < q) (by omega : 0 < r)
    have hcast : (radical (x ^ p * y ^ q * z ^ r) : ℝ) ≤ (x : ℝ) * y * z := by exact_mod_cast hnat
    exact hcast.trans hxyz
  have habc := hABC 41 (x ^ p) (y ^ q) (z ^ r) (by positivity) (by positivity)
    (hcop.pow_left p |>.pow_right q) heq
  have hnum : 12 * 41 + 90 = (582 : ℕ) := by norm_num
  rw [hnum] at habc
  have heps : 1 + 1 / ((41 : ℕ) + 1 : ℝ) = (43 : ℝ) / 42 := by norm_num
  rw [heps] at habc
  change C ≤ K * (radical (x ^ p * y ^ q * z ^ r) : ℝ) ^ ((43 : ℝ) / 42) at habc
  have hbound : C ≤ K * C ^ ((1763 : ℝ) / 1764) := by
    have hpwr := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad (by norm_num : (0 : ℝ) ≤ 43 / 42)
    rw [← Real.rpow_mul hC.le] at hpwr
    have hsig := reciprocal_gap hp hq hr hs
    have hfinal : ((1 : ℝ) / p + 1 / q + 1 / r) * (43 / 42) ≤ (1763 : ℝ) / 1764 := by linarith
    exact habc.trans (mul_le_mul_of_nonneg_left
      (hpwr.trans (Real.rpow_le_rpow_of_exponent_le hC1 hfinal)) hK)
  have hresult := power_gap_bound hC (by norm_num : (1763 : ℝ) / 1764 < 1) hbound
  have he : 1 / (1 - (1763 : ℝ) / 1764) = (1764 : ℕ) := by norm_num
  rw [he, Real.rpow_natCast] at hresult
  exact hresult

def FermatCatalanValues : Set (ℕ × ℕ × ℕ) :=
  {v | ∃ x y z p q r : ℕ, v = (x ^ p, y ^ q, z ^ r) ∧
    0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ r ∧
    x.Coprime y ∧ x ^ p + y ^ q = z ^ r ∧
    (1 : ℝ) / p + 1 / q + 1 / r < 1}

/-- Finiteness is by the three power values, so the base 1 creates no exception. -/
theorem fermat_catalan_values_finite (hABC : ExplicitABC) : FermatCatalanValues.Finite := by
  let B : ℕ := binaryTower 3 582 ^ 1764
  refine ((Set.finite_Iic B).prod ((Set.finite_Iic B).prod (Set.finite_Iic B))).subset ?_
  rintro v ⟨x, y, z, p, q, r, rfl, hx, hy, hz, hp, hq, hr, hcop, heq, hs⟩
  have hC : z ^ r ≤ B := by
    have hreal := effective_fermat_catalan hABC hx hy hz hp hq hr hcop heq hs
    exact_mod_cast hreal
  have hxB : x ^ p ≤ B := (show x ^ p ≤ z ^ r by omega).trans hC
  have hyB : y ^ q ≤ B := (show y ^ q ≤ z ^ r by omega).trans hC
  exact ⟨hxB, hyB, hC⟩

/-- Algebraic extraction from the stronger auxiliary logarithmic abc bound.
Here H represents log(c), R represents log(rad(abc)), and L is the triple
base-two logarithm of c.  This lemma isolates the exact continuous threshold. -/
theorem continuous_threshold {H R L sigma : ℝ} (hH : 0 < H) (hL : 78 < L)
    (hs : sigma < 1) (hR : R ≤ sigma * H)
    (haux : H - R ≤ 12 * H / (L - 78)) :
    L ≤ 78 + 12 / (1 - sigma) := by
  have hden : 0 < L - 78 := by linarith
  have h1 : (H - R) * (L - 78) ≤ 12 * H := (le_div_iff₀ hden).mp haux
  have h2 : (1 - sigma) * H ≤ H - R := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 hden.le
  have h4 : H * ((1 - sigma) * (L - 78)) ≤ H * 12 := by nlinarith
  have h5 : (1 - sigma) * (L - 78) ≤ 12 := (mul_le_mul_iff_right₀ hH).mp h4
  have h6 : L - 78 ≤ 12 / (1 - sigma) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 - sigma)).mpr
    nlinarith
  linarith

theorem uniform_continuous_threshold {H R L : ℝ} (hH : 0 < H)
    (hR : R ≤ (41 / 42) * H)
    (haux : 78 < L → H - R ≤ 12 * H / (L - 78)) : L ≤ 582 := by
  by_cases hL : 78 < L
  · have := continuous_threshold hH hL (by norm_num : (41 : ℝ) / 42 < 1) hR (haux hL)
    norm_num at this
    linarith
  · linarith

#print axioms reciprocal_gap
#print axioms effective_fermat_catalan
#print axioms fermat_catalan_values_finite
#print axioms uniform_continuous_threshold

end AlpogeResearch
