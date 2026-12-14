import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite dual certificates for noisy Bell-pair formation

This module proves the finite real inequality used by the rational certificates
in `coin.py`. It is independent of every asymptotic formation claim. The matrix
`K` is arbitrary: the identification with the Krawtchouk transform and the
operational PPT program are separate mathematical steps.
-/

open scoped BigOperators

namespace Extensions
namespace FormationCertificate

variable {J R : Type*} [Fintype J] [Fintype R]

/-- The unweighted finite transform. All multiplicities belong in `K`. -/
def transform (K : R → J → ℝ) (q : J → ℝ) (r : R) : ℝ :=
  ∑ j, K r j * q j

/-- The scalar inequality behind the dual overlap bound. -/
theorem min_le_penalty {p q c : ℝ} (_hp : 0 ≤ p) (hq : 0 ≤ q)
    (hc : 0 ≤ c) :
    min p q ≤ p * max 0 (1 - c) + c * q := by
  by_cases hc1 : c ≤ 1
  · rw [max_eq_right (sub_nonneg.mpr hc1)]
    by_cases hpq : p ≤ q
    · rw [min_eq_left hpq]
      nlinarith [mul_nonneg hc (sub_nonneg.mpr hpq)]
    · have hqp : q ≤ p := le_of_lt (lt_of_not_ge hpq)
      rw [min_eq_right hqp]
      nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hqp)]
  · have hc1' : 1 ≤ c := le_of_lt (lt_of_not_ge hc1)
    rw [max_eq_left (sub_nonpos.mpr hc1'), mul_zero, zero_add]
    exact le_trans (min_le_right _ _) (by nlinarith [mul_nonneg (sub_nonneg.mpr hc1') hq])

/-- A finite real dual vector bounded coordinatewise by `Z` is bounded on
    the transform by `Z` times its one-norm. -/
theorem pairing_le (z t : R → ℝ) {Z : ℝ} (hz : ∀ r, |z r| ≤ Z) :
    ∑ r, z r * t r ≤ Z * ∑ r, |t r| := by
  calc
    ∑ r, z r * t r ≤ ∑ r, Z * |t r| := by
      apply Finset.sum_le_sum
      intro r _
      calc
        z r * t r ≤ |z r * t r| := le_abs_self _
        _ = |z r| * |t r| := abs_mul _ _
        _ ≤ Z * |t r| := mul_le_mul_of_nonneg_right (hz r) (abs_nonneg _)
    _ = Z * ∑ r, |t r| := by rw [Finset.mul_sum]

/-- An exact algebraic interchange of the two finite sums. -/
theorem pairing_transform (K : R → J → ℝ) (z : R → ℝ) (q : J → ℝ) :
    ∑ j, (∑ r, K r j * z r) * q j = ∑ r, z r * transform K q r := by
  simp only [transform, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The dual overlap certificate used for every finite copy count and every
    finite transform, including the noisy Bell-pair Krawtchouk program.

    `q` can be subnormalized. No normalization of `p` is needed for this lemma.
    Taking `1 -` both sides gives the certified trace-distance lower bound
    after the separate operational identification of the primal program. -/
theorem overlap_bound (K : R → J → ℝ) (p q : J → ℝ) (z : R → ℝ)
    {lam M Z : ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (hmass : ∑ j, q j ≤ 1)
    (hl1 : ∑ r, |transform K q r| ≤ M)
    (hlam : 0 ≤ lam) (hZ : 0 ≤ Z) (hz : ∀ r, |z r| ≤ Z)
    (hdual : ∀ j, 0 ≤ lam + ∑ r, K r j * z r) :
    ∑ j, min (p j) (q j) ≤
      (∑ j, p j * max 0 (1 - lam - ∑ r, K r j * z r)) + lam + M * Z := by
  have hpoint : ∑ j, min (p j) (q j) ≤
      ∑ j, (p j * max 0 (1 - lam - ∑ r, K r j * z r) +
        (lam + ∑ r, K r j * z r) * q j) := by
    apply Finset.sum_le_sum
    intro j _
    simpa only [sub_add_eq_sub_sub] using min_le_penalty (hp j) (hq j) (hdual j)
  have heq : (∑ j, (lam + ∑ r, K r j * z r) * q j) =
      lam * (∑ j, q j) + ∑ r, z r * transform K q r := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [pairing_transform]
  have hpair : ∑ r, z r * transform K q r ≤ M * Z := by
    calc
      _ ≤ Z * ∑ r, |transform K q r| := pairing_le z (transform K q) hz
      _ ≤ Z * M := mul_le_mul_of_nonneg_left hl1 hZ
      _ = M * Z := mul_comm _ _
  have hmass' : lam * (∑ j, q j) ≤ lam := by
    simpa using mul_le_mul_of_nonneg_left hmass hlam
  rw [Finset.sum_add_distrib, heq] at hpoint
  linarith

/-- The finite overlap certificate as a distance lower bound. -/
theorem distance_lower_bound (K : R → J → ℝ) (p q : J → ℝ) (z : R → ℝ)
    {lam M Z : ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (hmass : ∑ j, q j ≤ 1)
    (hl1 : ∑ r, |transform K q r| ≤ M)
    (hlam : 0 ≤ lam) (hZ : 0 ≤ Z) (hz : ∀ r, |z r| ≤ Z)
    (hdual : ∀ j, 0 ≤ lam + ∑ r, K r j * z r) :
    1 - ((∑ j, p j * max 0 (1 - lam - ∑ r, K r j * z r)) + lam + M * Z)
      ≤ 1 - ∑ j, min (p j) (q j) := by
  linarith [overlap_bound K p q z hp hq hmass hl1 hlam hZ hz hdual]

/-- The mixing weight used to complete a subnormalized output outside the
    equal-word support. This checks the scalar order conditions in the
    finite PPT construction; the block-matrix positivity is separate. -/
theorem completion_weight {alpha B M : ℝ}
    (_ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) (hB1 : 1 ≤ B)
    (hBM : B ≤ M) (hgap : alpha < B) :
    let weight := (1 - alpha) / (B - alpha)
    0 ≤ weight ∧ weight ≤ 1 ∧
      1 - M * weight ≤ (1 - weight) * alpha := by
  dsimp
  have hd : 0 < B - alpha := sub_pos.mpr hgap
  have hw0 : 0 ≤ (1 - alpha) / (B - alpha) :=
    div_nonneg (sub_nonneg.mpr ha1) (le_of_lt hd)
  have hw1 : (1 - alpha) / (B - alpha) ≤ 1 := by
    apply (div_le_one hd).mpr
    linarith
  refine ⟨hw0, hw1, ?_⟩
  have heq : ((1 - alpha) / (B - alpha)) * (B - alpha) = 1 - alpha := by
    field_simp
  have hcomparison := mul_le_mul_of_nonneg_left hBM hw0
  nlinarith

end FormationCertificate

end Extensions
