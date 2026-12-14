import Extensions.ObservationRealLabelConditions
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Literal finite expansion and normalization of the moving real labels

The new labels all have raw weight T and positive sign. For each node there
are exactly L_i positive copies of the endpoint y_i and L_i negative copies
of the initial x_i. This module proves exact normalization and signed-moment
identities for that literal finite type. Endpoint equations and quantitative
counts are explicit premises; their analytic construction is separate.
-/

open Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationRealLabelAssembly

open ObservationRealLabelConditions

variable {m : ℕ}

/-- Every repeated weight has its own orthogonal classical label. -/
abbrev Label (N : ℕ) (L : Fin m → ℕ) :=
  Fin N ⊕ ((Σ i : Fin m, Fin (L i)) × Bool)

def color (N : ℕ) (L : Fin m → ℕ) : Label N L → Bool
  | Sum.inl _ => true
  | Sum.inr q => q.2

def rawWeight (N : ℕ) (L : Fin m → ℕ) (T : ℝ) (x y : Fin m → ℝ) :
    Label N L → ℝ
  | Sum.inl _ => T
  | Sum.inr q => if q.2 then y q.1.1 else x q.1.1

def normalizer (N : ℕ) (L : Fin m → ℕ) (T : ℝ) (x y : Fin m → ℝ) : ℝ :=
  (N : ℝ) * T + ∑ i, (L i : ℝ) * (y i + x i)

def probability (N : ℕ) (L : Fin m → ℕ) (T : ℝ) (x y : Fin m → ℝ)
    (l : Label N L) : ℝ := rawWeight N L T x y l / normalizer N L T x y

theorem label_card (N : ℕ) (L : Fin m → ℕ) :
    Fintype.card (Label N L) = N + 2 * ∑ i, L i := by
  simp [Label, Fintype.card_sigma, Nat.mul_comm]

theorem rawWeight_total (N : ℕ) (L : Fin m → ℕ) (T : ℝ) (x y : Fin m → ℝ) :
    (∑ l : Label N L, rawWeight N L T x y l) = normalizer N L T x y := by
  simp [normalizer, rawWeight, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sigma, mul_add]

theorem rawWeight_falseMass (N : ℕ) (L : Fin m → ℕ) (T : ℝ) (x y : Fin m → ℝ) :
    falseMass (rawWeight N L T x y) (color N L) = ∑ i, (L i : ℝ) * x i := by
  simp [falseMass, rawWeight, color, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sigma]

/-- The literal expanded-label signed moment is exactly the endpoint
moment expression, including all multiplicities. -/
theorem rawWeight_signedMoment (N : ℕ) (L : Fin m → ℕ) (T : ℝ)
    (x y : Fin m → ℝ) (j : ℕ) :
    signedMoment (rawWeight N L T x y) (color N L) j =
      (N : ℝ) * T^j + ∑ i, (L i : ℝ) * (y i^j - x i^j) := by
  simp [signedMoment, rawWeight, color, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sigma, sub_eq_add_neg, mul_add]

theorem rawWeight_pos (N : ℕ) (L : Fin m → ℕ) {T : ℝ} {x y : Fin m → ℝ}
    (hT : 0 < T) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    ∀ l : Label N L, 0 < rawWeight N L T x y l := by
  intro l
  cases l with
  | inl a => exact hT
  | inr q =>
    rcases q with ⟨i, b⟩
    cases b
    · exact hx i.1
    · exact hy i.1

theorem normalizer_pos {N : ℕ} (L : Fin m → ℕ) {T : ℝ} {x y : Fin m → ℝ}
    (hN : 0 < N) (hT : 0 < T) (hL : ∀ i, 0 < L i)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    0 < normalizer N L T x y := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  apply add_pos_of_pos_of_nonneg (mul_pos hN' hT)
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (by exact_mod_cast (hL i).le) (add_pos (hy i) (hx i)).le

theorem one_le_normalizer (N : ℕ) (L : Fin m → ℕ) (T : ℝ) (x y : Fin m → ℝ)
    (hL : ∀ i, 0 < L i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hNT : (N : ℝ) * T = 1) : 1 ≤ normalizer N L T x y := by
  unfold normalizer
  rw [hNT]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (by exact_mod_cast (hL i).le) (add_pos (hy i) (hx i)).le)

theorem probability_total (N : ℕ) (L : Fin m → ℕ) (T : ℝ) (x y : Fin m → ℝ)
    (hZ : normalizer N L T x y ≠ 0) :
    (∑ l : Label N L, probability N L T x y l) = 1 := by
  simp only [probability, ← Finset.sum_div, rawWeight_total, div_self hZ]

theorem probability_falseMass (N : ℕ) (L : Fin m → ℕ) (T : ℝ) (x y : Fin m → ℝ) :
    falseMass (probability N L T x y) (color N L) =
      (∑ i, (L i : ℝ) * x i) / normalizer N L T x y := by
  rw [← rawWeight_falseMass N L T x y]
  unfold falseMass probability
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  cases color N L l <;> simp

/-- Exact moments survive normalization by the same positive scalar. -/
theorem probability_signedMoment (N : ℕ) (L : Fin m → ℕ) (T : ℝ)
    (x y : Fin m → ℝ) (j : ℕ) :
    signedMoment (probability N L T x y) (color N L) j =
      ((N : ℝ) * T^j + ∑ i, (L i : ℝ) * (y i^j - x i^j)) /
        normalizer N L T x y ^ j := by
  rw [← rawWeight_signedMoment N L T x y j]
  simp only [signedMoment, probability, div_pow, mul_div_assoc, Finset.sum_div]

/-- From literal endpoint data to every field of the finite-label contract.
The analytic flow equations and parameter estimates remain explicit inputs
here and must be discharged by the final existence theorem. -/
theorem assembled_label_conditions {N k C : ℕ} (L : Fin m → ℕ)
    {T δ : ℝ} {x y : Fin m → ℝ}
    (hN : 0 < N) (hT : 0 < T) (hL : ∀ i, 0 < L i)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hNT : (N : ℝ) * T = 1)
    (hmass : (∑ i, (L i : ℝ) * x i) ≤ δ) (hδ : 0 ≤ δ)
    (hmom : ∀ j, 2 ≤ j → j ≤ k →
      (N : ℝ) * T^j + ∑ i, (L i : ℝ) * (y i^j - x i^j) = 0)
    (hnext : (N : ℝ) * T^(k+1) +
      (∑ i, (L i : ℝ) * (y i^(k+1) - x i^(k+1))) ≠ 0)
    (hkN : k ≤ N)
    (hcard : ((N + 2 * ∑ i, L i : ℕ) : ℝ) ≤ (C : ℝ) * (k : ℝ)^3 / δ^2) :
    LabelConditions k δ C (probability N L T x y) (color N L) := by
  have hZ := normalizer_pos L hN hT hL hx hy
  have hZone := one_le_normalizer N L T x y hL hx hy hNT
  refine {
    positive := fun l => div_pos (rawWeight_pos N L hT hx hy l) hZ
    total := probability_total N L T x y hZ.ne'
    falseMass_le := ?_
    moments := ?_
    nextMoment := ?_
    cardLower := ?_
    cardUpper := ?_ }
  · rw [probability_falseMass]
    apply (div_le_iff₀ hZ).mpr
    exact hmass.trans (by nlinarith [mul_le_mul_of_nonneg_left hZone hδ])
  · intro j hj hjk
    rw [probability_signedMoment, hmom j hj hjk, zero_div]
  · rw [probability_signedMoment]
    exact div_ne_zero hnext (pow_ne_zero _ hZ.ne')
  · rw [label_card]
    exact hkN.trans (Nat.le_add_right _ _)
  · rw [label_card]
    exact hcard

#print axioms Extensions.ObservationRealLabelAssembly.probability_signedMoment
#print axioms Extensions.ObservationRealLabelAssembly.assembled_label_conditions

end Extensions.ObservationRealLabelAssembly
