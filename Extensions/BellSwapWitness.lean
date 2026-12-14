import Extensions.BellChannelNegativity
import Extensions.BellWalsh

/-!
# Weighted-swap witnesses for the finite Fourier converse

A real swap-symmetric weight of absolute value at most one produces an
operator between minus and plus the identity. Its pairing with a partially
transposed state is an explicit sum of equal-word matrix coefficients.
Consequently every completely PPT-preserving formation channel satisfies
the corresponding resource bound.
-/

noncomputable section

namespace Extensions
namespace BellSwapWitness

open Matrix Finset BellCompletion BellChannelInput BellPPTChannel BellChannelNegativity
open scoped MatrixOrder ComplexOrder ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

def weightedSwap (f : I × I → ℝ) : Mat (I × I) :=
  Matrix.diagonal (fun p => (f p : ℂ)) * swap

omit [Fintype I] in
theorem abs_diagonal_le_one (f : I × I → ℝ) (hf : ∀ p, |f p| ≤ 1) :
    Matrix.diagonal (fun p => ((|f p| : ℝ) : ℂ)) ≤ (1 : Mat (I × I)) := by
  apply Matrix.le_iff.mpr
  have hp : (Matrix.diagonal (fun p => ((1 - |f p| : ℝ) : ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro p
    change (0 : ℂ) ≤ ((1 - |f p| : ℝ) : ℂ)
    exact_mod_cast sub_nonneg.mpr (hf p)
  have he : (1 : Mat (I × I)) - Matrix.diagonal (fun p => ((|f p| : ℝ) : ℂ)) =
      Matrix.diagonal (fun p => ((1 - |f p| : ℝ) : ℂ)) := by
    ext p q
    by_cases h : p = q
    · subst q
      simp
    · simp [h]
  rw [he]
  exact hp

theorem weightedSwap_bounds (f : I × I → ℝ)
    (hs : ∀ p, f p.swap = f p) (hf : ∀ p, |f p| ≤ 1) :
    -(1 : Mat (I × I)) ≤ weightedSwap f ∧ weightedSwap f ≤ 1 := by
  have hu : weightedSwap f ≤ Matrix.diagonal (fun p => ((|f p| : ℝ) : ℂ)) :=
    sub_nonneg.mp (abs_diagonal_sub_swap_nonneg f hs)
  have hl : -Matrix.diagonal (fun p => ((|f p| : ℝ) : ℂ)) ≤ weightedSwap f := by
    apply sub_nonneg.mp
    convert abs_diagonal_add_swap_nonneg f hs using 1
    dsimp [weightedSwap]
    abel
  have hd := abs_diagonal_le_one f hf
  exact ⟨(neg_le_neg hd).trans hl, hu.trans hd⟩

/-- Exact pairing, including genuinely complex input matrices. -/
theorem weightedSwap_pairing (f : I × I → ℝ) (sigma : Mat (I × I)) :
    Third.rt (weightedSwap f * Third.pt sigma) =
      ∑ i, ∑ j, f (i,j) * (sigma (i,i) (j,j)).re := by
  simp only [Third.rt, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    weightedSwap, diagonal_mul_swap, Matrix.of_apply, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [Third.pt, Fintype.sum_prod_type, Complex.mul_re]

/-- A Hermitian contraction pairs with a positive-minus-positive
decomposition by at most its total trace. -/
theorem trace_bound_of_decomposition {J : Type} [Fintype J] [DecidableEq J]
    (W P N : Mat J) (hP : 0 ≤ P) (hN : 0 ≤ N)
    (hlo : -1 ≤ W) (hhi : W ≤ 1) :
    Third.rt (W * (P - N)) ≤ Third.rt P + Third.rt N := by
  have hp := Third.tr_mono hP hhi
  have hn := Third.tr_mono hN (neg_le_neg hlo)
  simp only [neg_neg, mul_one, mul_neg, Third.rt, Matrix.trace_neg, Complex.neg_re] at hp hn
  rw [mul_sub, Third.rt, Matrix.trace_sub, Complex.sub_re,
    Matrix.trace_mul_comm W P, Matrix.trace_mul_comm W N]
  change (P * W).trace.re - (N * W).trace.re ≤ P.trace.re + N.trace.re
  linarith

variable {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]

/-- Every allowed channel obeys every real weighted-swap witness bound.
The output need not be supported on the equal-word subspace. -/
theorem channel_pairing_bound (L : PPTChannel (K := K) (I := I))
    (f : I × I → ℝ) (hs : ∀ p, f p.swap = f p) (hf : ∀ p, |f p| ≤ 1) :
    (∑ i, ∑ j, f (i,j) * (L.map bell (i,i) (j,j)).re) ≤
      (Fintype.card K : ℝ) := by
  obtain ⟨P, N, hP, hN, heq, ht⟩ := arbitrary_channel_decomposition L
  obtain ⟨hlo, hhi⟩ := weightedSwap_bounds f hs hf
  rw [← weightedSwap_pairing, heq]
  exact (trace_bound_of_decomposition _ _ _ hP hN hlo hhi).trans_eq ht

section Fourier

open BellWalsh
variable {n : ℕ}

/-- The real sign witness also has magnitude one at zero coefficients. -/
def fourierWitness (q : Word n → ℝ) (p : Word n × Word n) : ℝ :=
  if 0 ≤ transform q (xor p.1 p.2) then 1 else -1

theorem fourierWitness_swap (q : Word n → ℝ) (p : Word n × Word n) :
    fourierWitness q p.swap = fourierWitness q p := by
  simp [fourierWitness, BellWalsh.xor_comm]

theorem fourierWitness_bound (q : Word n → ℝ) (p : Word n × Word n) :
    |fourierWitness q p| ≤ 1 := by
  unfold fourierWitness
  split_ifs <;> norm_num

/-- The optimizing weighted swap recovers the Fourier one-norm of the
actual Bell measurement law, even when the state has mass outside its support. -/
theorem fourierWitness_pairing (sigma : Mat (Word n × Word n)) :
    (∑ i, ∑ j, fourierWitness (born sigma) (i,j) *
      (sigma (i,i) (j,j)).re) = fourierBudget (born sigma) := by
  let q := born sigma
  have hr (i : Word n) :
      (∑ j, fourierWitness q (i,j) * (sigma (i,i) (j,j)).re) =
        ∑ u, (if 0 ≤ transform q u then 1 else -1) *
          (sigma (i,i) (xor i u,xor i u)).re := by
    rw [← sum_xor i (fun j => fourierWitness q (i,j) * (sigma (i,i) (j,j)).re)]
    simp only [fourierWitness, xor_left_self]
  change (∑ i, ∑ j, fourierWitness q (i,j) * (sigma (i,i) (j,j)).re) = _
  simp_rw [hr]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change (∑ u, (if 0 ≤ transform q u then 1 else -1) *
    (∑ i, (sigma (i,i) (xor i u,xor i u)).re)) = ∑ u, |transform q u|
  apply Finset.sum_congr rfl
  intro u _
  rw [← transform_born]
  change (if 0 ≤ transform q u then 1 else -1) * transform q u = |transform q u|
  by_cases h : 0 ≤ transform q u
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (lt_of_not_ge h)]

/-- The necessary Fourier budget for every completely PPT-preserving
formation channel, with no restriction on its output support. -/
theorem fourier_budget_of_channel
    (L : PPTChannel (K := K) (I := Word n)) :
    fourierBudget (born (L.map bell)) ≤ (Fintype.card K : ℝ) := by
  rw [← fourierWitness_pairing]
  exact channel_pairing_bound L _ (fourierWitness_swap _) (fourierWitness_bound _)

end Fourier

end BellSwapWitness
end Extensions
