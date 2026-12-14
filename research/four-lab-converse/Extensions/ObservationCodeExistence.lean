import Extensions.ObservationCodedPreparation
import Extensions.ObservationCodedRank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Actual binary codes with the required four-laboratory weight bound

The expectation is a finite sum over all actual binary matrices.  It is
evaluated from the two values of a binary character, and the good matrix is
selected from that finite average.  No random-code existence premise is used.
-/

noncomputable section
open Finset Matrix
open scoped Classical

namespace Extensions.ObservationCodeExistence

open ObservationCodedOperators ObservationCodedPreparation

variable {I J : Type} [Fintype I] [Fintype J]

/-- The contribution of one erased-code coordinate. -/
def bitWeight (z : Bit) : ℝ := if z = 0 then 1 else 1 / 2

/-- The exact normalized trace of the helper positive cover for one word. -/
def wordWeight (H : Matrix I J Bit) (u : Bits I) : ℝ :=
  ∏ j, bitWeight (codeWord H u j)

/-- The nonzero-word part of the unnormalized code fidelity. -/
def nonzeroWeight (H : Matrix I J Bit) : ℝ :=
  ∑ u ∈ (Finset.univ : Finset (Bits I)).erase 0, wordWeight H u

/-- The quantity `d f_H` appearing in the manuscript. -/
def totalWeight (H : Matrix I J Bit) : ℝ := ∑ u, wordWeight H u

/-- The literal number of nonzero coordinates in a binary word. -/
def hammingWeight (z : Bits J) : ℕ :=
  ((Finset.univ : Finset J).filter (fun j => z j ≠ 0)).card

/-- The product-form cover weight is exactly the manuscript's Hamming
weight expression, including the zero word and an empty column set. -/
theorem wordWeight_eq_hamming (H : Matrix I J Bit) (u : Bits I) :
    wordWeight H u = (1 / 2 : ℝ) ^ hammingWeight (codeWord H u) := by
  simp [wordWeight, bitWeight, hammingWeight, Finset.prod_ite]

theorem bitWeight_nonneg (z : Bit) : 0 ≤ bitWeight z := by
  unfold bitWeight
  split_ifs <;> norm_num

theorem wordWeight_nonneg (H : Matrix I J Bit) (u : Bits I) :
    0 ≤ wordWeight H u := Finset.prod_nonneg (fun _ _ => bitWeight_nonneg _)

@[simp] theorem wordWeight_zero (H : Matrix I J Bit) : wordWeight H 0 = 1 := by
  simp [wordWeight, codeWord, bitWeight]

theorem wordWeight_eq_one_of_zero (H : Matrix I J Bit) (u : Bits I)
    (h : codeWord H u = 0) : wordWeight H u = 1 := by
  simp [wordWeight, h, bitWeight]

theorem totalWeight_eq (H : Matrix I J Bit) :
    totalWeight H = 1 + nonzeroWeight H := by
  rw [totalWeight, ← Finset.sum_erase_add (Finset.univ : Finset (Bits I))
    (wordWeight H) (Finset.mem_univ (0 : Bits I)), wordWeight_zero]
  exact add_comm _ _

theorem bitWeight_character (z : Bit) : bitWeight z = (3 + (sign z).re) / 4 := by
  rcases bit_eq_zero_or_one z with rfl | rfl <;> norm_num [bitWeight]

/-- Nontrivial binary characters have zero sum over the actual bit strings. -/
theorem character_sum_zero (u : Bits I) (hu : u ≠ 0) :
    (∑ v : Bits I, character u v) = 0 := by
  have hx : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨i, hi⟩ := hx
  have hui : u i = 1 := (bit_eq_zero_or_one _).resolve_left hi
  change (∑ v : Bits I, ∏ i, sign (u i * v i)) = 0
  rw [← Fintype.prod_sum (fun i (b : Bit) => sign (u i * b))]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [sum_bit, hui]
  norm_num

theorem one_column_weight_sum (u : Bits I) (hu : u ≠ 0) :
    (∑ v : Bits I, bitWeight (∑ i, v i * u i)) =
      (Fintype.card (Bits I) : ℝ) * (3 / 4) := by
  have hchar : (∑ v : Bits I, (sign (∑ i, v i * u i)).re) = 0 := by
    have h := congrArg Complex.re (character_sum_zero u hu)
    simpa [character_eq_sign_dot, mul_comm] using h
  simp_rw [bitWeight_character]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hchar]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, add_zero]
  ring

/-- Matrix transposition is precisely the independent-column parametrization. -/
def columns : Matrix I J Bit ≃ (J → Bits I) where
  toFun H j i := H i j
  invFun C i j := C j i
  left_inv _ := rfl
  right_inv _ := rfl

theorem matrix_card : Fintype.card (Matrix I J Bit) =
    Fintype.card (Bits I) ^ Fintype.card J := by
  simpa using Fintype.card_congr (columns (I := I) (J := J))

/-- Exact finite average over independent uniform binary columns. -/
theorem wordWeight_matrix_sum (u : Bits I) (hu : u ≠ 0) :
    (∑ H : Matrix I J Bit, wordWeight H u) =
      (Fintype.card (Matrix I J Bit) : ℝ) * (3 / 4) ^ Fintype.card J := by
  calc
    _ = ∑ C : J → Bits I, ∏ j, bitWeight (∑ i, C j i * u i) := by
      exact Fintype.sum_equiv (columns (I := I) (J := J)) _ _ (fun _ => rfl)
    _ = ∏ _j : J, ∑ v : Bits I, bitWeight (∑ i, v i * u i) :=
      (Fintype.prod_sum (fun (_j : J) (v : Bits I) =>
        bitWeight (∑ i, v i * u i))).symm
    _ = ((Fintype.card (Bits I) : ℝ) * (3 / 4)) ^ Fintype.card J := by
      simp [one_column_weight_sum u hu]
    _ = _ := by rw [mul_pow, matrix_card, Nat.cast_pow]

theorem nonzeroWeight_matrix_sum :
    (∑ H : Matrix I J Bit, nonzeroWeight H) =
      (Fintype.card (Matrix I J Bit) : ℝ) *
        (((Fintype.card (Bits I) : ℝ) - 1) * (3 / 4) ^ Fintype.card J) := by
  unfold nonzeroWeight
  rw [Finset.sum_comm]
  have he (u : Bits I) (hu : u ∈ (Finset.univ : Finset (Bits I)).erase 0) :
      (∑ H : Matrix I J Bit, wordWeight H u) =
        (Fintype.card (Matrix I J Bit) : ℝ) * (3 / 4) ^ Fintype.card J :=
    wordWeight_matrix_sum u (Finset.mem_erase.mp hu).1
  rw [Finset.sum_congr rfl he]
  have hc : 0 < Fintype.card (Bits I) := Fintype.card_pos
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Nat.cast_sub (by omega : 1 ≤ Fintype.card (Bits I)), Nat.cast_one]
  ring

/-- A concrete code attains at most the calculated uniform average. -/
theorem exists_code_average : ∃ H : Matrix I J Bit,
    nonzeroWeight H ≤ ((Fintype.card (Bits I) : ℝ) - 1) *
      (3 / 4) ^ Fintype.card J := by
  have hsum : (∑ H : Matrix I J Bit, nonzeroWeight H) ≤
      ∑ _H : Matrix I J Bit, ((Fintype.card (Bits I) : ℝ) - 1) *
        (3 / 4) ^ Fintype.card J := by
    rw [nonzeroWeight_matrix_sum]
    simp
  obtain ⟨H, _, hH⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty : (Finset.univ : Finset (Matrix I J Bit)).Nonempty) hsum
  exact ⟨H, hH⟩

/-- A subunit nonzero-word sum rules out every nonzero vector in the
transpose kernel, so the selected matrix really has full row rank. -/
theorem rank_of_nonzeroWeight_lt_one (H : Matrix I J Bit)
    (hH : nonzeroWeight H < 1) : H.rank = Fintype.card I := by
  have hker : LinearMap.ker H.transpose.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra hne
    have hw : wordWeight H u = 1 :=
      wordWeight_eq_one_of_zero H u hu
    have hle : wordWeight H u ≤ nonzeroWeight H :=
      Finset.single_le_sum (fun v _ => wordWeight_nonneg H v)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    rw [hw] at hle
    exact (not_le_of_gt hH) hle
  have hinj := LinearMap.ker_eq_bot.mp hker
  rw [← Matrix.rank_transpose, Matrix.rank,
    LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

/-- The exact exponential estimate used with four columns per source bit. -/
theorem fourfold_average_bound (n : ℕ) :
    ((2 : ℝ) ^ n - 1) * (3 / 4) ^ (4 * n) ≤ (81 / 128 : ℝ) ^ n := by
  calc
    _ ≤ (2 : ℝ) ^ n * (3 / 4) ^ (4 * n) := by
      apply mul_le_mul_of_nonneg_right (by linarith)
      positivity
    _ = _ := by
      rw [pow_mul, ← mul_pow]
      norm_num

theorem exponential_error_lt_one (n : ℕ) (hn : 1 ≤ n) :
    (81 / 128 : ℝ) ^ n < 1 := by
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

/-- For every positive number of terminal bits, an actual full-row-rank
binary matrix with exactly `4*n` columns realizes the required error. -/
theorem exists_good_fourfold_code (n : ℕ) (hn : 1 ≤ n) :
    ∃ H : Matrix (Fin n) (Fin (4 * n)) Bit,
      H.rank = n ∧ totalWeight H ≤ 1 + (81 / 128 : ℝ) ^ n := by
  obtain ⟨H, hH⟩ := exists_code_average (I := Fin n) (J := Fin (4 * n))
  have hsmall : nonzeroWeight H ≤ (81 / 128 : ℝ) ^ n := by
    apply (hH.trans ?_)
    simpa [Bits, Fintype.card_fun, ZMod.card] using fourfold_average_bound n
  refine ⟨H, ?_, ?_⟩
  · simpa using rank_of_nonzeroWeight_lt_one H
      (hsmall.trans_lt (exponential_error_lt_one n hn))
  · rw [totalWeight_eq]
    linarith

end Extensions.ObservationCodeExistence
