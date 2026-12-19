import Extensions.ObservationCodeExistence
import Mathlib.FieldTheory.Finiteness

/-!
# Exact conditional phase guessing for a finite binary erasure channel

For an erased coordinate set `S`, the remaining unknown bits are uniform on
`Bits S`.  The success probability of any fixed phase guess is the normalized
cardinality of its literal fiber under the restricted code.  Its optimum is
attained by the zero phase, is the reciprocal of `2 ^ rank H_S`, and is the
normalized count of terminal characters annihilating the erased columns.

This module defines the finite classical experiment explicitly and proves its
posterior probabilities, randomized-guess bound, translation by a known phase,
and rank/annihilator identities.  It imposes no rank or nonempty-index premise.
`ObservationErasureProfile` connects its independently defined half-erasure
average with the actual quantum decoder's full-Bell overlap.
-/

noncomputable section
open Finset Matrix
open scoped Classical

namespace Extensions.ObservationErasureProfile

open ObservationCodedOperators ObservationCodedPreparation ObservationCodeExistence

variable {I J : Type} [Fintype I]

-- Keep function-space cardinalities independent of the inherited subtype
-- decision procedure when applying the generic rank-nullity calculation.
local instance erasedDecidableEq (S : Finset J) : DecidableEq S := Classical.decEq _

/-- The actual code matrix restricted to the erased columns. -/
def erasedColumns (H : Matrix I J Bit) (S : Finset J) : Matrix I S Bit :=
  fun i j => H i j.1

/-- The literal probability of a phase guess when all erased bits are uniform.
A known contribution from unerased bits is removed before this guess. -/
def erasureGuessProbability (H : Matrix I J Bit) (S : Finset J) (x : Bits I) : ℝ :=
  (Fintype.card {y : Bits S // forwardWord (erasedColumns H S) y = x} : ℝ) /
    (Fintype.card (Bits S) : ℝ)

/-- Guessing zero for the unknown contribution.  The theorems below prove that
this guess is optimal, rather than assuming an optimal-success formula. -/
def erasureSuccess (H : Matrix I J Bit) (S : Finset J) : ℝ :=
  erasureGuessProbability H S 0

private def linearFiberEquivKernel {K : Type} [Fintype K]
    (M : Matrix I K Bit) (y₀ : Bits K) :
    {y : Bits K // M.mulVecLin y = M.mulVecLin y₀} ≃ LinearMap.ker M.mulVecLin where
  toFun y := ⟨y.1 - y₀, by
    change M.mulVecLin (y.1 - y₀) = 0
    rw [map_sub, y.2, sub_self]⟩
  invFun y := ⟨y.1 + y₀, by
    rw [map_add, show M.mulVecLin y.1 = 0 from y.2, zero_add]⟩
  left_inv y := by ext; simp
  right_inv y := by ext; simp

private theorem normalized_kernel_card {K : Type} [Fintype K]
    (M : Matrix I K Bit) :
    (Fintype.card (LinearMap.ker M.mulVecLin) : ℝ) /
      (Fintype.card (Bits K) : ℝ) = 1 / (2 : ℝ) ^ M.rank := by
  have hrank := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  change M.rank + Module.finrank Bit (LinearMap.ker M.mulVecLin) =
    Module.finrank Bit (Bits K) at hrank
  rw [Module.finrank_fintype_fun_eq_card] at hrank
  have hcard : Fintype.card (LinearMap.ker M.mulVecLin) =
      2 ^ Module.finrank Bit (LinearMap.ker M.mulVecLin) := by
    simpa [Bit] using (Module.card_eq_pow_finrank (K := Bit)
      (V := LinearMap.ker M.mulVecLin))
  rw [hcard, card_bits, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow,
    Nat.cast_ofNat, ← hrank, pow_add]
  field_simp

/-- Exact conditional success, with the actual rank of the erased-column matrix. -/
theorem erasureSuccess_eq_rank (H : Matrix I J Bit) (S : Finset J) :
    erasureSuccess H S = 1 / (2 : ℝ) ^ (erasedColumns H S).rank := by
  unfold erasureSuccess erasureGuessProbability
  calc
    _ = (Fintype.card (LinearMap.ker (erasedColumns H S).mulVecLin) : ℝ) /
        (Fintype.card (Bits S) : ℝ) := by
      congr 2
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
    _ = _ := normalized_kernel_card (erasedColumns H S)

/-- Every phase in the actual erased-code image has the same probability. -/
theorem erasureGuessProbability_eq_of_mem_range (H : Matrix I J Bit) (S : Finset J)
    (x : Bits I) (hx : ∃ y : Bits S, forwardWord (erasedColumns H S) y = x) :
    erasureGuessProbability H S x = erasureSuccess H S := by
  obtain ⟨y₀, rfl⟩ := hx
  unfold erasureSuccess erasureGuessProbability
  congr 2
  calc
    _ = Fintype.card (LinearMap.ker (erasedColumns H S).mulVecLin) :=
      Fintype.card_congr (linearFiberEquivKernel (erasedColumns H S) y₀)
    _ = _ := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun _ => Iff.rfl)

/-- A phase outside the erased-code image has probability zero. -/
theorem erasureGuessProbability_eq_zero_of_not_mem_range (H : Matrix I J Bit)
    (S : Finset J) (x : Bits I)
    (hx : ¬ ∃ y : Bits S, forwardWord (erasedColumns H S) y = x) :
    erasureGuessProbability H S x = 0 := by
  have : IsEmpty {y : Bits S // forwardWord (erasedColumns H S) y = x} :=
    ⟨fun y => hx ⟨y.1, y.2⟩⟩
  simp [erasureGuessProbability]

/-- The zero-phase completion attains the best conditional phase-guess success. -/
theorem erasureGuessProbability_le (H : Matrix I J Bit) (S : Finset J) (x : Bits I) :
    erasureGuessProbability H S x ≤ erasureSuccess H S := by
  by_cases hx : ∃ y : Bits S, forwardWord (erasedColumns H S) y = x
  · exact (erasureGuessProbability_eq_of_mem_range H S x hx).le
  · rw [erasureGuessProbability_eq_zero_of_not_mem_range H S x hx,
      erasureSuccess_eq_rank]
    positivity

/-- The erased phase is uniform on the image of the erased-column matrix. -/
theorem erasureGuessProbability_eq_rank (H : Matrix I J Bit) (S : Finset J)
    (x : Bits I) :
    erasureGuessProbability H S x =
      if ∃ y : Bits S, forwardWord (erasedColumns H S) y = x
      then 1 / (2 : ℝ) ^ (erasedColumns H S).rank else 0 := by
  by_cases hx : ∃ y : Bits S, forwardWord (erasedColumns H S) y = x
  · rw [if_pos hx, erasureGuessProbability_eq_of_mem_range H S x hx,
      erasureSuccess_eq_rank]
  · rw [if_neg hx, erasureGuessProbability_eq_zero_of_not_mem_range H S x hx]

/-- Randomizing a guess cannot improve the conditional success.  The weights
here are the literal probability distribution of the randomized phase guess. -/
theorem randomized_erasure_guess_le (H : Matrix I J Bit) (S : Finset J)
    (q : Bits I → ℝ) (hq : ∀ x, 0 ≤ q x) (hqn : ∑ x, q x = 1) :
    (∑ x, q x * erasureGuessProbability H S x) ≤ erasureSuccess H S := by
  calc
    _ ≤ ∑ x, q x * erasureSuccess H S :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
        (erasureGuessProbability_le H S x) (hq x))
    _ = _ := by rw [← Finset.sum_mul, hqn, one_mul]

/-- Adding the known phase from unerased coordinates translates the posterior
coset; it does not change the best success probability. -/
theorem shifted_erasure_guess_probability (H : Matrix I J Bit) (S : Finset J)
    (known guess : Bits I) :
    (Fintype.card {y : Bits S // known + forwardWord (erasedColumns H S) y = guess} : ℝ) /
      (Fintype.card (Bits S) : ℝ) = erasureGuessProbability H S (guess - known) := by
  unfold erasureGuessProbability
  congr 2
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun _ => by rw [add_comm, eq_sub_iff_add_eq])

private def annihilatorEquivKernel (H : Matrix I J Bit) (S : Finset J) :
    {u : Bits I // ∀ j ∈ S, codeWord H u j = 0} ≃
      LinearMap.ker (erasedColumns H S).transpose.mulVecLin where
  toFun u := ⟨u.1, by
    change (erasedColumns H S).transpose.mulVecLin u.1 = 0
    ext j
    exact u.2 j.1 j.2⟩
  invFun u := ⟨u.1, by
    intro j hj
    have hu : (erasedColumns H S).transpose.mulVecLin u.1 = 0 := u.2
    exact congrFun hu ⟨j, hj⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The conditional success is the normalized count of all terminal characters
that annihilate the erased columns.  The rank and kernel counting are proved
internally; an annihilator-cardinality identity is not assumed. -/
theorem erasureSuccess_eq_character_count (H : Matrix I J Bit) (S : Finset J) :
    erasureSuccess H S =
      (Fintype.card {u : Bits I // ∀ j ∈ S, codeWord H u j = 0} : ℝ) /
        (Fintype.card (Bits I) : ℝ) := by
  calc
    _ = 1 / (2 : ℝ) ^ (erasedColumns H S).rank := erasureSuccess_eq_rank H S
    _ = (Fintype.card (LinearMap.ker (erasedColumns H S).transpose.mulVecLin) : ℝ) /
        (Fintype.card (Bits I) : ℝ) := by
      rw [normalized_kernel_card, Matrix.rank_transpose]
    _ = _ := by
      congr 2
      exact (Fintype.card_congr (annihilatorEquivKernel H S)).symm

/-- The same character count, written as a literal finite sum of indicators. -/
theorem erasureSuccess_eq_character_sum (H : Matrix I J Bit) (S : Finset J) :
    erasureSuccess H S =
      (∑ u : Bits I, if ∀ j ∈ S, codeWord H u j = 0 then (1 : ℝ) else 0) /
        (Fintype.card (Bits I) : ℝ) := by
  rw [erasureSuccess_eq_character_count, Fintype.card_subtype]
  simp

end Extensions.ObservationErasureProfile
