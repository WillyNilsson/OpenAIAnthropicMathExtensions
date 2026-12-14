import Extensions.ObservationCodedWitness
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Full row rank and strictness of the coded witness coefficient

The hypothesis is the actual rank of the binary matrix.  Injectivity of its
transpose code map is derived from rank-nullity; it is not supplied as a
separate scientific premise.
-/

open Finset Matrix
open scoped Classical
noncomputable section

namespace Extensions.ObservationCodedRank

open ObservationCodedOperators ObservationCodedWitness

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype J] in
theorem codeWord_eq_transpose_mulVec (H : Matrix I J Bit) (u : Bits I) :
    codeWord H u = H.transpose.mulVec u := rfl

/-- Full row rank of the actual binary matrix forces the transpose code map
to be injective. -/
theorem codeWord_injective_of_rank (H : Matrix I J Bit)
    (hrank : H.rank = Fintype.card I) : Function.Injective (codeWord H) := by
  have hn := LinearMap.finrank_range_add_finrank_ker H.transpose.mulVecLin
  have hr : Module.finrank Bit (LinearMap.range H.transpose.mulVecLin) =
      Fintype.card I := by
    change H.transpose.rank = Fintype.card I
    rw [Matrix.rank_transpose, hrank]
  have hd : Module.finrank Bit (Bits I) = Fintype.card I :=
    Module.finrank_fintype_fun_eq_card Bit
  have hk : Module.finrank Bit (LinearMap.ker H.transpose.mulVecLin) = 0 := by
    rw [hr, hd] at hn
    omega
  have hker : LinearMap.ker H.transpose.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hk
  have hinj := LinearMap.ker_eq_bot.mp hker
  exact hinj

/-- A nonzero binary word contributes a strictly positive overlap with
itself, including an explicit active raw coordinate. -/
theorem overlap_self_pos {z : Bits J} (hz : z ≠ 0) : 0 < overlap z z := by
  have hex : ∃ j, z j ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hz (funext hn)
  obtain ⟨j, hj⟩ := hex
  have hj1 : z j = 1 := (bit_eq_zero_or_one (z j)).resolve_left hj
  unfold overlap
  exact Finset.card_pos.mpr ⟨j, by simp [hj1]⟩

/-- The literal uniform average of the overlap contribution in the
opposing-cycle witness. -/
def overlapAverage (H : Matrix I J Bit) : ℝ :=
  (∑ uv : Bits I × Bits I,
      (4 : ℝ) ^ overlap (codeWord H uv.1) (codeWord H uv.2)) /
    (Fintype.card (Bits I) : ℝ) ^ 2

theorem overlapAverage_gt_one_of_nonzero (H : Matrix I J Bit)
    (hex : ∃ u : Bits I, codeWord H u ≠ 0) : 1 < overlapAverage H := by
  obtain ⟨u, hu⟩ := hex
  have hle (uv : Bits I × Bits I) :
      (1 : ℝ) ≤ 4 ^ overlap (codeWord H uv.1) (codeWord H uv.2) :=
    one_le_pow₀ (by norm_num)
  have hlt : (1 : ℝ) < 4 ^ overlap (codeWord H u) (codeWord H u) :=
    one_lt_pow₀ (by norm_num) (Nat.ne_of_gt (overlap_self_pos hu))
  have hsum : (∑ _ : Bits I × Bits I, (1 : ℝ)) <
      ∑ uv : Bits I × Bits I,
        (4 : ℝ) ^ overlap (codeWord H uv.1) (codeWord H uv.2) := by
    apply Finset.sum_lt_sum (fun uv _ => hle uv)
    exact ⟨(u, u), mem_univ _, hlt⟩
  have hd : (0 : ℝ) < (Fintype.card (Bits I) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold overlapAverage
  apply (lt_div_iff₀ (sq_pos_of_pos hd)).2
  simpa [Fintype.card_prod, pow_two] using hsum

/-- For a nontrivial terminal bit string and an actual full-row-rank code,
the coefficient of the opposing-cycle contrast is strictly larger than one. -/
theorem overlapAverage_gt_one [Nonempty I] (H : Matrix I J Bit)
    (hrank : H.rank = Fintype.card I) : 1 < overlapAverage H := by
  apply overlapAverage_gt_one_of_nonzero H
  obtain ⟨i⟩ := ‹Nonempty I›
  let u : Bits I := Pi.single i 1
  have hu : u ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp [u] at hi
  refine ⟨u, ?_⟩
  intro h
  apply hu
  apply codeWord_injective_of_rank H hrank
  simpa [codeWord_zero] using h

end Extensions.ObservationCodedRank
