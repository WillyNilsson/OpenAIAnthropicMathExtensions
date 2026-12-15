import Extensions.ObservationCrossingMomentProducts
import Extensions.ObservationCodedRank
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

/-!
# Nonzero crossing contrast for the actual full-rank code

The open two-cycle operators are summed over the literal binary code words.
Their three nontrivial type combinations have the same trace coefficient,
strictly below the type-zero/type-zero coefficient for a nonempty terminal
bit set and full row rank. No scalar contrast assumption is supplied.
-/

open Matrix Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationCrossingMomentCoefficient

open ObservationCodedOperators ObservationCodedRank
open ObservationCrossingMomentOperators ObservationCrossingMomentProducts

variable {I J : Type} [Fintype I] [Fintype J]

def crossingSum (H : Matrix I J Bit) (t : Bool) :
    Matrix (Helper J × Helper J) (Helper J × Helper J) ℂ :=
  ∑ u : Bits I, pairTrace (codedMatrix H t u)

def crossingWeight (H : Matrix I J Bit) (u : Bits I) : ℝ :=
  ∏ j, if codeWord H u j = 0 then 256 else 64

theorem coded_crossing_trace (H : Matrix I J Bit)
    (hrank : H.rank = Fintype.card I) (t s : Bool) (u v : Bits I) :
    Matrix.trace (pairTrace (codedMatrix H t u) * pairTrace (codedMatrix H s v)) =
      if u = v then
        (if t = false ∧ s = false then (256 : ℂ)^Fintype.card J
          else (crossingWeight H u : ℂ)) else 0 := by
  by_cases huv : u = v
  · subst v
    cases t <;> cases s <;>
      simp [codedMatrix, raw_crossing_trace, crossingWeight, Complex.ofReal_prod]
    all_goals
      apply Finset.prod_congr rfl
      intro j _
      split_ifs <;> norm_num
  · have hinj := codeWord_injective_of_rank H hrank
    have hex : ∃ j, codeWord H u j ≠ codeWord H v j := by
      by_contra! h
      exact huv (hinj (funext h))
    obtain ⟨j, hj⟩ := hex
    rw [if_neg huv, codedMatrix, codedMatrix, raw_crossing_trace]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem crossingSum_trace_mul (H : Matrix I J Bit)
    (hrank : H.rank = Fintype.card I) (t s : Bool) :
    Matrix.trace (crossingSum H t * crossingSum H s) =
      if t = false ∧ s = false then
        (Fintype.card (Bits I) : ℂ) * (256 : ℂ)^Fintype.card J
      else ((∑ u : Bits I, crossingWeight H u : ℝ) : ℂ) := by
  simp only [crossingSum, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  simp_rw [coded_crossing_trace H hrank t s]
  by_cases hts : t = false ∧ s = false
  · simp [hts]
  · simp [hts, Complex.ofReal_sum]

theorem crossingWeight_pos (H : Matrix I J Bit) (u : Bits I) :
    0 < crossingWeight H u := by
  apply Finset.prod_pos
  intro j _
  split_ifs <;> norm_num

theorem crossingWeight_le (H : Matrix I J Bit) (u : Bits I) :
    crossingWeight H u ≤ (256 : ℝ)^Fintype.card J := by
  calc
    _ ≤ ∏ _j : J, (256 : ℝ) := by
      apply Finset.prod_le_prod
      · intro j _; split_ifs <;> norm_num
      · intro j _; split_ifs <;> norm_num
    _ = _ := by simp

theorem crossingWeight_lt_of_nonzero (H : Matrix I J Bit) (u : Bits I)
    (hu : codeWord H u ≠ 0) :
    crossingWeight H u < (256 : ℝ)^Fintype.card J := by
  have hex : ∃ j, codeWord H u j ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨j, hj⟩ := hex
  calc
    _ < ∏ _j : J, (256 : ℝ) := by
      apply Finset.prod_lt_prod
      · intro i _; split_ifs <;> norm_num
      · intro i _; split_ifs <;> norm_num
      · exact ⟨j, Finset.mem_univ _, by norm_num [hj]⟩
    _ = _ := by simp

theorem crossingWeight_sum_lt [Nonempty I] (H : Matrix I J Bit)
    (hrank : H.rank = Fintype.card I) :
    (∑ u : Bits I, crossingWeight H u) <
      (Fintype.card (Bits I) : ℝ) * (256 : ℝ)^Fintype.card J := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let u : Bits I := Pi.single i 1
  have hu : u ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp [u] at hi
  have hcode : codeWord H u ≠ 0 := by
    intro h
    apply hu
    apply codeWord_injective_of_rank H hrank
    simpa only [codeWord_zero] using h
  have hsum : (∑ v : Bits I, crossingWeight H v) <
      ∑ _v : Bits I, (256 : ℝ)^Fintype.card J := by
    apply Finset.sum_lt_sum (fun v _ => crossingWeight_le H v)
    exact ⟨u, Finset.mem_univ _, crossingWeight_lt_of_nonzero H u hcode⟩
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum

/-- The actual matrix crossing coefficients differ, with the contrast
derived from the full-rank code rather than assumed. -/
theorem crossingSum_trace_ne [Nonempty I] (H : Matrix I J Bit)
    (hrank : H.rank = Fintype.card I) :
    Matrix.trace (crossingSum H false * crossingSum H false) ≠
      Matrix.trace (crossingSum H true * crossingSum H true) := by
  rw [crossingSum_trace_mul H hrank, crossingSum_trace_mul H hrank]
  simp only [and_self, if_true, Bool.true_eq_false, if_false]
  intro heq
  have heq' : (Fintype.card (Bits I) : ℝ) * (256 : ℝ)^Fintype.card J =
      ∑ u : Bits I, crossingWeight H u := by
    exact_mod_cast heq
  exact (ne_of_lt (crossingWeight_sum_lt H hrank)) heq'.symm

end Extensions.ObservationCrossingMomentCoefficient
