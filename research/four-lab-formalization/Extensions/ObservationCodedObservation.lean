import Extensions.ObservationCodedStates
import Extensions.ObservationCodedRank
import Extensions.ObservationFourContraction

/-!
# Actual four-laboratory opposing-cycle witness

The scalar computed here is the literal permutation contraction of the same
coded density matrix used by the physical construction and Haar-blindness
theorem. The two terminal permutations exchange the first two pairs of
copies, while C and D carry opposing full cycles.
-/

open Finset Matrix
open scoped Classical
noncomputable section

namespace Extensions.ObservationCodedObservation

open ObservationCodedOperators ObservationCodedStates ObservationCodedWitness
open ObservationCodedRank ObservationFourContraction

private def pairSwapIndex (r : ℕ) : Fin (r+4) → Fin (r+4) :=
  Fin.cons (Fin.succ (0 : Fin (r+3)))
    (Fin.cons (0 : Fin (r+4))
      (Fin.cons (Fin.succ (Fin.succ (Fin.succ (0 : Fin (r+1)))))
        (Fin.cons (Fin.succ (Fin.succ (0 : Fin (r+2))))
          (fun i : Fin r => i.succ.succ.succ.succ))))

/-- Exchange the first two pairs and fix every later copy. -/
def terminalPerm (r : ℕ) : Equiv.Perm (Fin (r+4)) where
  toFun := pairSwapIndex r
  invFun := pairSwapIndex r
  left_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun l => ?_) k
        · rfl
        · refine Fin.cases ?_ (fun h => ?_) l <;> rfl
  right_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun l => ?_) k
        · rfl
        · refine Fin.cases ?_ (fun h => ?_) l <;> rfl

variable {I J : Type*} [Fintype I] [Fintype J]

def wordFour {G : Type*} (r : ℕ) (a b c d : G) (z : Fin r → G) : Fin (r+4) → G :=
  Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d z)))

/-- The literal full-state witness on `r+4` copies. -/
def coreWitness (H : Matrix I J Bit) (t : Bool) (r : ℕ) : ℂ :=
  fourContraction (codedCore H t) (terminalPerm r) (terminalPerm r)
    (finRotate (r+4)) (finRotate (r+4)).symm

theorem coded_difference_slots (H : Matrix I J Bit) (t : Bool) (r : ℕ)
    (a b c d : Bits I) (z : Fin r → Bits I) :
    (fun i : Fin (r+4) => codedMatrix H t
      (wordFour r a b c d z i + wordFour r a b c d z (terminalPerm r i))) =
      witnessSlots r (codedMatrix H t (a+b)) (codedMatrix H t (c+d)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) j
    · change codedMatrix H t (b+a) = codedMatrix H t (a+b)
      rw [add_comm]
    · refine Fin.cases ?_ (fun l => ?_) k
      · rfl
      · refine Fin.cases ?_ (fun h => ?_) l
        · change codedMatrix H t (d+c) = codedMatrix H t (c+d)
          rw [add_comm]
        · change codedMatrix H t (z h + z h) = 1
          rw [bits_add_self, codedMatrix_zero]

private theorem core_product_eq (H : Matrix I J Bit) (t : Bool) (r : ℕ)
    (a b : Fin (r+4) → Bits I) (h : Fin (r+4) → Helper J×Helper J) :
    (∏ i : Fin (r+4), codedCore H t ((a i,b i),h i)
      ((a (terminalPerm r i),b (terminalPerm r i)),
        ((h (finRotate (r+4) i)).1,(h ((finRotate (r+4)).symm i)).2))) =
      if b = a then
        (((Fintype.card (Bits I) : ℂ) *
          (Fintype.card (Helper J×Helper J) : ℂ))⁻¹) ^ (r+4) *
          cycleTensor (fun i => codedMatrix H t (a i + a (terminalPerm r i))) h
            (opposingCycleShuffle (r+4) h)
      else 0 := by
  by_cases hab : b = a
  · subst b
    simp only [codedCore_apply, and_self, ite_true, prod_mul_distrib,
      prod_const, card_univ, Fintype.card_fin]
    rfl
  · rw [if_neg hab]
    have hex : ∃ i, b i ≠ a i := by
      by_contra hn
      push Not at hn
      exact hab (funext hn)
    obtain ⟨i,hi⟩ := hex
    apply prod_eq_zero (mem_univ i)
    simp [codedCore_apply, Ne.symm hi]

/-- Terminal orthogonality leaves the uniform sum over the actual helper
word, with its exact density normalization. -/
theorem coreWitness_eq_helper_sum (H : Matrix I J Bit) (t : Bool) (r : ℕ) :
    coreWitness H t r =
      (((Fintype.card (Bits I) : ℂ) *
        (Fintype.card (Helper J×Helper J) : ℂ))⁻¹) ^ (r+4) *
      ∑ a : Fin (r+4) → Bits I,
        opposingCycle (fun i => codedMatrix H t (a i+a (terminalPerm r i))) := by
  rw [coreWitness, fourContraction_eq_sum_ABH]
  simp_rw [core_product_eq]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [← mul_sum, opposingCycle]
  apply congrArg (fun z : ℂ =>
    (((Fintype.card (Bits I) : ℂ) *
      (Fintype.card (Helper J×Helper J) : ℂ))⁻¹) ^ (r+4) * z)
  apply Finset.sum_congr (Finset.ext fun x => by simp only [Finset.mem_univ])
  intro a _
  apply Finset.sum_congr (Finset.ext fun x => by simp only [Finset.mem_univ])
  intro h _
  rfl

def helperWord (H : Matrix I J Bit) (t : Bool) (r : ℕ)
    (a : Fin (r+4) → Bits I) : ℂ :=
  opposingCycle (fun i => codedMatrix H t (a i+a (terminalPerm r i)))

theorem helperWord_wordFour (H : Matrix I J Bit) (t : Bool) (r : ℕ)
    (a b c d : Bits I) (z : Fin r → Bits I) :
    helperWord H t r (wordFour r a b c d z) =
      opposingCycle (witnessSlots r (codedMatrix H t (a+b)) (codedMatrix H t (c+d))) := by
  unfold helperWord
  rw [coded_difference_slots]

theorem helperWord_zero (H : Matrix I J Bit) (r : ℕ) (a : Fin (r+4) → Bits I) :
    helperWord H false r a = (16 : ℂ) ^ Fintype.card J := by
  cases a using Fin.consCases with
  | cons a0 a1 =>
    cases a1 using Fin.consCases with
    | cons a1 a2 =>
      cases a2 using Fin.consCases with
      | cons a2 a3 =>
        cases a3 using Fin.consCases with
        | cons a3 z =>
          change helperWord H false r (wordFour r a0 a1 a2 a3 z) = _
          rw [helperWord_wordFour, coded_opposingCycle_zero]

theorem helperWord_one_wordFour (H : Matrix I J Bit) (r : ℕ)
    (a b c d : Bits I) (z : Fin r → Bits I) :
    helperWord H true r (wordFour r a b c d z) =
      (16 : ℂ) ^ Fintype.card J *
        4 ^ overlap (codeWord H (a+b)) (codeWord H (c+d)) := by
  rw [helperWord_wordFour, coded_opposingCycle_one]

theorem helper_pair_card : Fintype.card (Helper J×Helper J) = 16 ^ Fintype.card J := by
  simp only [Helper, LocalHelper, Fintype.card_prod, Fintype.card_fun, ZMod.card]
  rw [← mul_pow]
  norm_num

private theorem sum_add_translate (a : Bits I) (f : Bits I → ℂ) :
    (∑ b : Bits I, f (a+b)) = ∑ b : Bits I, f b :=
  Equiv.sum_comp (Equiv.addLeft a) f

theorem sum_two_binary_pairs (f : Bits I → Bits I → ℂ) :
    (∑ a : Bits I, ∑ b : Bits I, ∑ c : Bits I, ∑ d : Bits I, f (a+b) (c+d)) =
      (Fintype.card (Bits I) : ℂ)^2 * ∑ u : Bits I, ∑ v : Bits I, f u v := by
  simp_rw [sum_add_translate]
  simp only [sum_const, nsmul_eq_mul, card_univ]
  simp only [← mul_sum]
  have h (a : Bits I) : (∑ b : Bits I, ∑ v : Bits I, f (a+b) v) =
      ∑ u : Bits I, ∑ v : Bits I, f u v :=
    sum_add_translate a (fun u => ∑ v : Bits I, f u v)
  simp_rw [h]
  simp [pow_two, mul_assoc]

theorem helperWord_sum_one (H : Matrix I J Bit) (r : ℕ) :
    (∑ a : Fin (r+4) → Bits I, helperWord H true r a) =
      (Fintype.card (Bits I) : ℂ)^(r+2) * (16 : ℂ)^Fintype.card J *
        ∑ u : Bits I, ∑ v : Bits I, (4 : ℂ)^overlap (codeWord H u) (codeWord H v) := by
  rw [sum_fin_cons (r+3)]
  simp_rw [sum_fin_cons (r+2), sum_fin_cons (r+1), sum_fin_cons r]
  change (∑ a : Bits I, ∑ b : Bits I, ∑ c : Bits I, ∑ d : Bits I,
    ∑ z : Fin r → Bits I, helperWord H true r (wordFour r a b c d z)) = _
  simp_rw [helperWord_one_wordFour]
  have hc : Fintype.card (Fin r → Bits I) = Fintype.card (Bits I)^r := by
    rw [Fintype.card_fun, Fintype.card_fin]
  simp only [sum_const, nsmul_eq_mul, card_univ, hc, Nat.cast_pow]
  simp only [← mul_sum]
  rw [sum_two_binary_pairs (fun u v => (4 : ℂ)^overlap (codeWord H u) (codeWord H v))]
  rw [pow_add]
  ring

private theorem normalize_zero (d L : ℂ) (hd : d ≠ 0) (hL : L ≠ 0) (r : ℕ) :
    ((d*L)⁻¹)^(r+4) * (d^(r+4)*L) = (L^(r+3))⁻¹ := by
  rw [inv_pow]
  field_simp [hd, hL, pow_add]
  ring

private theorem normalize_one (d L S : ℂ) (hd : d ≠ 0) (hL : L ≠ 0) (r : ℕ) :
    ((d*L)⁻¹)^(r+4) * (d^(r+2)*L*S) = (L^(r+3))⁻¹ * (S/d^2) := by
  rw [inv_pow]
  field_simp [hd, hL, pow_add]
  ring

/-- The real overlap average has exactly the complex scalar required by
the literal matrix contraction. -/
theorem overlapAverage_complex (H : Matrix I J Bit) :
    (overlapAverage H : ℂ) =
      (∑ u : Bits I, ∑ v : Bits I,
        (4 : ℂ)^overlap (codeWord H u) (codeWord H v)) /
        (Fintype.card (Bits I) : ℂ)^2 := by
  simp [overlapAverage, Fintype.sum_prod_type]

/-- Exact opposing-cycle value for the first actual coded density matrix,
on every `r+4` copies. -/
theorem coreWitness_zero (H : Matrix I J Bit) (r : ℕ) :
    coreWitness H false r =
      ((Fintype.card (Helper J×Helper J) : ℂ)^(r+3))⁻¹ := by
  have hd : (Fintype.card (Bits I) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hL : (Fintype.card (Helper J×Helper J) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hc : Fintype.card (Fin (r+4) → Bits I) = Fintype.card (Bits I)^(r+4) := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hcard : (Fintype.card (Helper J×Helper J) : ℂ) = (16 : ℂ)^Fintype.card J := by
    simp only [helper_pair_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [coreWitness_eq_helper_sum]
  change _ * (∑ a : Fin (r+4) → Bits I, helperWord H false r a) = _
  simp only [helperWord_zero, sum_const, nsmul_eq_mul, card_univ, hc, Nat.cast_pow]
  rw [← hcard]
  exact normalize_zero _ _ hd hL r

/-- Exact opposing-cycle value for the second actual coded density matrix.
The uniform overlap factor is derived from the four terminal labels. -/
theorem coreWitness_one (H : Matrix I J Bit) (r : ℕ) :
    coreWitness H true r =
      ((Fintype.card (Helper J×Helper J) : ℂ)^(r+3))⁻¹ * (overlapAverage H : ℂ) := by
  have hd : (Fintype.card (Bits I) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hL : (Fintype.card (Helper J×Helper J) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hcard : (Fintype.card (Helper J×Helper J) : ℂ) = (16 : ℂ)^Fintype.card J := by
    simp only [helper_pair_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [coreWitness_eq_helper_sum]
  change _ * (∑ a : Fin (r+4) → Bits I, helperWord H true r a) = _
  rw [helperWord_sum_one, ← hcard, overlapAverage_complex]
  exact normalize_one _ _ _ hd hL r

/-- A full-row-rank code with at least one terminal bit gives a strict
contrast of the literal full-state permutation contractions. -/
theorem coreWitness_ne [Nonempty I] (H : Matrix I J Bit)
    (hrank : H.rank = Fintype.card I) (r : ℕ) :
    coreWitness H true r ≠ coreWitness H false r := by
  have hL : (Fintype.card (Helper J×Helper J) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hscale : ((Fintype.card (Helper J×Helper J) : ℂ)^(r+3))⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ hL)
  rw [coreWitness_one, coreWitness_zero]
  intro heq
  have havg : (overlapAverage H : ℂ) = 1 :=
    (mul_left_cancel₀ hscale) (heq.trans (mul_one _).symm)
  have havgR : overlapAverage H = 1 := by exact_mod_cast havg
  exact (ne_of_gt (overlapAverage_gt_one H hrank)) havgR

end Extensions.ObservationCodedObservation
