import Extensions.ObservationCrossingMomentBlocks
import Extensions.ObservationCodedLabels

/-!
# Open crossing contractions of the actual coded and labelled states

The normalization and the label powers are derived from the matrix entries.
-/

open Matrix Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationCrossingMomentStates

open ObservationCodedOperators ObservationCodedStates ObservationCodedLabels
open ObservationCrossingMomentOperators ObservationCrossingMomentTrace
open ObservationCrossingMomentBlocks

variable {I J L : Type*} [Fintype I] [Fintype J]

def coreScalar (I J : Type*) [Fintype I] [Fintype J] : ℂ :=
  ((Fintype.card (Bits I) : ℂ) * (Fintype.card (Helper J × Helper J) : ℂ))⁻¹

def crossingScalar (I J : Type*) [Fintype I] [Fintype J] : ℂ :=
  coreScalar I J ^ 2 * (Fintype.card (Bits I) : ℂ)

private theorem core_entry_product (H : Matrix I J Bit) (t : Bool)
    (a b a' b' : Bits I) (c c' : Helper J) (x y : Helper J × Helper J) :
    groupThreeView (codedCore H t) (((a,b),c),x.1) (((a',b'),c'),y.1) *
      groupThreeView (codedCore H t) (((a',b'),c'),x.2) (((a,b),c),y.2) =
    if a = b then if a' = b' then
      coreScalar I J ^ 2 *
        (codedMatrix H t (a+a') (c,x.1) (c',y.1) *
          codedMatrix H t (a+a') (c',x.2) (c,y.2)) else 0 else 0 := by
  simp only [groupThreeView, Matrix.reindex, Matrix.submatrix,
    groupThree, Equiv.coe_fn_mk, Equiv.symm_mk, Matrix.of_apply, codedCore_apply]
  by_cases hab : a = b <;> by_cases hab' : a' = b'
  · simp only [hab, hab', and_self, ite_true, coreScalar]
    rw [add_comm b' b]
    ring
  · simp [hab, hab']
  · simp [hab, hab']
  · simp [hab, hab']

theorem pairTrace_codedCore (H : Matrix I J Bit) (t : Bool) :
    pairTrace (groupThreeView (codedCore H t)) =
      crossingScalar I J • (∑ u : Bits I, pairTrace (codedMatrix H t u)) := by
  ext x y
  simp only [pairTrace, Fintype.sum_prod_type]
  simp_rw [core_entry_product]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, mem_univ, ite_true]
  simp_rw [← Finset.mul_sum]
  change coreScalar I J ^ 2 *
      (∑ a : Bits I, ∑ c : Helper J, ∑ a' : Bits I, ∑ c' : Helper J,
        codedMatrix H t (a + a') (c,x.1) (c',y.1) *
          codedMatrix H t (a + a') (c',x.2) (c,y.2)) = _
  have hsum : (∑ a : Bits I, ∑ c : Helper J, ∑ a' : Bits I, ∑ c' : Helper J,
        codedMatrix H t (a + a') (c,x.1) (c',y.1) *
          codedMatrix H t (a + a') (c',x.2) (c,y.2)) =
      (Fintype.card (Bits I) : ℂ) *
        (∑ u : Bits I, pairTrace (codedMatrix H t u) x y) := by
    calc
      _ = ∑ a : Bits I, ∑ c : Helper J, ∑ u : Bits I, ∑ c' : Helper J,
          codedMatrix H t u (c,x.1) (c',y.1) *
            codedMatrix H t u (c',x.2) (c,y.2) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro c _
        exact Equiv.sum_comp (Equiv.addLeft a) (fun u : Bits I =>
          ∑ c' : Helper J, codedMatrix H t u (c,x.1) (c',y.1) *
            codedMatrix H t u (c',x.2) (c,y.2))
      _ = _ := by
        simp only [Finset.sum_const, card_univ, nsmul_eq_mul]
        congr 1
        rw [Finset.sum_comm]
        rfl
  rw [hsum]
  simp [crossingScalar, Matrix.smul_apply, Matrix.sum_apply, mul_assoc]

def labelLeft {A B C L : Type*} : ((A × B) × (L × C)) ≃ (L × ((A × B) × C)) where
  toFun x := (x.2.1,(x.1,x.2.2))
  invFun x := (x.2.1,(x.1,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem labelledCore_as_cycleBlock (H : Matrix I J Bit) (p : L → ℂ) (c : L → Bool) :
    leftReindex labelLeft (groupThreeView (labelledCore H p c)) =
      cycleLabelBlock p (fun l => groupThreeView (codedCore H (!(c l)))) := by
  ext x y
  rfl

theorem pairTraceWith_labelledCore [Fintype L]
    (H : Matrix I J Bit) (p q : L → ℂ) (c : L → Bool) :
    pairTraceWith (groupThreeView (labelledCore H p c))
        (groupThreeView (labelledCore H q c)) =
      crossingScalar I J •
        (∑ l, (p l * q l) • (∑ u : Bits I, pairTrace (codedMatrix H (!(c l)) u))) := by
  rw [← pairTraceWith_reindexLeft labelLeft, labelledCore_as_cycleBlock,
    labelledCore_as_cycleBlock, pairTraceWith_labelBlock]
  simp_rw [pairTrace_codedCore]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [smul_smul]
  rw [mul_comm]

end Extensions.ObservationCrossingMomentStates
