import Extensions.ObservationCodedStates
import Extensions.ObservationFourPartyMarginals

/-!
# The labelled coded states on the explicit four-laboratory basis

The label is part of laboratory C.  These are the same matrices as the
retained-system/helper construction, transported through a displayed basis
equivalence.  The primary marginal identities keep the entire label register
whenever C is retained.
-/

open Finset Matrix
open scoped Classical ComplexOrder
noncomputable section

namespace Extensions.ObservationCodedLabels

open ObservationCodedOperators ObservationCodedDensity ObservationCodedStates
open ObservationPermutation ObservationComparison ObservationLabelStates

variable {I J L : Type*} [Fintype I] [Fintype J]

abbrev LabelCoreIndex (I J L : Type*) :=
  (Bits I × Bits I) × ((L × Helper J) × Helper J)

/-- Four laboratories A,B,(label,C),D regroup to retained A,B,D and helper
(label,C), exactly as in the actual Haar average. -/
def labelCorePack : LabelCoreIndex I J L ≃ (Retained I J × (L × Helper J)) where
  toFun x := ((x.1, x.2.2), x.2.1)
  invFun x := (x.1.1, (x.2, x.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual labelled state with an arbitrary assignment of core types. -/
def labelledCore (H : Matrix I J Bit) (p : L → ℂ) (c : L → Bool) :
    Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ :=
  (labelState p c (codedPair H)).submatrix labelCorePack labelCorePack

theorem labelledCore_apply (H : Matrix I J Bit) (p : L → ℂ) (c : L → Bool)
    (x y : LabelCoreIndex I J L) :
    labelledCore H p c x y =
      if x.2.1.1 = y.2.1.1 then
        p x.2.1.1 * codedCore H (!(c x.2.1.1))
          (x.1, (x.2.1.2, x.2.2)) (y.1, (y.2.1.2, y.2.2)) else 0 := rfl

/-- The actual marginal after discarding all of laboratory C, including its
label and its flag/data quantum register. -/
def discardLabelC [Fintype L]
    (W : Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ) :
    Matrix (Retained I J) (Retained I J) ℂ :=
  fun x y => ∑ lc : L × Helper J, W (x.1, (lc, x.2)) (y.1, (lc, y.2))

/-- The actual marginal after discarding D; laboratory C retains its label. -/
def discardLabelD (W : Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ) :
    Matrix ((Bits I × Bits I) × (L × Helper J))
      ((Bits I × Bits I) × (L × Helper J)) ℂ :=
  fun x y => ∑ d : Helper J, W (x.1, (x.2, d)) (y.1, (y.2, d))

theorem core_discardC_eq (H : Matrix I J Bit) (t s : Bool) :
    discardC (codedCore H t) = discardC (codedCore H s) := by
  cases t <;> cases s
  · rfl
  · exact codedCore_discardC H
  · exact (codedCore_discardC H).symm
  · rfl

theorem core_discardD_eq (H : Matrix I J Bit) (t s : Bool) :
    discardD (codedCore H t) = discardD (codedCore H s) := by
  cases t <;> cases s
  · rfl
  · exact codedCore_discardD H
  · exact (codedCore_discardD H).symm
  · rfl

theorem labelledCore_discardA (H : Matrix I J Bit) (p : L → ℂ) (c c' : L → Bool) :
    discardA (labelledCore H p c) = discardA (labelledCore H p c') := by
  ext ⟨b, ⟨⟨l, h⟩, d⟩⟩ ⟨b', ⟨⟨l', h'⟩, d'⟩⟩
  by_cases hl : l = l'
  · subst l'
    simp only [discardA, labelledCore_apply, ite_true, ← Finset.mul_sum]
    exact congrArg (fun M => p l * M (b, (h, d)) (b', (h', d')))
      (codedCore_discardA H (!(c l)) (!(c' l)))
  · simp [discardA, labelledCore_apply, hl]

theorem labelledCore_discardB (H : Matrix I J Bit) (p : L → ℂ) (c c' : L → Bool) :
    discardB (labelledCore H p c) = discardB (labelledCore H p c') := by
  ext ⟨a, ⟨⟨l, h⟩, d⟩⟩ ⟨a', ⟨⟨l', h'⟩, d'⟩⟩
  by_cases hl : l = l'
  · subst l'
    simp only [discardB, labelledCore_apply, ite_true, ← Finset.mul_sum]
    exact congrArg (fun M => p l * M (a, (h, d)) (a', (h', d')))
      (codedCore_discardB H (!(c l)) (!(c' l)))
  · simp [discardB, labelledCore_apply, hl]

theorem labelledCore_discardC [Fintype L]
    (H : Matrix I J Bit) (p : L → ℂ) (c c' : L → Bool) :
    discardLabelC (labelledCore H p c) = discardLabelC (labelledCore H p c') := by
  ext x y
  simp only [discardLabelC, Fintype.sum_prod_type, labelledCore_apply, ite_true]
  apply Finset.sum_congr rfl
  intro l _
  simpa only [discardC, Finset.mul_sum] using
    congrArg (fun M => p l * M x y) (core_discardC_eq H (!(c l)) (!(c' l)))

theorem labelledCore_discardD (H : Matrix I J Bit) (p : L → ℂ) (c c' : L → Bool) :
    discardLabelD (labelledCore H p c) = discardLabelD (labelledCore H p c') := by
  ext ⟨⟨a, b⟩, ⟨l, h⟩⟩ ⟨⟨a', b'⟩, ⟨l', h'⟩⟩
  by_cases hl : l = l'
  · subst l'
    simp only [discardLabelD, labelledCore_apply, ite_true, ← Finset.mul_sum]
    exact congrArg (fun M => p l * M ((a, b), h) ((a', b'), h'))
      (core_discardD_eq H (!(c l)) (!(c' l)))
  · simp [discardLabelD, labelledCore_apply, hl]

/-- Every proper-subset reduced matrix agrees, including subsets retaining
the label at C and the empty subset. These are literal finite partial traces. -/
theorem labelledCore_all_proper_reductions [Fintype L]
    (H : Matrix I J Bit) (p : L → ℂ) (c c' : L → Bool) :
    ∀ S : Finset (Fin 4), S ≠ Finset.univ →
      ObservationFourPartyMarginals.reduction S (labelledCore H p c) =
        ObservationFourPartyMarginals.reduction S (labelledCore H p c') :=
  ObservationFourPartyMarginals.all_proper_reductions_eq _ _
    (labelledCore_discardA H p c c') (labelledCore_discardB H p c c')
    (labelledCore_discardC H p c c') (labelledCore_discardD H p c c')

/-- The two sources on the four-party basis, with the positive rational
labels carrying type zero in the plus state. -/
def rationalCorePlus (H : Matrix I J Bit) (R k : ℕ) :
    Matrix (LabelCoreIndex I J (Tag R k)) (LabelCoreIndex I J (Tag R k)) ℂ :=
  labelledCore H (fun l : Tag R k => (tagProb l : ℂ)) choice

def rationalCoreMinus (H : Matrix I J Bit) (R k : ℕ) :
    Matrix (LabelCoreIndex I J (Tag R k)) (LabelCoreIndex I J (Tag R k)) ℂ :=
  labelledCore H (fun l : Tag R k => (tagProb l : ℂ)) (fun l => !choice l)

theorem rationalCorePlus_posSemidef (H : Matrix I J Bit) {R k : ℕ} (hR : 1 < R) :
    (rationalCorePlus H R k).PosSemidef :=
  (coded_haar_blindness H hR).1.submatrix _

theorem rationalCoreMinus_posSemidef (H : Matrix I J Bit) {R k : ℕ} (hR : 1 < R) :
    (rationalCoreMinus H R k).PosSemidef :=
  (coded_haar_blindness H hR).2.2.1.submatrix _

theorem rationalCorePlus_trace (H : Matrix I J Bit) {R k : ℕ} (hR : 1 < R) :
    Matrix.trace (rationalCorePlus H R k) = 1 := by
  have hr : Matrix.trace (rationalCorePlus H R k) =
      Matrix.trace (taggedPlus R k (codedPair H)) :=
    Equiv.sum_comp labelCorePack (fun x => taggedPlus R k (codedPair H) x x)
  exact hr.trans (coded_haar_blindness H hR).2.1

theorem rationalCoreMinus_trace (H : Matrix I J Bit) {R k : ℕ} (hR : 1 < R) :
    Matrix.trace (rationalCoreMinus H R k) = 1 := by
  have hr : Matrix.trace (rationalCoreMinus H R k) =
      Matrix.trace (taggedMinus R k (codedPair H)) :=
    Equiv.sum_comp labelCorePack (fun x => taggedMinus R k (codedPair H) x x)
  exact hr.trans (coded_haar_blindness H hR).2.2.2.1

theorem rationalCore_charpoly (H : Matrix I J Bit) (R k : ℕ)
    [DecidableEq (Tag R k)] :
    (rationalCorePlus H R k).charpoly = (rationalCoreMinus H R k).charpoly := by
  have hp := Matrix.charpoly_reindex labelCorePack.symm (taggedPlus R k (codedPair H))
  have hm := Matrix.charpoly_reindex labelCorePack.symm (taggedMinus R k (codedPair H))
  exact hp.trans ((codedLabel_charpoly H R k).trans hm.symm)

/-- Regroup the same four-laboratory matrix for a unitary acting on the
whole enlarged C laboratory, with A,B,D retained in full. -/
def helperView (W : Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ) :
    Matrix (Retained I J × (L × Helper J)) (Retained I J × (L × Helper J)) ℂ :=
  W.submatrix labelCorePack.symm labelCorePack.symm

theorem helperView_rationalCorePlus (H : Matrix I J Bit) (R k : ℕ) :
    helperView (rationalCorePlus H R k) = taggedPlus R k (codedPair H) := rfl

theorem helperView_rationalCoreMinus (H : Matrix I J Bit) (R k : ℕ) :
    helperView (rationalCoreMinus H R k) = taggedMinus R k (codedPair H) := rfl

/-- The same explicit four-laboratory sources are physical, globally
isospectral, equal on every proper subsystem, and blind through the stated
copy order under a persistent unknown unitary on the entire C laboratory.

The only input data are an arbitrary finite binary code and R>1.  No physical
state, common marginal, code-representation, spectrum, or Haar premise is
supplied.  Strict first difference and Bell-conversion optimality are separate
claims and are not part of this theorem. -/
theorem coded_fourLab_geometry_blindness (H : Matrix I J Bit)
    {R k : ℕ} (hR : 1 < R) :
    (rationalCorePlus H R k).PosSemidef ∧
    Matrix.trace (rationalCorePlus H R k) = 1 ∧
    (rationalCoreMinus H R k).PosSemidef ∧
    Matrix.trace (rationalCoreMinus H R k) = 1 ∧
    (rationalCorePlus H R k).charpoly = (rationalCoreMinus H R k).charpoly ∧
    (∀ S : Finset (Fin 4), S ≠ Finset.univ →
      ObservationFourPartyMarginals.reduction S (rationalCorePlus H R k) =
        ObservationFourPartyMarginals.reduction S (rationalCoreMinus H R k)) ∧
    ∀ (m : ℕ), m ≤ k →
      ObservationTensorHaar.jointTwirl (I := Fin m) (helperView (rationalCorePlus H R k)) =
        ObservationTensorHaar.jointTwirl (I := Fin m)
          (helperView (rationalCoreMinus H R k)) := by
  refine ⟨rationalCorePlus_posSemidef H hR, rationalCorePlus_trace H hR,
    rationalCoreMinus_posSemidef H hR, rationalCoreMinus_trace H hR,
    rationalCore_charpoly H R k, ?_, ?_⟩
  · exact labelledCore_all_proper_reductions H _ _ _
  · intro m hm
    rw [helperView_rationalCorePlus, helperView_rationalCoreMinus]
    exact (coded_haar_blindness H hR).2.2.2.2.2 m hm

#print axioms Extensions.ObservationCodedLabels.coded_fourLab_geometry_blindness

end Extensions.ObservationCodedLabels
