import Extensions.ObservationCodedOperators
import Extensions.ObservationCodedDensity
import Extensions.ObservationCodedPreparation
import Extensions.ObservationLabelEquivalence
import Extensions.ObservationFourLabBlindness

/-!
# The actual coded four-laboratory density matrices

The flag/data matrices, normalized Gram construction and uniform-bit
preparation are identified here as the same matrices.  The label is placed
at C when applying the persistent-frame observation theorem.
-/

open Finset Matrix
open scoped Classical ComplexOrder
noncomputable section

namespace Extensions.ObservationCodedStates

open ObservationCodedOperators ObservationCodedDensity ObservationCodedPreparation
open ObservationPermutation ObservationComparison ObservationLabelStates
open ObservationFourLabBlindness
open ObservationLabelEquivalence

variable {I J : Type*} [Fintype I] [Fintype J]

abbrev CoreIndex (I J : Type*) := (Bits I × Bits I) × (Helper J × Helper J)
abbrev Retained (I J : Type*) := (Bits I × Bits I) × Helper J

/-- The manuscript's coded core on the actual A,B,C,D basis. -/
def codedCore (H : Matrix I J Bit) (t : Bool) :
    Matrix (CoreIndex I J) (CoreIndex I J) ℂ :=
  coreGram (codedUnitary H t)

/-- Exact Fourier expression for the actual core matrix. -/
theorem codedCore_apply (H : Matrix I J Bit) (t : Bool)
    (a b : CoreIndex I J) :
    codedCore H t a b =
      if a.1.1 = a.1.2 ∧ b.1.1 = b.1.2 then
        ((Fintype.card (Bits I) : ℂ) *
          (Fintype.card (Helper J × Helper J) : ℂ))⁻¹ *
          codedMatrix H t (a.1.1 + b.1.1) a.2 b.2 else 0 := by
  rw [codedCore, coreGram_apply]
  simp only [codedUnitary_val, codedMatrix_mul_star]

/-- The uniform phase-Bell and flag/data-record preparation is precisely
the actual normalized Gram core; no preparation premise is supplied. -/
theorem preparedState_eq_codedCore (H : Matrix I J Bit) (t : Bool) :
    preparedState H t = codedCore H t := by
  ext a b
  rw [preparedState_fourier, codedCore_apply]

theorem codedCore_posSemidef (H : Matrix I J Bit) (t : Bool) :
    (codedCore H t).PosSemidef := coreGram_posSemidef _

theorem codedCore_trace (H : Matrix I J Bit) (t : Bool) :
    Matrix.trace (codedCore H t) = 1 := coreGram_trace _

/-- An explicit global unitary carries either coded core to the other. -/
def codedCoreUnitary (H : Matrix I J Bit) (t s : Bool) :
    Matrix.unitaryGroup (CoreIndex I J) ℂ :=
  coreUnitary (codedUnitary H t) (codedUnitary H s)

theorem codedCore_unitary_conjugation (H : Matrix I J Bit) (t s : Bool) :
    (codedCoreUnitary H t s : Matrix (CoreIndex I J) (CoreIndex I J) ℂ) *
      codedCore H t *
      (codedCoreUnitary H t s : Matrix (CoreIndex I J) (CoreIndex I J) ℂ)ᴴ =
        codedCore H s := coreGram_unitary_conjugation _ _

theorem codedCore_charpoly (H : Matrix I J Bit) (t s : Bool) :
    (codedCore H t).charpoly = (codedCore H s).charpoly := coreGram_charpoly _ _

/-- Actual partial trace discarding helper C, with A,B,D retained. -/
def discardC (W : Matrix (CoreIndex I J) (CoreIndex I J) ℂ) :
    Matrix (Retained I J) (Retained I J) ℂ :=
  fun x y => ∑ c : Helper J, W (x.1, (c, x.2)) (y.1, (c, y.2))

/-- Actual partial trace discarding helper D, with A,B,C retained. -/
def discardD (W : Matrix (CoreIndex I J) (CoreIndex I J) ℂ) :
    Matrix (Retained I J) (Retained I J) ℂ :=
  fun x y => ∑ d : Helper J, W (x.1, (x.2, d)) (y.1, (y.2, d))

theorem codedCore_discardA (H : Matrix I J Bit) (t s : Bool) :
    discardA (codedCore H t) = discardA (codedCore H s) := by
  simp only [codedCore, discardA_coreGram]

theorem codedCore_discardB (H : Matrix I J Bit) (t s : Bool) :
    discardB (codedCore H t) = discardB (codedCore H s) := by
  simp only [codedCore, discardB_coreGram]

theorem codedCore_discardC (H : Matrix I J Bit) :
    discardC (codedCore H false) = discardC (codedCore H true) := by
  ext ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, e⟩
  by_cases hab : a = b ∧ a' = b'
  · simp only [discardC, codedCore_apply, hab, and_self, ite_true, ← Finset.mul_sum]
    rw [codedMatrix_trace_left_eq]
  · simp [discardC, codedCore_apply, hab]

theorem codedCore_discardD (H : Matrix I J Bit) :
    discardD (codedCore H false) = discardD (codedCore H true) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, e⟩
  by_cases hab : a = b ∧ a' = b'
  · simp only [discardD, codedCore_apply, hab, and_self, ite_true, ← Finset.mul_sum]
    rw [codedMatrix_trace_right_eq]
  · simp [discardD, codedCore_apply, hab]

/-- Explicit basis regrouping from retained A,B,D and helper C to A,B,C,D. -/
def corePack : (Retained I J × Helper J) ≃ CoreIndex I J where
  toFun x := (x.1.1, (x.2, x.1.2))
  invFun x := ((x.1, x.2.2), x.2.1)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- The same coded state, in the retained-system/helper order used by twirl. -/
def codedState (H : Matrix I J Bit) (t : Bool) :
    Matrix (Retained I J × Helper J) (Retained I J × Helper J) ℂ :=
  (codedCore H t).submatrix corePack corePack

theorem codedState_eq_reindex (H : Matrix I J Bit) (t : Bool) :
    codedState H t = Matrix.reindex corePack.symm corePack.symm (codedCore H t) := rfl

theorem codedState_posSemidef (H : Matrix I J Bit) (t : Bool) :
    (codedState H t).PosSemidef := (codedCore_posSemidef H t).submatrix _

theorem codedState_trace (H : Matrix I J Bit) (t : Bool) :
    Matrix.trace (codedState H t) = 1 := by
  have hr : Matrix.trace (codedState H t) = Matrix.trace (codedCore H t) := by
    exact Equiv.sum_comp corePack (fun x => codedCore H t x x)
  exact hr.trans (codedCore_trace H t)

theorem codedState_partialTrace (H : Matrix I J Bit) :
    partialTrace (codedState H false) = partialTrace (codedState H true) :=
  codedCore_discardC H

/-- The explicit global core unitary in retained A,B,D and helper C order. -/
def codedStateUnitary (H : Matrix I J Bit) (t s : Bool) :
    Matrix.unitaryGroup (Retained I J × Helper J) ℂ :=
  reindexUnitary corePack.symm (codedCoreUnitary H t s)

theorem codedState_unitary_conjugation (H : Matrix I J Bit) (t s : Bool) :
    (codedStateUnitary H t s :
      Matrix (Retained I J × Helper J) (Retained I J × Helper J) ℂ) *
      codedState H t *
      (codedStateUnitary H t s :
        Matrix (Retained I J × Helper J) (Retained I J × Helper J) ℂ)ᴴ =
        codedState H s := by
  have h := congrArg (Matrix.reindex corePack.symm corePack.symm)
    (codedCore_unitary_conjugation H t s)
  simpa only [reindex_mul, Matrix.conjTranspose_reindex,
    codedStateUnitary, reindexUnitary_val, codedState_eq_reindex] using h

/-- Positive labels carry type zero, as in the manuscript's high-fidelity
orientation. The Boolean choice of the rational-label library is positive. -/
def codedPair (H : Matrix I J Bit) (b : Bool) := codedState H (!b)

/-- An actual label-controlled global unitary exchanges the two rationally
labelled coded states.  This is a global spectrum certificate, not a local
conversion protocol. -/
def codedLabelUnitary (H : Matrix I J Bit) (R k : ℕ) [DecidableEq (Tag R k)] :
    Matrix.unitaryGroup (Retained I J × (Tag R k × Helper J)) ℂ :=
  labelledUnitary (fun l : Tag R k => codedStateUnitary H (!choice l) (choice l))

theorem codedLabel_unitary_conjugation (H : Matrix I J Bit) (R k : ℕ)
    [DecidableEq (Tag R k)] :
    (codedLabelUnitary H R k :
      Matrix (Retained I J × (Tag R k × Helper J))
        (Retained I J × (Tag R k × Helper J)) ℂ) *
      taggedPlus R k (codedPair H) *
      (codedLabelUnitary H R k :
        Matrix (Retained I J × (Tag R k × Helper J))
          (Retained I J × (Tag R k × Helper J)) ℂ)ᴴ =
        taggedMinus R k (codedPair H) := by
  apply labelState_unitary_conjugation
  intro l
  simpa only [codedPair, Bool.not_not] using
    codedState_unitary_conjugation H (!choice l) (choice l)

theorem codedLabel_charpoly (H : Matrix I J Bit) (R k : ℕ)
    [DecidableEq (Tag R k)] :
    (taggedPlus R k (codedPair H)).charpoly =
      (taggedMinus R k (codedPair H)).charpoly :=
  charpoly_eq_of_unitary_conjugation (codedLabelUnitary H R k) _ _
    (codedLabel_unitary_conjugation H R k)

/-- Complete actual-state lower-order blindness for the explicit coded
preparation and rational labels. No positivity, normalization, reduction,
representation or dimension hypothesis remains to be supplied. -/
theorem coded_haar_blindness (H : Matrix I J Bit) {R k : ℕ} (hR : 1 < R) :
    (taggedPlus R k (codedPair H)).PosSemidef ∧
    Matrix.trace (taggedPlus R k (codedPair H)) = 1 ∧
    (taggedMinus R k (codedPair H)).PosSemidef ∧
    Matrix.trace (taggedMinus R k (codedPair H)) = 1 ∧
    partialTrace (taggedPlus R k (codedPair H)) =
      partialTrace (taggedMinus R k (codedPair H)) ∧
    ∀ (m : ℕ), m ≤ k →
      ObservationTensorHaar.jointTwirl (I := Fin m) (taggedPlus R k (codedPair H)) =
      ObservationTensorHaar.jointTwirl (I := Fin m) (taggedMinus R k (codedPair H)) := by
  apply tagged_haar_blindness hR
  · intro b; exact codedState_posSemidef H _
  · intro b; exact codedState_trace H _
  · exact (codedState_partialTrace H).symm

end Extensions.ObservationCodedStates
