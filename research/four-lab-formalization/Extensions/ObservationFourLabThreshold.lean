import Extensions.ObservationCodedLabels
import Extensions.ObservationCodedObservation
import Extensions.ObservationLabelWitness
import Extensions.ObservationLocalFrames
import Extensions.ObservationHermitianWitness

/-!
# Exact observation thresholds for the same coded four-laboratory states

The states in this endpoint are the explicit coded density matrices, with
the rational orthogonal label included in laboratory C.  All lower-order
equalities and the first higher-order difference refer to those same
matrices.  The lower-order experiment averages a persistent unknown unitary
on the whole enlarged C laboratory.  The higher-order experiment averages
independent persistent unitaries at all four laboratories.
-/

open Finset Matrix
open scoped Classical ComplexOrder
noncomputable section

namespace Extensions.ObservationFourLabThreshold

open ObservationCodedOperators ObservationCodedStates ObservationCodedLabels
open ObservationCodedObservation ObservationFourContraction
open ObservationLabelWitness ObservationLocalFrames ObservationComparison
open ObservationHermitianWitness

variable {I J L : Type*} [Fintype I] [Fintype J]

/-- The label-lifting calculation and the physical coded construction use
exactly the same four-party matrix, with positive labels selecting type zero. -/
theorem labelledCore_eq_fourLabelState (H : Matrix I J Bit)
    (p : L → ℂ) (c : L → Bool) :
    labelledCore H p c = fourLabelState p c (fun b => codedCore H (!b)) := rfl

/-- The first higher-order permutation contraction differs for the actual
labelled coded states.  Full row rank supplies strictness of the core overlap
coefficient; the rational label moment and full C cycle are proved internally. -/
theorem coded_rational_contraction_ne [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    {R : ℕ} (hR : 1 < R) (r : ℕ) :
    fourContraction (rationalCorePlus H R (r+3))
        (terminalPerm r) (terminalPerm r) (finRotate (r+4)) (finRotate (r+4)).symm ≠
      fourContraction (rationalCoreMinus H R (r+3))
        (terminalPerm r) (terminalPerm r) (finRotate (r+4)) (finRotate (r+4)).symm := by
  apply fourContraction_rational_finRotate_ne hR r
    (fun b => codedCore H (!b)) (terminalPerm r) (terminalPerm r)
    (finRotate (r+4)).symm
  exact Ne.symm (coreWitness_ne H hrank r)

/-- Distinction survives averaging four independent unknown frames, each
acting collectively on every copy of its entire laboratory. -/
theorem coded_rational_fourTwirl_ne [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    {R : ℕ} (hR : 1 < R) (r : ℕ) :
    fourTwirl (M := Fin (r+4)) (rationalCorePlus H R (r+3)) ≠
      fourTwirl (M := Fin (r+4)) (rationalCoreMinus H R (r+3)) := by
  exact fourTwirl_ne_of_contraction_ne _ _
    (terminalPerm r) (terminalPerm r) (finRotate (r+4)) (finRotate (r+4)).symm
    (coded_rational_contraction_ne H hrank hR r)

/-- End-to-end observation part of the four-laboratory construction, for
every k≥3 and the same explicit pair of physical matrices throughout.

No density, marginal, spectrum, cycle-evaluation, invariant-completeness,
integrability, Haar-equality, or supplied witness-gap premise remains. The
input code has actual full row rank and at least one terminal bit. This
theorem does not assert an optimal low-source LOCC fidelity or the optimal
real-label dimension bound. -/
theorem coded_fourLab_threshold [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    {R k : ℕ} (hR : 1 < R) (hk : 3 ≤ k) :
    (rationalCorePlus H R k).PosSemidef ∧
    Matrix.trace (rationalCorePlus H R k) = 1 ∧
    (rationalCoreMinus H R k).PosSemidef ∧
    Matrix.trace (rationalCoreMinus H R k) = 1 ∧
    (rationalCorePlus H R k).charpoly = (rationalCoreMinus H R k).charpoly ∧
    (∀ S : Finset (Fin 4), S ≠ Finset.univ →
      ObservationFourPartyMarginals.reduction S (rationalCorePlus H R k) =
        ObservationFourPartyMarginals.reduction S (rationalCoreMinus H R k)) ∧
    (∀ m : ℕ, m ≤ k →
      ObservationTensorHaar.jointTwirl (I := Fin m) (helperView (rationalCorePlus H R k)) =
        ObservationTensorHaar.jointTwirl (I := Fin m)
          (helperView (rationalCoreMinus H R k))) ∧
    fourTwirl (M := Fin (k+1)) (rationalCorePlus H R k) ≠
      fourTwirl (M := Fin (k+1)) (rationalCoreMinus H R k) := by
  rcases coded_fourLab_geometry_blindness H hR with
    ⟨hp, ht, hm, hu, hs, hred, hblind⟩
  refine ⟨hp, ht, hm, hu, hs, hred, hblind, ?_⟩
  have he : k = (k-3)+3 := by omega
  rw [he]
  exact coded_rational_fourTwirl_ne H hrank hR (k-3)

/-- The Hermitian observable at `r+4` copies, with the same actual coded
states carrying labels cancelling through `r+3`. -/
theorem coded_rational_hermitian_witness [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    {R : ℕ} (hR : 1 < R) (r : ℕ) :
    ∃ O : Matrix
        (Grouped (Fin (r+4)) (Bits I) (Bits I) (Tag R (r+3) × Helper J) (Helper J))
        (Grouped (Fin (r+4)) (Bits I) (Bits I) (Tag R (r+3) × Helper J) (Helper J)) ℂ,
      O.IsHermitian ∧
      (∀ U : Frames (Bits I) (Bits I) (Tag R (r+3) × Helper J) (Helper J),
        Commute O (frameMatrix U)) ∧
      (Matrix.trace (O * fourTwirl (rationalCorePlus H R (r+3)))).re ≠
        (Matrix.trace (O * fourTwirl (rationalCoreMinus H R (r+3)))).re := by
  have hdec : instDecidableEqFin (r+4) =
      (fun a b : Fin (r+4) => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  rw [hdec]
  exact hermitian_witness_of_contraction_ne
    (M := Fin (r+4)) (A := Bits I) (B := Bits I)
    (C := Tag R (r+3) × Helper J) (D := Helper J)
    (rationalCorePlus H R (r+3)) (rationalCoreMinus H R (r+3))
    (rationalCorePlus_posSemidef H (k := r+3) hR).isHermitian
    (rationalCoreMinus_posSemidef H (k := r+3) hR).isHermitian
    (terminalPerm r) (terminalPerm r)
    (finRotate (r+4)) (finRotate (r+4)).symm
    (coded_rational_contraction_ne H hrank hR r)


/-- The first higher-order difference is witnessed by an actual Hermitian
observable with distinct real expectations, invariant under every independent
collective local frame.  This makes no fixed-error sample claim. -/
theorem coded_fourLab_hermitian_witness [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    {R k : ℕ} (hR : 1 < R) (hk : 3 ≤ k) :
    ∃ O : Matrix
        (Grouped (Fin (k+1)) (Bits I) (Bits I) (Tag R k × Helper J) (Helper J))
        (Grouped (Fin (k+1)) (Bits I) (Bits I) (Tag R k × Helper J) (Helper J)) ℂ,
      O.IsHermitian ∧
      (∀ U : Frames (Bits I) (Bits I) (Tag R k × Helper J) (Helper J),
        Commute O (frameMatrix U)) ∧
      (Matrix.trace (O * fourTwirl (rationalCorePlus H R k))).re ≠
        (Matrix.trace (O * fourTwirl (rationalCoreMinus H R k))).re := by
  have he : k = (k-3)+3 := by omega
  rw [he]
  exact coded_rational_hermitian_witness H hrank hR (k-3)

#print axioms Extensions.ObservationFourLabThreshold.coded_fourLab_threshold
#print axioms Extensions.ObservationFourLabThreshold.coded_fourLab_hermitian_witness

end Extensions.ObservationFourLabThreshold
