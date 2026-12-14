import Extensions.ObservationLabelDensity
import Extensions.ObservationLabelMoments
import Extensions.ObservationTensorHaar

/-!
# Actual persistent-frame blindness of the labelled joint states

This module closes the lower-order observation bridge for the explicit
rational labels in Proposition 69. The average is the canonical normalized
Haar integral on the entire enlarged helper `Tag R k × H`. One helper unitary
is used at every copy, while every other-system index remains open.

This is the generic state construction underlying the four-laboratory result.
It does not assert the coded cores' first opposing-cycle witness, spectral and
proper-marginal identities, or operational Bell-fidelity separation.
-/

open scoped Classical ComplexOrder
noncomputable section

namespace Extensions.ObservationFourLabBlindness

open ObservationPermutation ObservationComparison ObservationLabelStates
open ObservationLabelDensity ObservationLabelMoments ObservationTensorHaar

variable {E H L I : Type*}

/-- Literal signed-power-sum sufficiency for actual joint-state Haar averages
in the stable dimension range. This general-label algebraic theorem retains
its size assumption explicitly; the rational physical theorem below discharges
that assumption for the concrete construction. -/
theorem jointTwirl_labelled_eq_of_signed_moments
    [Fintype I] [Fintype E] [Fintype H] [Fintype L]
    {k : ℕ} (p : L → ℝ) (c : L → Bool)
    (W : Bool → Matrix (E × H) (E × H) ℂ)
    (hred : partialTrace (W false) = partialTrace (W true))
    (hmom : ∀ n : ℕ, 2 ≤ n → n ≤ k →
      (∑ l : L, (if c l then (1 : ℝ) else -1) * p l ^ n) = 0)
    (hcopies : Fintype.card I ≤ k)
    (hdim : Fintype.card I ≤ Fintype.card (L × H)) :
    jointTwirl (I := I) (labelState (fun l => (p l : ℂ)) c W) =
      jointTwirl (I := I) (labelState (fun l => (p l : ℂ)) (fun l => !c l) W) := by
  apply jointTwirl_eq_of_openContractions _ _ hdim
  intro π
  exact openContractions_of_signed_moments p c W hred hmom π hcopies

private theorem tagged_jointTwirl_eq [Fintype I] [Fintype E] [Fintype H]
    {R k : ℕ} (hR : 1 < R) (W : Bool → Matrix (E × H) (E × H) ℂ)
    (htrace : Matrix.trace (W false) = 1)
    (hred : partialTrace (W false) = partialTrace (W true))
    (hcopies : Fintype.card I ≤ k) :
    jointTwirl (I := I) (taggedPlus R k W) =
      jointTwirl (I := I) (taggedMinus R k W) := by
  have hdim : Fintype.card I ≤ Fintype.card (Tag R k × H) :=
    hcopies.trans (tagged_helper_card_ge_of_trace_one (lt_trans Nat.zero_lt_one hR)
      (W false) htrace)
  apply jointTwirl_eq_of_openContractions _ _ hdim
  intro π
  exact tagged_reversal_openContractions R k W hred π hcopies

/-- Actual normalized positive tagged states are Haar-blind through order `k`.

The conclusion refers throughout to the same explicit pair of joint matrices.
Their enlarged helper is `Tag R k × H`, and `jointTwirl` integrates a single
unitary on that whole helper, collectively reused across all `m` copies. The
other systems, indexed by `E`, are retained in the entire averaged joint matrix.

There is no dimension, commutant-span, scalar-contraction, Haar-normalization,
or supplied-twirl-equality premise. The finite rational labels and normalized
core states discharge the stable dimension condition inside the proof.

For the manuscript's `T_i = 1` on negative signed labels, instantiate
`W true = W_0` and `W false = W_1`.
-/
theorem tagged_haar_blindness [Fintype E] [Fintype H]
    {R k : ℕ} (hR : 1 < R) (W : Bool → Matrix (E × H) (E × H) ℂ)
    (hpos : ∀ b, (W b).PosSemidef) (htrace : ∀ b, Matrix.trace (W b) = 1)
    (hred : partialTrace (W false) = partialTrace (W true)) :
    (taggedPlus R k W).PosSemidef ∧ Matrix.trace (taggedPlus R k W) = 1 ∧
    (taggedMinus R k W).PosSemidef ∧ Matrix.trace (taggedMinus R k W) = 1 ∧
    partialTrace (taggedPlus R k W) = partialTrace (taggedMinus R k W) ∧
    ∀ (m : ℕ), m ≤ k →
      jointTwirl (I := Fin m) (taggedPlus R k W) =
        jointTwirl (I := Fin m) (taggedMinus R k W) := by
  obtain ⟨hp, ht, hm, hu, hr, _⟩ :=
    tagged_reversal_physical hR W hpos htrace hred
  refine ⟨hp, ht, hm, hu, hr, ?_⟩
  intro m hmk
  have hsize : Fintype.card (Fin m) ≤ k := by simpa using hmk
  exact tagged_jointTwirl_eq hR W (htrace false) hred hsize

#print axioms Extensions.ObservationFourLabBlindness.jointTwirl_labelled_eq_of_signed_moments
#print axioms Extensions.ObservationFourLabBlindness.tagged_haar_blindness
#check Extensions.ObservationFourLabBlindness.tagged_haar_blindness

end Extensions.ObservationFourLabBlindness
