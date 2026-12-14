import Extensions.ObservationRealLabelConditions
import Extensions.ObservationFourLabConverse

/-!
# Actual four-laboratory quantum consequences of finite real labels

The two sources use the original coded matrices and place the orthogonal
label inside C. Every conclusion concerns these same literal matrices.
The label contract is an explicit premise in this composition module; an
analytic existence theorem must discharge it before an optimized-dimension
existence claim is made. No approximate moment cancellation is used.
-/

open Matrix Finset
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

namespace Extensions.ObservationRealLabelQuantum

open ObservationRealLabelConditions ObservationCodedOperators ObservationCodedStates
open ObservationCodedLabels ObservationLabelEquivalence ObservationPermutation
open ObservationLabelStates ObservationLabelDensity ObservationFourLabBlindness
open ObservationCodedObservation ObservationFourContraction ObservationLabelWitness
open ObservationLocalFrames ObservationHermitianWitness ObservationFourLabThreshold
open ObservationCodedFidelity ObservationLabeledCover ObservationCodeExistence
open ObservationLocalOperations ObservationFiniteLOCC ObservationOperationalDecoder
open ObservationResetProtocol BellCompletion

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

abbrev Source (I J L : Type) := LabelCoreIndex I J L

abbrev CutSource (I J L : Type) :=
  (Bits I × Helper J) × (Bits I × (L × Helper J))

/-- Positive signed labels select core type zero in the high source. -/
def realHighSource (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    Mat (Source I J L) := labelledCore H (fun l => (p l : ℂ)) c

/-- Reverse the core assignment while keeping each weight and C label. -/
def realLowSource (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    Mat (Source I J L) := labelledCore H (fun l => (p l : ℂ)) (fun l => !c l)

theorem realHighSource_posSemidef (H : Matrix I J Bit)
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (c : L → Bool) :
    (realHighSource H p c).PosSemidef := by
  rw [realHighSource, labelledCore_eq_labelBlocks]
  exact labelBlocks_posSemidef p hp _ (fun l => codedCore_posSemidef H (!c l))

theorem realLowSource_posSemidef (H : Matrix I J Bit)
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (c : L → Bool) :
    (realLowSource H p c).PosSemidef :=
  realHighSource_posSemidef H p hp (fun l => !c l)

theorem realHighSource_trace (H : Matrix I J Bit)
    (p : L → ℝ) (hsum : ∑ l, p l = 1) (c : L → Bool) :
    Matrix.trace (realHighSource H p c) = 1 := by
  rw [realHighSource, labelledCore_eq_labelBlocks, labelBlocks_trace]
  simp only [codedCore_trace, mul_one]
  exact_mod_cast hsum

theorem realLowSource_trace (H : Matrix I J Bit)
    (p : L → ℝ) (hsum : ∑ l, p l = 1) (c : L → Bool) :
    Matrix.trace (realLowSource H p c) = 1 :=
  realHighSource_trace H p hsum (fun l => !c l)

/-- An explicit global unitary, choosing the known core conjugation within
each orthogonal label block. This is a spectrum certificate, not a local
conversion protocol. -/
def realLabelUnitary (H : Matrix I J Bit) (c : L → Bool) :
    Matrix.unitaryGroup (Source I J L) ℂ :=
  reindexUnitary labelCorePack.symm
    (labelledUnitary (fun l => codedStateUnitary H (!c l) (c l)))

omit [Fintype L] in
theorem realHighSource_eq_reindex (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    realHighSource H p c = Matrix.reindex labelCorePack.symm labelCorePack.symm
      (labelState (fun l => (p l : ℂ)) c (codedPair H)) := rfl

omit [Fintype L] in
theorem realLowSource_eq_reindex (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    realLowSource H p c = Matrix.reindex labelCorePack.symm labelCorePack.symm
      (labelState (fun l => (p l : ℂ)) (fun l => !c l) (codedPair H)) := rfl

theorem real_sources_unitary_conjugation
    (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    (realLabelUnitary H c : Mat (Source I J L)) * realHighSource H p c *
      (realLabelUnitary H c : Mat (Source I J L))ᴴ = realLowSource H p c := by
  have h := labelState_unitary_conjugation (fun l => (p l : ℂ)) c (codedPair H)
    (fun l => codedStateUnitary H (!c l) (c l)) (by
      intro l
      simpa only [codedPair, Bool.not_not] using
        codedState_unitary_conjugation H (!c l) (c l))
  have hr := congrArg (Matrix.reindex labelCorePack.symm labelCorePack.symm) h
  simpa only [reindex_mul, Matrix.conjTranspose_reindex, realLabelUnitary,
    reindexUnitary_val, realHighSource_eq_reindex, realLowSource_eq_reindex] using hr

theorem real_sources_charpoly (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    (realHighSource H p c).charpoly = (realLowSource H p c).charpoly :=
  charpoly_eq_of_unitary_conjugation (realLabelUnitary H c) _ _
    (real_sources_unitary_conjugation H p c)

theorem real_sources_all_proper_reductions
    (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    ∀ S : Finset (Fin 4), S ≠ Finset.univ →
      ObservationFourPartyMarginals.reduction S (realHighSource H p c) =
        ObservationFourPartyMarginals.reduction S (realLowSource H p c) :=
  labelledCore_all_proper_reductions H _ _ _

omit [Fintype L] in
theorem helperView_realHighSource (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    helperView (realHighSource H p c) = labelState (fun l => (p l : ℂ)) c (codedPair H) :=
  rfl

omit [Fintype L] in
theorem helperView_realLowSource (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    helperView (realLowSource H p c) =
      labelState (fun l => (p l : ℂ)) (fun l => !c l) (codedPair H) := rfl

/-- The stable-dimension condition is derived from the label count and the
nonempty actual quantum helper. It is not a separate supplied Haar premise. -/
theorem real_sources_blindThrough (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool)
    {k C : ℕ} {δ : ℝ} (hlabels : LabelConditions k δ C p c)
    (m : ℕ) (hm : m ≤ k) :
    ObservationTensorHaar.jointTwirl (I := Fin m) (helperView (realHighSource H p c)) =
      ObservationTensorHaar.jointTwirl (I := Fin m) (helperView (realLowSource H p c)) := by
  rw [helperView_realHighSource, helperView_realLowSource]
  have hdim : m ≤ Fintype.card (L × Helper J) := by
    rw [Fintype.card_prod]
    exact (hm.trans hlabels.cardLower).trans
      (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  exact jointTwirl_labelled_eq_of_signed_moments p c (codedPair H)
    (codedState_partialTrace H).symm hlabels.moments
    (by simpa only [Fintype.card_fin] using hm)
    (by simpa only [Fintype.card_fin] using hdim)

omit [Fintype I] [Fintype J] in
/-- The real signed moment is exactly the complex coefficient of the
literal labelled-state contraction. -/
theorem signedPower_ofReal (p : L → ℝ) (c : L → Bool) (j : ℕ) :
    signedPower (fun l => (p l : ℂ)) c j = (signedMoment p c j : ℂ) := by
  simp only [signedPower, signedMoment, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro l _
  cases c l <;> simp

/-- Actual opposing-cycle contractions differ at the first nonzero label
moment. The full-rank code derives the core witness difference. -/
theorem real_sources_contraction_ne [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    (p : L → ℝ) (c : L → Bool) (r : ℕ)
    (hnext : signedMoment p c (r + 4) ≠ 0) :
    fourContraction (realHighSource H p c)
        (terminalPerm r) (terminalPerm r) (finRotate (r+4)) (finRotate (r+4)).symm ≠
      fourContraction (realLowSource H p c)
        (terminalPerm r) (terminalPerm r) (finRotate (r+4)) (finRotate (r+4)).symm := by
  apply fourContraction_labelled_ne (fun l => (p l : ℂ)) c
    (fun b => codedCore H (!b)) (terminalPerm r) (terminalPerm r)
    (finRotate (r+4)) (finRotate (r+4)).symm
    (finRotate_sameCycle_of_two_le (by omega))
    (Ne.symm (coreWitness_ne H hrank r))
  rw [Fintype.card_fin, signedPower_ofReal]
  intro hz
  exact hnext (Complex.ofReal_injective hz)

theorem real_sources_fourTwirl_ne [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    (p : L → ℝ) (c : L → Bool) (r : ℕ)
    (hnext : signedMoment p c (r + 4) ≠ 0) :
    fourTwirl (M := Fin (r+4)) (realHighSource H p c) ≠
      fourTwirl (M := Fin (r+4)) (realLowSource H p c) :=
  fourTwirl_ne_of_contraction_ne _ _
    (terminalPerm r) (terminalPerm r) (finRotate (r+4)) (finRotate (r+4)).symm
    (real_sources_contraction_ne H hrank p c r hnext)

theorem real_sources_firstSignal [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    (p : L → ℝ) (c : L → Bool) {k : ℕ} (hk : 3 ≤ k)
    (hnext : signedMoment p c (k + 1) ≠ 0) :
    fourTwirl (M := Fin (k+1)) (realHighSource H p c) ≠
      fourTwirl (M := Fin (k+1)) (realLowSource H p c) := by
  have he : k = (k-3)+3 := by omega
  rw [he] at hnext ⊢
  exact real_sources_fourTwirl_ne H hrank p c (k-3) hnext

theorem real_sources_hermitian_witness_at [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (c : L → Bool) (r : ℕ)
    (hnext : signedMoment p c (r + 4) ≠ 0) :
    ∃ O : Mat (Grouped (Fin (r+4)) (Bits I) (Bits I) (L × Helper J) (Helper J)),
      O.IsHermitian ∧
      (∀ U : Frames (Bits I) (Bits I) (L × Helper J) (Helper J),
        Commute O (frameMatrix U)) ∧
      (Matrix.trace (O * fourTwirl (realHighSource H p c))).re ≠
        (Matrix.trace (O * fourTwirl (realLowSource H p c))).re := by
  have hdec : instDecidableEqFin (r+4) =
      (fun a b : Fin (r+4) => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  rw [hdec]
  exact hermitian_witness_of_contraction_ne
    (M := Fin (r+4)) (A := Bits I) (B := Bits I) (C := L × Helper J) (D := Helper J)
    (realHighSource H p c) (realLowSource H p c)
    (realHighSource_posSemidef H p hp c).isHermitian
    (realLowSource_posSemidef H p hp c).isHermitian
    (terminalPerm r) (terminalPerm r) (finRotate (r+4)) (finRotate (r+4)).symm
    (real_sources_contraction_ne H hrank p c r hnext)

theorem real_sources_hermitian_witness [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (c : L → Bool) {k : ℕ} (hk : 3 ≤ k)
    (hnext : signedMoment p c (k + 1) ≠ 0) :
    ∃ O : Mat (Grouped (Fin (k+1)) (Bits I) (Bits I) (L × Helper J) (Helper J)),
      O.IsHermitian ∧
      (∀ U : Frames (Bits I) (Bits I) (L × Helper J) (Helper J),
        Commute O (frameMatrix U)) ∧
      (Matrix.trace (O * fourTwirl (realHighSource H p c))).re ≠
        (Matrix.trace (O * fourTwirl (realLowSource H p c))).re := by
  have he : k = (k-3)+3 := by omega
  rw [he] at hnext ⊢
  exact real_sources_hermitian_witness_at H hrank p hp c (k-3) hnext

/-- The actual high-source decoder succeeds on all true-label branches.
Normalization and the small false mass give its quantitative overlap. -/
theorem real_high_operational (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool)
    {k C : ℕ} {δ : ℝ} (hlabels : LabelConditions k δ C p c) :
    FiniteLOCC (highMap (L := L) H) ∧
      1 - δ ≤ bellOverlap (highMap H (labelCut (realHighSource H p c))) := by
  refine ⟨highMap_finiteLOCC H, ?_⟩
  rw [highMap_overlap]
  have h := labelDecode_overlap_lower H p (fun l => (hlabels.positive l).le) c
  rw [true_mass_eq_one_sub_falseMass p c hlabels.total] at h
  exact (sub_le_sub_left hlabels.falseMass_le 1).trans h

/-- The opposite assignment places type zero only on the small false-label
mass. The universal PPT bound uses the actual unequal input cut and all
outcomes of the channel. -/
theorem real_low_ppt_bound (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool)
    {k C : ℕ} {δ : ℝ} (hlabels : LabelConditions k δ C p c)
    (F : Mat (CutSource I J L) →ₗ[ℂ] Mat (Bits I × Bits I))
    (hF : IsPPTChannel F) :
    bellOverlap (F (labelCut (realLowSource H p c))) ≤
      totalWeight H / (Fintype.card (Bits I) : ℝ) + δ := by
  have hp : ∀ l, 0 ≤ p l := fun l => (hlabels.positive l).le
  have hb := labelledCore_ppt_bound H p hp (fun l => !c l) F hF.1 hF.2.1 hF.2.2
  apply hb.trans
  have h := label_mixture_le p hp hlabels.total (fun l => !c l)
    (totalWeight H / (Fintype.card (Bits I) : ℝ)) (codeFraction_nonneg H)
  rw [reversed_true_mass] at h
  exact h.trans (add_le_add le_rfl hlabels.falseMass_le)

theorem real_low_ppt_bound_of_codeWeight
    (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool)
    {n k C : ℕ} {δ : ℝ} (hlabels : LabelConditions k δ C p c)
    (hweight : totalWeight H ≤ 1 + (81 / 128 : ℝ)^n)
    (F : Mat (CutSource I J L) →ₗ[ℂ] Mat (Bits I × Bits I))
    (hF : IsPPTChannel F) :
    bellOverlap (F (labelCut (realLowSource H p c))) ≤
      (1 + (81 / 128 : ℝ)^n) / (Fintype.card (Bits I) : ℝ) + δ :=
  (real_low_ppt_bound H p c hlabels F hF).trans
    (add_le_add (div_le_div_of_nonneg_right hweight (Nat.cast_nonneg _)) le_rfl)

theorem real_low_finiteLOCC_bound (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool)
    {k C : ℕ} {δ : ℝ} (hlabels : LabelConditions k δ C p c)
    (F : Mat (CutSource I J L) →ₗ[ℂ] Mat (Bits I × Bits I))
    (hF : FiniteLOCC F) :
    bellOverlap (F (labelCut (realLowSource H p c))) ≤
      totalWeight H / (Fintype.card (Bits I) : ℝ) + δ :=
  real_low_ppt_bound H p c hlabels F hF.isPPTChannel

/-- This further bound covers only the proved recursive integral closure;
it makes no globally measurable adaptive-policy representation claim. -/
theorem real_low_localIntegralClosure_bound
    (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool)
    {k C rounds : ℕ} {δ : ℝ} (hlabels : LabelConditions k δ C p c)
    (F : Mat (CutSource I J L) →ₗ[ℂ] Mat (Bits I × Bits I))
    (hF : ObservationMeasuredLOCC.LocalIntegralClosure rounds F) :
    bellOverlap (F (labelCut (realLowSource H p c))) ≤
      totalWeight H / (Fintype.card (Bits I) : ℝ) + δ :=
  real_low_ppt_bound H p c hlabels F hF.isPPTChannel

/-- The complete reset channel on the same BD|A(label,C) input basis. -/
def realResetMap : Mat (CutSource I J L) →ₗ[ℂ] Mat (Bits I × Bits I) :=
  resetMap (I := I)

theorem real_low_operational (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool)
    {k C : ℕ} {δ : ℝ} (hlabels : LabelConditions k δ C p c) :
    FiniteLOCC (realResetMap (I := I) (J := J) (L := L)) ∧
      bellOverlap (realResetMap (labelCut (realLowSource H p c))) =
        1 / (Fintype.card (Bits I) : ℝ) := by
  refine ⟨resetMap_finiteLOCC, ?_⟩
  apply resetMap_bellOverlap
  rw [labelCut_trace]
  exact realLowSource_trace H p hlabels.total c

/-- The orthogonal label multiplies the actual quantum helper dimension. -/
theorem real_helperC_dimension (hJ : Fintype.card J = 4 * Fintype.card I) :
    Fintype.card (L × Helper J) = Fintype.card L * Fintype.card (Bits I)^8 := by
  rw [Fintype.card_prod, ObservationFourLabConverse.helper_dimension_of_card hJ]

/-- The label count controls the whole C laboratory, including its original
quantum register, with the same absolute constant. -/
theorem real_helperC_bound (hJ : Fintype.card J = 4 * Fintype.card I)
    {k C : ℕ} {δ : ℝ} {p : L → ℝ} {c : L → Bool}
    (hlabels : LabelConditions k δ C p c) :
    (Fintype.card (L × Helper J) : ℝ) ≤
      (C : ℝ) * (k : ℝ)^3 * (Fintype.card (Bits I) : ℝ)^8 / δ^2 := by
  rw [real_helperC_dimension (I := I) hJ, Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ ((C : ℝ) * (k : ℝ)^3 / δ^2) * (Fintype.card (Bits I) : ℝ)^8 :=
      mul_le_mul_of_nonneg_right hlabels.cardUpper (pow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by ring

/-- At the operational parameter δ=d⁻², the actual C dimension obeys the
polynomial natural-number bound. All divisions are justified by d>0. -/
theorem real_helperC_bound_dimension (hJ : Fintype.card J = 4 * Fintype.card I)
    {k C : ℕ} {p : L → ℝ} {c : L → Bool}
    (hlabels : LabelConditions k (1 / (Fintype.card (Bits I) : ℝ)^2) C p c) :
    Fintype.card (L × Helper J) ≤ C * k^3 * Fintype.card (Bits I)^12 := by
  have h := real_helperC_bound hJ hlabels
  have hd : (Fintype.card (Bits I) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Bits I) ≠ 0)
  have he : (C : ℝ) * (k : ℝ)^3 * (Fintype.card (Bits I) : ℝ)^8 /
        (1 / (Fintype.card (Bits I) : ℝ)^2)^2 =
      (C : ℝ) * (k : ℝ)^3 * (Fintype.card (Bits I) : ℝ)^12 := by
    field_simp [hd]
  rw [he] at h
  exact_mod_cast h

/-- A conditional certificate about the same actual source pair throughout.
The exact label conditions remain visible in this composition result.
An optimized existence theorem must provide them from the analytic construction. -/
structure RealFourLabCertificate (k : ℕ) (δ : ℝ) (C : ℕ)
    (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) : Prop where
  labelConditions : LabelConditions k δ C p c
  fullRank : H.rank = Fintype.card I
  terminalDimension : Fintype.card (Bits I) = 2 ^ Fintype.card I
  highPositive : (realHighSource H p c).PosSemidef
  highTrace : Matrix.trace (realHighSource H p c) = 1
  lowPositive : (realLowSource H p c).PosSemidef
  lowTrace : Matrix.trace (realLowSource H p c) = 1
  globalConjugation :
    (realLabelUnitary H c : Mat (Source I J L)) * realHighSource H p c *
      (realLabelUnitary H c : Mat (Source I J L))ᴴ = realLowSource H p c
  sameCharacteristicPolynomial :
    (realHighSource H p c).charpoly = (realLowSource H p c).charpoly
  properReductions : ∀ S : Finset (Fin 4), S ≠ Finset.univ →
    ObservationFourPartyMarginals.reduction S (realHighSource H p c) =
      ObservationFourPartyMarginals.reduction S (realLowSource H p c)
  blindThrough : ∀ m : ℕ, m ≤ k →
    ObservationTensorHaar.jointTwirl (I := Fin m) (helperView (realHighSource H p c)) =
      ObservationTensorHaar.jointTwirl (I := Fin m) (helperView (realLowSource H p c))
  firstSignal : fourTwirl (M := Fin (k+1)) (realHighSource H p c) ≠
    fourTwirl (M := Fin (k+1)) (realLowSource H p c)
  hermitianWitness :
    ∃ O : Mat (Grouped (Fin (k+1)) (Bits I) (Bits I) (L × Helper J) (Helper J)),
      O.IsHermitian ∧
      (∀ U : Frames (Bits I) (Bits I) (L × Helper J) (Helper J),
        Commute O (frameMatrix U)) ∧
      (Matrix.trace (O * fourTwirl (realHighSource H p c))).re ≠
        (Matrix.trace (O * fourTwirl (realLowSource H p c))).re
  highProtocol : FiniteLOCC (highMap (L := L) H)
  highFidelity : 1 - δ ≤ bellOverlap (highMap H (labelCut (realHighSource H p c)))
  lowProtocol : FiniteLOCC (realResetMap (I := I) (J := J) (L := L))
  lowFidelity : bellOverlap (realResetMap (labelCut (realLowSource H p c))) =
    1 / (Fintype.card (Bits I) : ℝ)
  lowConverse : ∀ F : Mat (CutSource I J L) →ₗ[ℂ] Mat (Bits I × Bits I),
    IsPPTChannel F → bellOverlap (F (labelCut (realLowSource H p c))) ≤
      totalWeight H / (Fintype.card (Bits I) : ℝ) + δ
  helperD : Fintype.card (Helper J) = Fintype.card (Bits I)^8
  helperC : Fintype.card (L × Helper J) = Fintype.card L * Fintype.card (Bits I)^8
  helperC_bound : (Fintype.card (L × Helper J) : ℝ) ≤
    (C : ℝ) * (k : ℝ)^3 * (Fintype.card (Bits I) : ℝ)^8 / δ^2

/-- Full quantum composition from the exact real-label contract. Code rank
and coordinate count have their original physical meanings; no source,
conjugation, marginal, Haar equality, witness gap, or fidelity conclusion is
supplied as a premise. The analytic label existence is deliberately separate. -/
theorem real_fourLab_certificate [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    (hJ : Fintype.card J = 4 * Fintype.card I)
    (p : L → ℝ) (c : L → Bool) {k C : ℕ} {δ : ℝ}
    (hk : 3 ≤ k) (hlabels : LabelConditions k δ C p c) :
    RealFourLabCertificate k δ C H p c := by
  have hp : ∀ l, 0 ≤ p l := fun l => (hlabels.positive l).le
  obtain ⟨hprotocol, hfidelity⟩ := real_high_operational H p c hlabels
  obtain ⟨lprotocol, lfidelity⟩ := real_low_operational H p c hlabels
  exact {
    labelConditions := hlabels
    fullRank := hrank
    terminalDimension := ObservationFourLabConverse.terminal_dimension
    highPositive := realHighSource_posSemidef H p hp c
    highTrace := realHighSource_trace H p hlabels.total c
    lowPositive := realLowSource_posSemidef H p hp c
    lowTrace := realLowSource_trace H p hlabels.total c
    globalConjugation := real_sources_unitary_conjugation H p c
    sameCharacteristicPolynomial := real_sources_charpoly H p c
    properReductions := real_sources_all_proper_reductions H p c
    blindThrough := real_sources_blindThrough H p c hlabels
    firstSignal := real_sources_firstSignal H hrank p c hk hlabels.nextMoment
    hermitianWitness := real_sources_hermitian_witness H hrank p hp c hk hlabels.nextMoment
    highProtocol := hprotocol
    highFidelity := hfidelity
    lowProtocol := lprotocol
    lowFidelity := lfidelity
    lowConverse := fun F hF => real_low_ppt_bound H p c hlabels F hF
    helperD := ObservationFourLabConverse.helper_dimension_of_card hJ
    helperC := real_helperC_dimension hJ
    helperC_bound := real_helperC_bound hJ hlabels }

#print axioms Extensions.ObservationRealLabelQuantum.real_sources_unitary_conjugation
#print axioms Extensions.ObservationRealLabelQuantum.real_helperC_bound_dimension
#print axioms Extensions.ObservationRealLabelQuantum.real_fourLab_certificate

end Extensions.ObservationRealLabelQuantum
