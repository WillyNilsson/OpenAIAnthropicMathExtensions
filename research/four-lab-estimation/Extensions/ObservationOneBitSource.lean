import Extensions.ObservationExactLabelFidelity
import Extensions.ObservationRealLabelExistence

/-!
# The actual one-bit four-laboratory family for fidelity estimation

The raw phase code has one terminal bit and one helper-record coordinate.
Consequently the terminal dimensions are two and D has dimension four,
independently of the desired observation threshold. The only growing
laboratory is C, which contains the existing exact real-label construction.

Every conclusion concerns the literal coded source matrices. The two exact
known-source optima, the persistent-frame equality, and the geometric
identities are proved for the same internally selected labels.
-/

open Matrix Finset
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

namespace Extensions.ObservationOneBitSource

open BellCompletion
open ObservationCodedOperators ObservationCodedLabels ObservationCodedStates
open ObservationCodeExistence ObservationCodedFidelity ObservationOperationalDecoder
open ObservationRealLabelConditions ObservationRealLabelQuantum
open ObservationRealLabelExistence ObservationExactLabelFidelity
open ObservationLocalFrames ObservationPermutation

-- Match the inherited polymorphic source definitions' finite-function instances.
local instance : DecidableEq (Fin 1) := Classical.decEq _

/-- One terminal bit and one raw phase-record bit, with the identity code. -/
def oneBitCode : Matrix (Fin 1) (Fin 1) Bit := 1

theorem oneBitCode_rank : oneBitCode.rank = Fintype.card (Fin 1) := by
  simp [oneBitCode]

theorem oneBitCode_word (u : Bits (Fin 1)) : codeWord oneBitCode u = u := by
  ext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  simp [codeWord, oneBitCode, Matrix.one_apply]

/-- Enumerating the actual one-bit functions by their value at the sole index. -/
def singleBitEquiv : Bit ≃ Bits (Fin 1) where
  toFun b _ := b
  invFun u := u 0
  left_inv _ := rfl
  right_inv u := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    rw [hj]

theorem oneBitCode_totalWeight : totalWeight oneBitCode = 3 / 2 := by
  unfold totalWeight
  rw [← Equiv.sum_comp singleBitEquiv (wordWeight oneBitCode), sum_bit]
  norm_num [wordWeight, oneBitCode_word, bitWeight, singleBitEquiv]

theorem oneBit_terminal_dimension : Fintype.card (Bits (Fin 1)) = 2 := by
  norm_num [Bits, Bit, Fintype.card_fun]

theorem oneBit_helper_dimension : Fintype.card (Helper (Fin 1)) = 4 := by
  norm_num [Helper, LocalHelper, Bit, Fintype.card_fun]

/-- The literal one-bit code has the manuscript's exact core optimum 3/4. -/
theorem oneBitCode_fidelity :
    totalWeight oneBitCode / (Fintype.card (Bits (Fin 1)) : ℝ) = 3 / 4 := by
  rw [oneBitCode_totalWeight, oneBit_terminal_dimension]
  norm_num

private theorem charpoly_eq_of_instance {Q : Type} [Fintype Q]
    {d0 d1 : DecidableEq Q} {M N : Matrix Q Q ℂ}
    (h : @Matrix.charpoly ℂ _ Q d0 _ M = @Matrix.charpoly ℂ _ Q d0 _ N) :
    @Matrix.charpoly ℂ _ Q d1 _ M = @Matrix.charpoly ℂ _ Q d1 _ N := by
  have hd : d0 = d1 := Subsingleton.elim _ _
  cases hd
  exact h

variable {L : Type} [Fintype L]

/-- The exact high-source optimum, with its false-label mass displayed. -/
def highValue (p : L → ℝ) (c : L → Bool) : ℝ := 1 - falseMass p c / 4

/-- The exact low-source optimum for the complementary assignment. -/
def lowValue (p : L → ℝ) (c : L → Bool) : ℝ := 3 / 4 + falseMass p c / 4

theorem oneBit_exact_optima (p : L → ℝ) (c : L → Bool)
    (hp : ∀ l, 0 ≤ p l) (htotal : ∑ l, p l = 1) :
    ExactBellOptimum oneBitCode (realHighSource oneBitCode p c) (highValue p c) ∧
      ExactBellOptimum oneBitCode (realLowSource oneBitCode p c) (lowValue p c) := by
  have h := real_sources_exact_optima oneBitCode p hp c htotal
  rw [oneBitCode_fidelity] at h
  have hh : 1 - falseMass p c * (1 - (3 / 4 : ℝ)) = highValue p c := by
    unfold highValue
    ring
  have hl : (3 / 4 : ℝ) + falseMass p c * (1 - (3 / 4 : ℝ)) = lowValue p c := by
    unfold lowValue
    ring
  rw [hh, hl] at h
  exact h

theorem oneBit_value_gap (p : L → ℝ) (c : L → Bool) :
    highValue p c - lowValue p c = 1 / 4 - falseMass p c / 2 := by
  unfold highValue lowValue
  ring

/-- Uniform separation of the actual optimal values follows from the
constructed label's false-mass estimate, with no supplied fidelity bound. -/
theorem oneBit_value_bounds (p : L → ℝ) (c : L → Bool)
    {k : ℕ} (hlabels : LabelConditions k (1 / 16) 131072 p c) :
    63 / 64 ≤ highValue p c ∧ lowValue p c ≤ 49 / 64 ∧
      7 / 32 ≤ highValue p c - lowValue p c ∧
      2 * (1 / 10 : ℝ) < highValue p c - lowValue p c := by
  have hb := hlabels.falseMass_le
  dsimp [highValue, lowValue]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem oneBit_helperC_dimension :
    Fintype.card (L × Helper (Fin 1)) = 4 * Fintype.card L := by
  rw [Fintype.card_prod, oneBit_helper_dimension, Nat.mul_comm]

/-- The sharp cubic label construction gives a concrete finite dimension
bound for C while the three other laboratories stay fixed. -/
theorem oneBit_helperC_bound (p : L → ℝ) (c : L → Bool)
    {k : ℕ} (hlabels : LabelConditions k (1 / 16) 131072 p c) :
    Fintype.card (L × Helper (Fin 1)) ≤ 134217728 * k ^ 3 := by
  have h := hlabels.cardUpper
  norm_num at h
  have hdim : (Fintype.card (L × Helper (Fin 1)) : ℝ) ≤
      134217728 * (k : ℝ)^3 := by
    rw [oneBit_helperC_dimension, Nat.cast_mul]
    norm_num
    nlinarith
  exact_mod_cast hdim

omit [Fintype L] in
/-- Regrouping the literal source for the C-only Haar experiment preserves
its positivity; this is a basis equivalence, not a partial trace. -/
theorem helperView_posSemidef (W : Mat (Source (Fin 1) (Fin 1) L))
    (hW : W.PosSemidef) : (helperView W).PosSemidef :=
  hW.submatrix _

theorem helperView_trace (W : Mat (Source (Fin 1) (Fin 1) L)) :
    Matrix.trace (helperView W) = Matrix.trace W :=
  Equiv.sum_comp labelCorePack.symm (fun x => W x x)

/-- The finite inference family has a complete actual-state certificate.
All scalar values are identified with attained quantum operational optima.
The inherited observation statements use one unknown C basis held fixed
across the entire collection of copies. -/
structure OneBitCertificate (k : ℕ) (p : L → ℝ) (c : L → Bool) : Prop where
  labelConditions : LabelConditions k (1 / 16) 131072 p c
  highPositive : (realHighSource oneBitCode p c).PosSemidef
  highTrace : Matrix.trace (realHighSource oneBitCode p c) = 1
  lowPositive : (realLowSource oneBitCode p c).PosSemidef
  lowTrace : Matrix.trace (realLowSource oneBitCode p c) = 1
  highViewPositive : (helperView (realHighSource oneBitCode p c)).PosSemidef
  highViewTrace : Matrix.trace (helperView (realHighSource oneBitCode p c)) = 1
  lowViewPositive : (helperView (realLowSource oneBitCode p c)).PosSemidef
  lowViewTrace : Matrix.trace (helperView (realLowSource oneBitCode p c)) = 1
  globalConjugation :
    (realLabelUnitary oneBitCode c : Mat (Source (Fin 1) (Fin 1) L)) *
        realHighSource oneBitCode p c *
        (realLabelUnitary oneBitCode c : Mat (Source (Fin 1) (Fin 1) L))ᴴ =
      realLowSource oneBitCode p c
  sameCharacteristicPolynomial :
    (realHighSource oneBitCode p c).charpoly = (realLowSource oneBitCode p c).charpoly
  properReductions : ∀ S : Finset (Fin 4), S ≠ Finset.univ →
    ObservationFourPartyMarginals.reduction S (realHighSource oneBitCode p c) =
      ObservationFourPartyMarginals.reduction S (realLowSource oneBitCode p c)
  blindThrough : ∀ m : ℕ, m ≤ k →
    ObservationTensorHaar.jointTwirl (I := Fin m)
        (helperView (realHighSource oneBitCode p c)) =
      ObservationTensorHaar.jointTwirl (I := Fin m)
        (helperView (realLowSource oneBitCode p c))
  firstSignal : fourTwirl (M := Fin (k+1)) (realHighSource oneBitCode p c) ≠
    fourTwirl (M := Fin (k+1)) (realLowSource oneBitCode p c)
  highOptimum : ExactBellOptimum oneBitCode (realHighSource oneBitCode p c) (highValue p c)
  lowOptimum : ExactBellOptimum oneBitCode (realLowSource oneBitCode p c) (lowValue p c)
  highBound : 63 / 64 ≤ highValue p c
  lowBound : lowValue p c ≤ 49 / 64
  gapBound : 7 / 32 ≤ highValue p c - lowValue p c
  accuracyIntervalsDisjoint : 2 * (1 / 10 : ℝ) < highValue p c - lowValue p c
  terminalDimension : Fintype.card (Bits (Fin 1)) = 2
  helperD : Fintype.card (Helper (Fin 1)) = 4
  helperC : Fintype.card (L × Helper (Fin 1)) = 4 * Fintype.card L
  helperC_bound : Fintype.card (L × Helper (Fin 1)) ≤ 134217728 * k ^ 3

set_option maxHeartbeats 1000000 in
/-- Every field of the finite inference family is obtained from the literal
one-bit code and the real-label contract. No quantum or statistical
conclusion is assumed of the labels. -/
theorem oneBit_certificate (p : L → ℝ) (c : L → Bool) {k : ℕ} (hk : 3 ≤ k)
    (hlabels : LabelConditions k (1 / 16) 131072 p c) :
    OneBitCertificate k p c := by
  have hp : ∀ l, 0 ≤ p l := fun l => (hlabels.positive l).le
  obtain ⟨hhigh, hlow⟩ := oneBit_exact_optima p c hp hlabels.total
  obtain ⟨hhighBound, hlowBound, hgap, hsep⟩ := oneBit_value_bounds p c hlabels
  have hpHigh : (realHighSource oneBitCode p c).PosSemidef :=
    realHighSource_posSemidef oneBitCode p hp c
  have hpLow : (realLowSource oneBitCode p c).PosSemidef :=
    realLowSource_posSemidef oneBitCode p hp c
  have htHigh : Matrix.trace (realHighSource oneBitCode p c) = 1 :=
    realHighSource_trace oneBitCode p hlabels.total c
  have htLow : Matrix.trace (realLowSource oneBitCode p c) = 1 :=
    realLowSource_trace oneBitCode p hlabels.total c
  refine {
    labelConditions := hlabels
    highPositive := hpHigh
    highTrace := htHigh
    lowPositive := hpLow
    lowTrace := htLow
    highViewPositive := ?_
    highViewTrace := ?_
    lowViewPositive := ?_
    lowViewTrace := ?_
    globalConjugation := ?_
    sameCharacteristicPolynomial := ?_
    properReductions := ?_
    blindThrough := ?_
    firstSignal := ?_
    highOptimum := hhigh
    lowOptimum := hlow
    highBound := hhighBound
    lowBound := hlowBound
    gapBound := hgap
    accuracyIntervalsDisjoint := hsep
    terminalDimension := ?_
    helperD := ?_
    helperC := ?_
    helperC_bound := ?_ }
  · exact helperView_posSemidef (L := L) (realHighSource oneBitCode p c) hpHigh
  · exact (helperView_trace (L := L) (realHighSource oneBitCode p c)).trans htHigh
  · exact helperView_posSemidef (L := L) (realLowSource oneBitCode p c) hpLow
  · exact (helperView_trace (L := L) (realLowSource oneBitCode p c)).trans htLow
  · exact real_sources_unitary_conjugation oneBitCode p c
  · exact charpoly_eq_of_instance (real_sources_charpoly oneBitCode p c)
  · exact real_sources_all_proper_reductions oneBitCode p c
  · intro m hm
    exact real_sources_blindThrough oneBitCode p c hlabels m hm
  · exact real_sources_firstSignal oneBitCode oneBitCode_rank p c hk hlabels.nextMoment
  · exact oneBit_terminal_dimension
  · exact oneBit_helper_dimension
  · exact oneBit_helperC_dimension (L := L)
  · exact oneBit_helperC_bound p c hlabels

/-- For every requested threshold, select the code and labels internally.
The actual source pair uses terminal dimensions 2, helper D dimension 4,
and the displayed cubic upper bound for the sole growing laboratory C. -/
theorem exists_oneBit_certificate (k : ℕ) (hk : 3 ≤ k) :
    ∃ ℓ : ℕ, ∃ p : Fin ℓ → ℝ, ∃ c : Fin ℓ → Bool,
      OneBitCertificate k p c := by
  obtain ⟨ℓ, p, c, hp⟩ := exists_fin_real_labels k (1 / 16) hk
    (by norm_num) (by norm_num)
  exact ⟨ℓ, p, c, oneBit_certificate p c hk hp⟩

#print axioms exists_oneBit_certificate

end Extensions.ObservationOneBitSource
