import Extensions.ObservationFourLabThreshold
import Extensions.ObservationOperationalDecoder
import Extensions.ObservationCodeExistence
import Extensions.ObservationResetProtocol
import Extensions.ObservationMeasuredLOCC

/-!
# Actual four-laboratory sources with a universal PPT Bell separation

This composes the exact observation threshold with the coded-state converse,
an internally selected full-rank binary code, and two explicit finite local
protocols. The sources and all operations are the actual finite matrices of
the manuscript's rational-label construction. The classical C label here is
finite but is not asserted to attain the manuscript's optimized
`O(k^3 d^12)` dimension. That separate real-label construction remains open.

The certificate is defined over arbitrary finite index types, then specialized
to `Fin n` and `Fin (4*n)`. This keeps all finite matrix operations on the same
enumerations as the generic state and channel theorems. Its terminal-size
field identifies the actual output dimension with `d = 2^n`.

The separate integral corollary covers the proved recursive local integral
closure. It does not assert representation of every globally measurable
adaptive LOCC policy by that grammar.
-/

noncomputable section
open Matrix Finset
open scoped Classical ComplexOrder MatrixOrder

namespace Extensions.ObservationFourLabConverse

open ObservationCodedOperators ObservationCodedStates ObservationCodedLabels
open ObservationCodedFidelity ObservationComparison ObservationLocalFrames
open ObservationFourLabThreshold ObservationCodeExistence ObservationLabeledCover
open ObservationLocalOperations ObservationFiniteLOCC ObservationOperationalDecoder
open ObservationResetProtocol ObservationMeasuredLOCC BellCompletion

abbrev Code (n : ℕ) := Matrix (Fin n) (Fin (4 * n)) Bit
abbrev dimension (n : ℕ) := Fintype.card (Bits (Fin n))

abbrev labels (I : Type) [Fintype I] (k : ℕ) :=
  Tag (Fintype.card (Bits I) ^ 2 + 1) k

abbrev Source (I J : Type) [Fintype I] (k : ℕ) :=
  LabelCoreIndex I J (labels I k)

abbrev CutSource (I J : Type) [Fintype I] (k : ℕ) :=
  (Bits I × Helper J) × (Bits I × (labels I k × Helper J))

variable {I J : Type} [Fintype I] [Fintype J]

def highSource (H : Matrix I J Bit) (k : ℕ) : Mat (Source I J k) :=
  rationalCorePlus H (Fintype.card (Bits I) ^ 2 + 1) k

def lowSource (H : Matrix I J Bit) (k : ℕ) : Mat (Source I J k) :=
  rationalCoreMinus H (Fintype.card (Bits I) ^ 2 + 1) k

theorem dimension_eq (n : ℕ) : dimension n = 2 ^ n := by
  simp [dimension, Bits, ZMod.card]

omit [Fintype J] in
theorem terminal_dimension : Fintype.card (Bits I) = 2 ^ Fintype.card I := by
  simp [Bits, ZMod.card]

/-- The helper D dimension is exactly `d^8` for a fourfold code. -/
theorem helper_dimension_of_card (hJ : Fintype.card J = 4 * Fintype.card I) :
    Fintype.card (Helper J) = Fintype.card (Bits I) ^ 8 := by
  rw [terminal_dimension]
  simp only [Helper, LocalHelper, Fintype.card_fun, Fintype.card_prod, ZMod.card]
  norm_num only
  rw [hJ]
  calc
    4 ^ (4 * Fintype.card I) = (2^2) ^ (4 * Fintype.card I) := by norm_num
    _ = (2 ^ Fintype.card I) ^ 8 := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega

theorem helper_dimension (n : ℕ) :
    Fintype.card (Helper (Fin (4*n))) = dimension n ^ 8 := by
  simp only [dimension, Helper, LocalHelper, Bits, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_prod, ZMod.card]
  norm_num only
  calc
    4 ^ (4*n) = (2^2) ^ (4*n) := by norm_num
    _ = (2^n) ^ 8 := by rw [← pow_mul, ← pow_mul]; congr 1; omega

omit [Fintype J] in
theorem label_parameter_gt_one : 1 < Fintype.card (Bits I) ^ 2 + 1 := by
  have hd : 0 < Fintype.card (Bits I) := Fintype.card_pos
  have hp : 0 < Fintype.card (Bits I) ^ 2 := pow_pos hd _
  omega

/-- The constructive decoder belongs to the explicit finite adaptive local
grammar and achieves the claimed full-target overlap. -/
theorem high_source_operational (H : Matrix I J Bit) (k : ℕ) :
    FiniteLOCC (highMap (L := labels I k) H) ∧
      1 - 1 / (Fintype.card (Bits I) : ℝ)^2 ≤
        bellOverlap (highMap H (labelCut (highSource H k))) := by
  constructor
  · have hdecL : (fun a b : labels I k => Fintype.decidablePiFintype a b) =
        (fun a b : labels I k => Classical.propDecidable (a = b)) :=
      Subsingleton.elim _ _
    rw [hdecL]
    exact highMap_finiteLOCC H
  · rw [highMap_overlap]
    exact rationalCorePlus_overlap_dimension_bound H k

/-- The entire CP/TP/completely-PPT-preserving channel class obeys the
low-source bound, after the actual code-weight estimate is supplied. -/
theorem low_source_ppt_bound {n : ℕ} (H : Matrix I J Bit) (k : ℕ)
    (hH : totalWeight H ≤ 1 + (81 / 128 : ℝ)^n)
    (F : Mat (CutSource I J k) →ₗ[ℂ] Mat (Bits I × Bits I))
    (hF : IsPPTChannel F) :
    bellOverlap (F (labelCut (lowSource H k))) ≤
      (1 + (81 / 128 : ℝ)^n) / (Fintype.card (Bits I) : ℝ) +
        1 / (Fintype.card (Bits I) : ℝ)^2 := by
  have h := rationalCoreMinus_ppt_bound_dimension H k F hF.1 hF.2.1 hF.2.2
  apply h.trans
  exact add_le_add (div_le_div_of_nonneg_right hH (Nat.cast_nonneg _)) le_rfl

/-- Every finite adaptive local protocol is covered by its proved channel
inclusion. The final existence theorem discharges the code-weight estimate. -/
theorem low_source_finiteLOCC_bound {n : ℕ} (H : Matrix I J Bit) (k : ℕ)
    (hH : totalWeight H ≤ 1 + (81 / 128 : ℝ)^n)
    (F : Mat (CutSource I J k) →ₗ[ℂ] Mat (Bits I × Bits I))
    (hF : FiniteLOCC F) :
    bellOverlap (F (labelCut (lowSource H k))) ≤
      (1 + (81 / 128 : ℝ)^n) / (Fintype.card (Bits I) : ℝ) +
        1 / (Fintype.card (Bits I) : ℝ)^2 :=
  low_source_ppt_bound H k hH F hF.isPPTChannel

/-- A further converse for the recursive local integral closure, using its
proved PPT inclusion. This does not assert a representation theorem for
globally measurable adaptive policies. -/
theorem low_source_localIntegralClosure_bound {n rounds : ℕ}
    (H : Matrix I J Bit) (k : ℕ)
    (hH : totalWeight H ≤ 1 + (81 / 128 : ℝ)^n)
    (F : Mat (CutSource I J k) →ₗ[ℂ] Mat (Bits I × Bits I))
    (hF : LocalIntegralClosure rounds F) :
    bellOverlap (F (labelCut (lowSource H k))) ≤
      (1 + (81 / 128 : ℝ)^n) / (Fintype.card (Bits I) : ℝ) +
        1 / (Fintype.card (Bits I) : ℝ)^2 :=
  low_source_ppt_bound H k hH F hF.isPPTChannel

/-- The actual reset channel on the same BD|A(label,C) input cut. -/
def lowMap (k : ℕ) : Mat (CutSource I J k) →ₗ[ℂ] Mat (Bits I × Bits I) :=
  resetMap (I := I)

/-- A finite adaptive local protocol achieves the exact product-state
baseline on the actual low source, with no supplied normalization premise. -/
theorem low_source_operational (H : Matrix I J Bit) (k : ℕ) :
    FiniteLOCC (lowMap (I := I) (J := J) k) ∧
      bellOverlap (lowMap k (labelCut (lowSource H k))) =
        1 / (Fintype.card (Bits I) : ℝ) := by
  refine ⟨resetMap_finiteLOCC, ?_⟩
  apply resetMap_bellOverlap
  rw [labelCut_trace]
  exact rationalCoreMinus_trace H label_parameter_gt_one

/-- Every property concerns the same explicitly defined high and low
sources. The terminal-size field identifies `d=2^n`; helper D has dimension
`d^8`. The optimized C dimension is not asserted. -/
structure RationalFourLabCertificate (n k : ℕ) (H : Matrix I J Bit) : Prop where
  terminalBits : Fintype.card I = n
  terminalDimension : Fintype.card (Bits I) = 2 ^ n
  fullRank : H.rank = n
  codeWeight : totalWeight H ≤ 1 + (81 / 128 : ℝ)^n
  highPositive : (highSource H k).PosSemidef
  highTrace : Matrix.trace (highSource H k) = 1
  lowPositive : (lowSource H k).PosSemidef
  lowTrace : Matrix.trace (lowSource H k) = 1
  sameCharacteristicPolynomial : (highSource H k).charpoly = (lowSource H k).charpoly
  properReductions : ∀ S : Finset (Fin 4), S ≠ Finset.univ →
    ObservationFourPartyMarginals.reduction S (highSource H k) =
      ObservationFourPartyMarginals.reduction S (lowSource H k)
  blindThrough : ∀ m : ℕ, m ≤ k →
    ObservationTensorHaar.jointTwirl (I := Fin m) (helperView (highSource H k)) =
      ObservationTensorHaar.jointTwirl (I := Fin m) (helperView (lowSource H k))
  firstSignal : fourTwirl (M := Fin (k+1)) (highSource H k) ≠
    fourTwirl (M := Fin (k+1)) (lowSource H k)
  highProtocol : FiniteLOCC (highMap (L := labels I k) H)
  highFidelity : 1 - 1 / (Fintype.card (Bits I) : ℝ)^2 ≤
    bellOverlap (highMap H (labelCut (highSource H k)))
  lowProtocol : FiniteLOCC (lowMap (I := I) (J := J) k)
  lowFidelity : bellOverlap (lowMap k (labelCut (lowSource H k))) =
    1 / (Fintype.card (Bits I) : ℝ)
  lowConverse : ∀ F : Mat (CutSource I J k) →ₗ[ℂ] Mat (Bits I × Bits I),
    IsPPTChannel F →
      bellOverlap (F (labelCut (lowSource H k))) ≤
        (1 + (81 / 128 : ℝ)^n) / (Fintype.card (Bits I) : ℝ) +
          1 / (Fintype.card (Bits I) : ℝ)^2
  helperD : Fintype.card (Helper J) = Fintype.card (Bits I) ^ 8

/-- Composition on arbitrary finite index types keeps the same actual
matrix and channel instances throughout the certificate. -/
theorem rational_fourLab_certificate [Nonempty I]
    (n k : ℕ) (H : Matrix I J Bit)
    (hI : Fintype.card I = n) (hJ : Fintype.card J = 4 * Fintype.card I)
    (hrank : H.rank = Fintype.card I)
    (hweight : totalWeight H ≤ 1 + (81 / 128 : ℝ)^n) (hk : 3 ≤ k) :
    RationalFourLabCertificate n k H := by
  obtain ⟨hp, ht, hm, hu, hs, hred, hblind, hsignal⟩ :=
    coded_fourLab_threshold H hrank (label_parameter_gt_one (I := I)) hk
  obtain ⟨hprotocol, hfidelity⟩ := high_source_operational H k
  obtain ⟨lprotocol, lfidelity⟩ := low_source_operational H k
  exact {
    terminalBits := hI
    terminalDimension := terminal_dimension.trans (congrArg (2 ^ ·) hI)
    fullRank := hrank.trans hI
    codeWeight := hweight
    highPositive := hp
    highTrace := ht
    lowPositive := hm
    lowTrace := hu
    sameCharacteristicPolynomial := hs
    properReductions := hred
    blindThrough := hblind
    firstSignal := hsignal
    highProtocol := hprotocol
    highFidelity := hfidelity
    lowProtocol := lprotocol
    lowFidelity := lfidelity
    lowConverse := fun F hF => low_source_ppt_bound H k hweight F hF
    helperD := helper_dimension_of_card hJ }

/-- For every positive terminal size and every requested first observation
order, an actual code and the actual rational-labelled quantum sources
satisfy the geometric, observational and operational separation properties.
The good-code existence argument is discharged inside this theorem. -/
theorem exists_fourLab_rational_separation (n k : ℕ) (hn : 1 ≤ n) (hk : 3 ≤ k) :
    ∃ H : Code n, RationalFourLabCertificate n k H := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨H, hrank, hweight⟩ := exists_good_fourfold_code n hn
  refine ⟨H, rational_fourLab_certificate n k H ?_ ?_ ?_ hweight hk⟩
  · simp only [Fintype.card_fin]
  · simp only [Fintype.card_fin]
  · simpa only [Fintype.card_fin] using hrank

#print axioms Extensions.ObservationFourLabConverse.low_source_localIntegralClosure_bound
#print axioms Extensions.ObservationFourLabConverse.low_source_operational
#print axioms Extensions.ObservationFourLabConverse.exists_fourLab_rational_separation

end Extensions.ObservationFourLabConverse
