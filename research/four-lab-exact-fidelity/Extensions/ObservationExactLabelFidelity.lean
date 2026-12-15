import Extensions.ObservationExactDecoder
import Extensions.ObservationExactIntegralDecoder
import Extensions.ObservationRealLabelQuantum

/-!
# Exact attained Bell optima for the actual complementary labelled sources

The already defined finite local decoder attains the exact weighted cover
bound, including its type-one branches. The operational sets below contain
literal complex-linear channels acting on the literal labelled source.
Their maxima are attained by that same decoder, for finite LOCC, the union
of the proved finite-depth integral closure classes, and the full CP/TP/PPT
channel class. No representation of arbitrary measurable policies is asserted.
-/

open Matrix Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationExactLabelFidelity

open BellCompletion
open ObservationCodedOperators ObservationCodedStates ObservationCodedLabels
open ObservationCodedDecoder ObservationCodedFidelity ObservationCodeExistence
open ObservationLabeledCover ObservationOperationalDecoder ObservationLocalOperations
open ObservationFiniteLOCC ObservationMeasuredLOCC ObservationExactIntegralDecoder
open ObservationRealLabelConditions ObservationRealLabelQuantum ObservationExactDecoder

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-- The actual input and output types of the operational Bell experiment.
The grouped input cut is BD | A(label,C); the output Bell target is BA. -/
abbrev CutChannel (I J L : Type) [Fintype I] [Fintype J] [Fintype L] :=
  Mat (CutSource I J L) →ₗ[ℂ] Mat (Bits I × Bits I)

/-- Attainable unconditional Bell overlaps of actual channels in a specified
operational class. The set contains no upper bound or assumed optimum. -/
def bellValues (P : CutChannel I J L → Prop)
    (W : Mat (LabelCoreIndex I J L)) : Set ℝ :=
  {v | ∃ F : CutChannel I J L, P F ∧ bellOverlap (F (labelCut W)) = v}

/-- A precise attained optimum: the concrete decoder belongs to both proved
local classes, attains the displayed value, and no CP/TP/PPT channel exceeds it.
The integral membership is a statement about the concrete depth-two channel. -/
structure ExactBellOptimum (H : Matrix I J Bit)
    (W : Mat (LabelCoreIndex I J L)) (v : ℝ) : Prop where
  finiteDecoder : FiniteLOCC (highMap (L := L) H)
  integralDecoder : LocalIntegralClosure 2 (highMap (L := L) H)
  decoderValue : bellOverlap (highMap H (labelCut W)) = v
  pptUpper : ∀ F : CutChannel I J L, IsPPTChannel F →
    bellOverlap (F (labelCut W)) ≤ v

/-- Every class containing this concrete decoder and contained in the proved
PPT class has the same attained maximum. -/
theorem ExactBellOptimum.isGreatest {H : Matrix I J Bit}
    {W : Mat (LabelCoreIndex I J L)} {v : ℝ} (h : ExactBellOptimum H W v)
    (P : CutChannel I J L → Prop) (hdecoder : P (highMap H))
    (hPPT : ∀ F, P F → IsPPTChannel F) : IsGreatest (bellValues P W) v := by
  refine ⟨⟨highMap H, hdecoder, h.decoderValue⟩, ?_⟩
  rintro w ⟨F, hF, rfl⟩
  exact h.pptUpper F (hPPT F hF)

theorem ExactBellOptimum.finiteLOCC_maximum {H : Matrix I J Bit}
    {W : Mat (LabelCoreIndex I J L)} {v : ℝ} (h : ExactBellOptimum H W v) :
    IsGreatest (bellValues (fun F => FiniteLOCC F) W) v :=
  h.isGreatest _ h.finiteDecoder (fun _ hF => hF.isPPTChannel)

theorem ExactBellOptimum.localIntegralClosure_maximum {H : Matrix I J Bit}
    {W : Mat (LabelCoreIndex I J L)} {v : ℝ} (h : ExactBellOptimum H W v) :
    IsGreatest (bellValues (fun F => ∃ n : ℕ, LocalIntegralClosure n F) W) v := by
  apply h.isGreatest _ ⟨2, h.integralDecoder⟩
  rintro F ⟨n, hF⟩
  exact hF.isPPTChannel

theorem ExactBellOptimum.ppt_maximum {H : Matrix I J Bit}
    {W : Mat (LabelCoreIndex I J L)} {v : ℝ} (h : ExactBellOptimum H W v) :
    IsGreatest (bellValues (fun F => IsPPTChannel F) W) v :=
  h.isGreatest _ h.finiteDecoder.isPPTChannel (fun _ hF => hF)

/-- Exact evaluation of the existing label-measurement decoder, with arbitrary
real weights. Positivity and normalization are unnecessary for this identity. -/
theorem labelDecode_exact (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    bellOverlap (labelDecode H (labelledCore H (fun l => (p l : ℂ)) c)) =
      labelFidelityBound H p c := by
  rw [labelDecode_labelledCore, bellOverlap_sum, labelFidelityBound]
  apply Finset.sum_congr rfl
  intro l _
  rw [bellOverlap_smul, bellOverlap_decode_codedCore]
  cases c l <;> rfl

/-- The same finite adaptive channel, on the actual grouped input, has the
exact weighted Bell fidelity. No postselection or discarded outcome is used. -/
theorem highMap_exact (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    bellOverlap (highMap H (labelCut (labelledCore H (fun l => (p l : ℂ)) c))) =
      labelFidelityBound H p c := by
  rw [highMap_overlap, labelDecode_exact]

/-- Exact weighted optimality for all nonnegative finite label families.
The actual source/decoder and the universal PPT bound are supplied internally. -/
theorem labelled_exact_optimum (H : Matrix I J Bit)
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (c : L → Bool) :
    ExactBellOptimum H (labelledCore H (fun l => (p l : ℂ)) c)
      (labelFidelityBound H p c) := by
  refine ⟨highMap_finiteLOCC H, highMap_localIntegralClosure H, highMap_exact H p c, ?_⟩
  intro F hF
  exact labelledCore_ppt_bound H p hp c F hF.1 hF.2.1 hF.2.2

/-- Normalization converts the exact weighted sum to the manuscript's high
formula, where false labels carry type one. -/
theorem labelFidelityBound_high (H : Matrix I J Bit)
    (p : L → ℝ) (c : L → Bool) (hsum : ∑ l, p l = 1) :
    labelFidelityBound H p c =
      1 - falseMass p c * (1 - totalWeight H / (Fintype.card (Bits I) : ℝ)) := by
  have he (l : L) :
      p l * (if c l then 1 else totalWeight H / (Fintype.card (Bits I) : ℝ)) =
        p l - (if c l then 0 else p l) *
          (1 - totalWeight H / (Fintype.card (Bits I) : ℝ)) := by
    cases c l
    · simp
      ring
    · simp
  simp only [labelFidelityBound, he, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
  rfl

/-- The complementary assignment has the manuscript's exact low formula. -/
theorem labelFidelityBound_low (H : Matrix I J Bit)
    (p : L → ℝ) (c : L → Bool) (hsum : ∑ l, p l = 1) :
    labelFidelityBound H p (fun l => !c l) =
      totalWeight H / (Fintype.card (Bits I) : ℝ) +
        falseMass p c * (1 - totalWeight H / (Fintype.card (Bits I) : ℝ)) := by
  have he (l : L) :
      p l * (if !c l then 1 else totalWeight H / (Fintype.card (Bits I) : ℝ)) =
        p l * (totalWeight H / (Fintype.card (Bits I) : ℝ)) +
          (if c l then 0 else p l) *
            (1 - totalWeight H / (Fintype.card (Bits I) : ℝ)) := by
    cases c l
    · simp
      ring
    · simp
  simp only [labelFidelityBound, he, Finset.sum_add_distrib, ← Finset.sum_mul,
    hsum, one_mul]
  rfl

theorem realHigh_exact_optimum (H : Matrix I J Bit)
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (c : L → Bool) (hsum : ∑ l, p l = 1) :
    ExactBellOptimum H (realHighSource H p c)
      (1 - falseMass p c * (1 - totalWeight H / (Fintype.card (Bits I) : ℝ))) := by
  rw [← labelFidelityBound_high H p c hsum]
  exact labelled_exact_optimum H p hp c

theorem realLow_exact_optimum (H : Matrix I J Bit)
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (c : L → Bool) (hsum : ∑ l, p l = 1) :
    ExactBellOptimum H (realLowSource H p c)
      (totalWeight H / (Fintype.card (Bits I) : ℝ) +
        falseMass p c * (1 - totalWeight H / (Fintype.card (Bits I) : ℝ))) := by
  rw [← labelFidelityBound_low H p c hsum]
  exact labelled_exact_optimum H p hp (fun l => !c l)

/-- Both literal complementary sources have attained exact optima. These
values are maxima in each explicitly defined operational class above. -/
theorem real_sources_exact_optima (H : Matrix I J Bit)
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (c : L → Bool) (hsum : ∑ l, p l = 1) :
    ExactBellOptimum H (realHighSource H p c)
        (1 - falseMass p c * (1 - totalWeight H / (Fintype.card (Bits I) : ℝ))) ∧
      ExactBellOptimum H (realLowSource H p c)
        (totalWeight H / (Fintype.card (Bits I) : ℝ) +
          falseMass p c * (1 - totalWeight H / (Fintype.card (Bits I) : ℝ))) :=
  ⟨realHigh_exact_optimum H p hp c hsum, realLow_exact_optimum H p hp c hsum⟩

#print axioms labelled_exact_optimum
#print axioms real_sources_exact_optima

end Extensions.ObservationExactLabelFidelity
