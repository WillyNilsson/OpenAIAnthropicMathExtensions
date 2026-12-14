import Extensions.ObservationCodedCover
import Extensions.ObservationCodeExistence
import Extensions.ObservationPPTBound
import Extensions.ObservationCodedFidelity

/-!
# A concrete converse for the labelled four-laboratory sources

The classical label remains inside laboratory C.  The actual state and its
positive partial-transpose cover are regrouped as BD versus A(label,C),
so the two input dimensions of the operational PPT channel may differ.
Every bound is derived from these explicit matrices and the channel's
complete positivity, trace preservation and complete PPT preservation.
-/

open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

namespace Extensions.ObservationLabeledCover

open ObservationCodedOperators ObservationCodedStates ObservationCodedLabels
open ObservationCodedDensity ObservationCodedCover ObservationCodeExistence
open ObservationCodedFidelity ObservationCodedPreparation ObservationComparison
open ObservationCodedDecoder
open BellCompletion BellChannelInput ObservationPPTBound
open BellChannelRepresentation (CompletelyPositive)
open PPTDistillationChannel (transposeConjugate)

variable {I J L : Type} [Fintype I] [Fintype J]

/-- Put the C label first, retaining all four original quantum registers. -/
def labelFront : LabelCoreIndex I J L ≃ (L × CoreIndex I J) where
  toFun x := (x.2.1.1, (x.1, (x.2.1.2, x.2.2)))
  invFun x := (x.2.1, ((x.1, x.2.2.1), x.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- An actual nonnormalized classical mixture, with the label at C. -/
def labelBlocks (p : L → ℝ)
    (X : L → Matrix (CoreIndex I J) (CoreIndex I J) ℂ) :
    Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ :=
  (controlledMatrix (fun l => p l • X l)).submatrix labelFront labelFront

theorem labelBlocks_posSemidef [Fintype L] (p : L → ℝ) (hp : ∀ l, 0 ≤ p l)
    (X : L → Matrix (CoreIndex I J) (CoreIndex I J) ℂ)
    (hX : ∀ l, (X l).PosSemidef) : (labelBlocks p X).PosSemidef :=
  (controlledMatrix_posSemidef _ (fun l => (hX l).smul (hp l))).submatrix labelFront

theorem labelBlocks_trace [Fintype L] (p : L → ℝ)
    (X : L → Matrix (CoreIndex I J) (CoreIndex I J) ℂ) :
    Matrix.trace (labelBlocks p X) = ∑ l, (p l : ℂ) * Matrix.trace (X l) := by
  have he : Matrix.trace (labelBlocks p X) =
      Matrix.trace (controlledMatrix (fun l => p l • X l)) :=
    Equiv.sum_comp labelFront (fun x => controlledMatrix (fun l => p l • X l) x x)
  rw [he, controlledMatrix_trace]
  simp only [Matrix.trace_smul, Complex.real_smul]

theorem labelBlocks_trace_re [Fintype L] (p : L → ℝ)
    (X : L → Matrix (CoreIndex I J) (CoreIndex I J) ℂ) :
    Third.rt (labelBlocks p X) = ∑ l, p l * Third.rt (X l) := by
  simp [Third.rt, labelBlocks_trace]

omit [Fintype I] [Fintype J] in
theorem labelBlocks_add (p : L → ℝ)
    (X Y : L → Matrix (CoreIndex I J) (CoreIndex I J) ℂ) :
    labelBlocks p (fun l => X l + Y l) = labelBlocks p X + labelBlocks p Y := by
  ext x y
  by_cases h : x.2.1.1 = y.2.1.1 <;>
    simp [labelBlocks, controlledMatrix, labelFront, h, smul_add]

omit [Fintype I] [Fintype J] in
theorem labelBlocks_sub (p : L → ℝ)
    (X Y : L → Matrix (CoreIndex I J) (CoreIndex I J) ℂ) :
    labelBlocks p (fun l => X l - Y l) = labelBlocks p X - labelBlocks p Y := by
  ext x y
  by_cases h : x.2.1.1 = y.2.1.1 <;>
    simp [labelBlocks, controlledMatrix, labelFront, h, smul_sub]

/-- The source matrix is exactly this classical block mixture.  A true
assignment selects type zero, as in the original physical construction. -/
theorem labelledCore_eq_labelBlocks (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    labelledCore H (fun l => (p l : ℂ)) c =
      labelBlocks p (fun l => codedCore H (!(c l))) := by
  ext x y
  simp [labelledCore_apply, labelBlocks, controlledMatrix, labelFront,
    Matrix.submatrix_apply, Matrix.smul_apply, Complex.real_smul]

/-- Partial transpose at B and D; the entire C label and helper remain on
the other side of the bipartition. -/
def labelPartialTransposeBD
    (W : Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ) :
    Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ :=
  fun x y => W ((x.1.1, y.1.2), (x.2.1, y.2.2))
    ((y.1.1, x.1.2), (y.2.1, x.2.2))

omit [Fintype I] [Fintype J] in
theorem labelPartialTransposeBD_blocks (p : L → ℝ)
    (X : L → Matrix (CoreIndex I J) (CoreIndex I J) ℂ) :
    labelPartialTransposeBD (labelBlocks p X) =
      labelBlocks p (fun l => partialTransposeBD (X l)) := rfl

/-- Explicit BD | A(label,C) regrouping, with no label discarded. -/
def labelCutEquiv : LabelCoreIndex I J L ≃
    ((Bits I × Helper J) × (Bits I × (L × Helper J))) where
  toFun x := ((x.1.2, x.2.2), (x.1.1, x.2.1))
  invFun x := ((x.2.1, x.1.1), (x.2.2, x.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def labelCut (W : Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ) :
    Matrix ((Bits I × Helper J) × (Bits I × (L × Helper J)))
      ((Bits I × Helper J) × (Bits I × (L × Helper J))) ℂ :=
  W.submatrix labelCutEquiv.symm labelCutEquiv.symm

omit [Fintype I] [Fintype J] in
theorem labelCut_partialTransposeBD
    (W : Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ) :
    labelCut (labelPartialTransposeBD W) = Third.pt (labelCut W) := rfl

omit [Fintype I] [Fintype J] in
theorem labelCut_posSemidef
    (W : Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ)
    (hW : W.PosSemidef) : (labelCut W).PosSemidef :=
  hW.submatrix labelCutEquiv.symm

theorem labelCut_trace [Fintype L]
    (W : Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ) :
    Matrix.trace (labelCut W) = Matrix.trace W :=
  Equiv.sum_comp labelCutEquiv.symm (fun x => W x x)

omit [Fintype I] [Fintype J] in
theorem labelCut_add
    (X Y : Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ) :
    labelCut (X + Y) = labelCut X + labelCut Y := rfl

omit [Fintype I] [Fintype J] in
theorem labelCut_sub
    (X Y : Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ) :
    labelCut (X - Y) = labelCut X - labelCut Y := rfl

/-- The operational PPT theorem uses the same normalized full Bell target
as the constructive phase decoder. -/
theorem phaseBell_zero_eq_bell :
    phaseBell (0 : Bits I) = (bell : Matrix (Bits I × Bits I) (Bits I × Bits I) ℂ) := by
  ext x y
  by_cases hx : x.1 = x.2 <;> by_cases hy : y.1 = y.2 <;>
    simp [phaseBell, character_zero, bell, bellVector, Matrix.vecMulVec_apply,
      Matrix.smul_apply, Complex.real_smul, hx, hy]

theorem bellOverlap_eq_rt (W : Matrix (Bits I × Bits I) (Bits I × Bits I) ℂ) :
    bellOverlap W = Third.rt ((bell : Matrix (Bits I × Bits I) (Bits I × Bits I) ℂ) * W) := by
  rw [bellOverlap, phaseBell_zero_eq_bell]
  rfl

/-- The actual weighted cover has exactly the same label placement and core
assignment as the source matrix. -/
def labelCover (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ :=
  labelBlocks p (fun l => typedCover H (!(c l)))

theorem labelCover_posSemidef [Fintype L] (H : Matrix I J Bit)
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (c : L → Bool) :
    (labelCover H p c).PosSemidef :=
  labelBlocks_posSemidef p hp _ (fun l => typedCover_posSemidef H (!(c l)))

theorem labelCover_add_posSemidef [Fintype L] (H : Matrix I J Bit)
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (c : L → Bool) :
    (labelCover H p c +
      labelPartialTransposeBD (labelledCore H (fun l => (p l : ℂ)) c)).PosSemidef := by
  rw [labelCover, labelledCore_eq_labelBlocks, labelPartialTransposeBD_blocks,
    ← labelBlocks_add]
  exact labelBlocks_posSemidef p hp _
    (fun l => typedCover_add_posSemidef H (!(c l)))

theorem labelCover_sub_posSemidef [Fintype L] (H : Matrix I J Bit)
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (c : L → Bool) :
    (labelCover H p c -
      labelPartialTransposeBD (labelledCore H (fun l => (p l : ℂ)) c)).PosSemidef := by
  rw [labelCover, labelledCore_eq_labelBlocks, labelPartialTransposeBD_blocks,
    ← labelBlocks_sub]
  exact labelBlocks_posSemidef p hp _
    (fun l => typedCover_sub_posSemidef H (!(c l)))

/-- True labels select type zero, with cover trace d; false labels select
type one, with cover trace equal to the full code weight. -/
theorem labelCover_trace_re [Fintype L] (H : Matrix I J Bit)
    (p : L → ℝ) (c : L → Bool) :
    Third.rt (labelCover H p c) =
      ∑ l, p l * (if c l then (Fintype.card (Bits I) : ℝ) else totalWeight H) := by
  rw [labelCover, labelBlocks_trace_re]
  apply Finset.sum_congr rfl
  intro l _
  change p l * (Matrix.trace (typedCover H (!(c l)))).re = _
  rw [typedCover_trace_re]
  cases hc : c l <;> rfl

/-- The exact weighted bound supplied by the two actual core covers. -/
def labelFidelityBound [Fintype L] (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) : ℝ :=
  ∑ l, p l * (if c l then 1 else totalWeight H / (Fintype.card (Bits I) : ℝ))

theorem codeFraction_nonneg (H : Matrix I J Bit) :
    0 ≤ totalWeight H / (Fintype.card (Bits I) : ℝ) := by
  apply div_nonneg
  · exact Finset.sum_nonneg (fun u _ => wordWeight_nonneg H u)
  · positivity

theorem labelCover_trace_div [Fintype L] (H : Matrix I J Bit)
    (p : L → ℝ) (c : L → Bool) :
    Third.rt (labelCover H p c) / (Fintype.card (Bits I) : ℝ) =
      labelFidelityBound H p c := by
  have hd : (Fintype.card (Bits I) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [labelCover_trace_re, Finset.sum_div, labelFidelityBound]
  apply Finset.sum_congr rfl
  intro l _
  cases hc : c l
  · simp [mul_div_assoc]
  · simp only [ite_true, mul_one]
    exact mul_div_cancel_right₀ _ hd

omit [Fintype I] [Fintype J] in
/-- A normalized nonnegative mixture costs at most its type-one bound plus
the mass of labels carrying type zero.  No upper bound on the former is used. -/
theorem label_mixture_le [Fintype L] (p : L → ℝ) (hp : ∀ l, 0 ≤ p l)
    (hsum : ∑ l, p l = 1) (c : L → Bool) (f : ℝ) (hf : 0 ≤ f) :
    (∑ l, p l * (if c l then 1 else f)) ≤ f + ∑ l, if c l then p l else 0 := by
  calc
    _ ≤ ∑ l, (p l * f + (if c l then p l else 0)) := by
      apply Finset.sum_le_sum
      intro l _
      cases hc : c l
      · simp
      · simp only [ite_true, mul_one]
        exact le_add_of_nonneg_left (mul_nonneg (hp l) hf)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]

/-- Reversing the rational assignment puts type zero only on the small
negative-sign label mass.  This uses the proved distribution and bias. -/
theorem negative_tag_mass_upper {R k : ℕ} (hR : 1 < R) :
    (∑ l : Tag R k, if !choice l then tagProb l else 0) ≤ 1 / ((R : ℝ) - 1) := by
  have hsum : (∑ l : Tag R k, if choice l then tagProb l else 0) +
      (∑ l : Tag R k, if !choice l then tagProb l else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← (tag_distribution (k := k) hR).2]
    apply Finset.sum_congr rfl
    intro l _
    cases hc : choice l <;> simp
  have hpos := positive_tag_mass_lower (k := k) hR
  linarith

theorem labelFidelityBound_rationalMinus_le (H : Matrix I J Bit)
    {R k : ℕ} (hR : 1 < R) :
    labelFidelityBound H (fun l : Tag R k => tagProb l) (fun l => !choice l) ≤
      totalWeight H / (Fintype.card (Bits I) : ℝ) + 1 / ((R : ℝ) - 1) := by
  exact (label_mixture_le tagProb (fun l => ((tag_distribution hR).1 l).le)
    (tag_distribution hR).2 (fun l : Tag R k => !choice l)
    (totalWeight H / (Fintype.card (Bits I) : ℝ)) (codeFraction_nonneg H)).trans
      (add_le_add le_rfl (negative_tag_mass_upper hR))

/-- Universal squared-Bell-fidelity bound for every actual CP, TP and
completely PPT-preserving channel on the unequal BD | A(label,C) inputs. -/
theorem labelledCore_ppt_bound [Fintype L] (H : Matrix I J Bit)
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (c : L → Bool)
    (F : Mat ((Bits I × Helper J) × (Bits I × (L × Helper J))) →ₗ[ℂ]
      Mat (Bits I × Bits I))
    (hcp : CompletelyPositive F)
    (htp : ∀ X, (F X).trace = X.trace)
    (hppt : CompletelyPositive (transposeConjugate F)) :
    bellOverlap (F (labelCut (labelledCore H (fun l => (p l : ℂ)) c))) ≤
      labelFidelityBound H p c := by
  have hplus := (labelCut_posSemidef _ (labelCover_add_posSemidef H p hp c)).nonneg
  have hminus := (labelCut_posSemidef _ (labelCover_sub_posSemidef H p hp c)).nonneg
  rw [labelCut_add, labelCut_partialTransposeBD] at hplus
  rw [labelCut_sub, labelCut_partialTransposeBD] at hminus
  rw [bellOverlap_eq_rt]
  calc
    _ ≤ Third.rt (labelCut (labelCover H p c)) / (Fintype.card (Bits I) : ℝ) :=
      bell_overlap_le_majorant F hcp htp hppt _ _ hplus hminus
    _ = labelFidelityBound H p c := by
      change (Matrix.trace (labelCut (labelCover H p c))).re / _ = _
      rw [labelCut_trace]
      exact labelCover_trace_div H p c

/-- The actual reversed-label source has the code converse plus the proved
small type-zero label mass.  No fidelity or trace-norm assumption remains. -/
theorem rationalCoreMinus_ppt_bound (H : Matrix I J Bit)
    {R k : ℕ} (hR : 1 < R)
    (F : Mat ((Bits I × Helper J) × (Bits I × (Tag R k × Helper J))) →ₗ[ℂ]
      Mat (Bits I × Bits I))
    (hcp : CompletelyPositive F)
    (htp : ∀ X, (F X).trace = X.trace)
    (hppt : CompletelyPositive (transposeConjugate F)) :
    bellOverlap (F (labelCut (rationalCoreMinus H R k))) ≤
      totalWeight H / (Fintype.card (Bits I) : ℝ) + 1 / ((R : ℝ) - 1) := by
  exact (labelledCore_ppt_bound H tagProb (fun l => ((tag_distribution hR).1 l).le)
    (fun l : Tag R k => !choice l) F hcp htp hppt).trans
      (labelFidelityBound_rationalMinus_le H hR)

/-- Choosing the rational-label parameter `R = d²+1` makes the extra
type-zero contribution exactly at most `d⁻²`, for the same actual source. -/
theorem rationalCoreMinus_ppt_bound_dimension (H : Matrix I J Bit) (k : ℕ)
    (F : Mat ((Bits I × Helper J) ×
        (Bits I × (Tag (Fintype.card (Bits I)^2 + 1) k × Helper J))) →ₗ[ℂ]
      Mat (Bits I × Bits I))
    (hcp : CompletelyPositive F)
    (htp : ∀ X, (F X).trace = X.trace)
    (hppt : CompletelyPositive (transposeConjugate F)) :
    bellOverlap (F (labelCut
      (rationalCoreMinus H (Fintype.card (Bits I)^2 + 1) k))) ≤
      totalWeight H / (Fintype.card (Bits I) : ℝ) +
        1 / (Fintype.card (Bits I) : ℝ)^2 := by
  have hR : 1 < Fintype.card (Bits I)^2 + 1 := by
    have hd : 0 < Fintype.card (Bits I) := Fintype.card_pos
    have hp : 0 < Fintype.card (Bits I)^2 := pow_pos hd _
    omega
  have h := rationalCoreMinus_ppt_bound H hR F hcp htp hppt
  have he : (((Fintype.card (Bits I)^2 + 1 : ℕ) : ℝ) - 1) =
      (Fintype.card (Bits I) : ℝ)^2 := by
    push_cast
    ring
  rwa [he] at h

#print axioms Extensions.ObservationLabeledCover.labelCover_add_posSemidef
#print axioms Extensions.ObservationLabeledCover.labelCover_sub_posSemidef
#print axioms Extensions.ObservationLabeledCover.rationalCoreMinus_ppt_bound
#print axioms Extensions.ObservationLabeledCover.rationalCoreMinus_ppt_bound_dimension

end Extensions.ObservationLabeledCover
