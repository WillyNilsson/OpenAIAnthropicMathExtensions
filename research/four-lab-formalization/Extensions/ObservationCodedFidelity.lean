import Extensions.ObservationCodedDecoder
import Extensions.ObservationCodedLabels

/-!
# An actual high-fidelity decoder for the labelled coded source

Laboratory C measures its label, and the complete local decoder is applied
to the core registers.  Every outcome is included.  The pure Bell overlap is
bounded below using the actual positive output on the type-one branches.
No converse or optimality of the type-one conversion is asserted here.
-/

open Finset Matrix
open scoped Classical ComplexOrder
noncomputable section

namespace Extensions.ObservationCodedFidelity

open ObservationCodedOperators ObservationCodedPreparation ObservationCodedDecoder
open ObservationCodedStates ObservationCodedLabels ObservationComparison

variable {I J L : Type*} [Fintype I] [Fintype J]

theorem phaseBell_zero_mul_self :
    phaseBell (0 : Bits I) * phaseBell (0 : Bits I) = phaseBell (0 : Bits I) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases hab : a = b <;> by_cases hcd : c = d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, phaseBell, hab, hcd,
      character_zero, mul_ite, ite_mul]

/-- Squared fidelity with the full standard Bell state, expressed as its
pure-state test probability. -/
def bellOverlap (W : Matrix (Terminal I) (Terminal I) ℂ) : ℝ :=
  (Matrix.trace (phaseBell (0 : Bits I) * W)).re

theorem bellOverlap_nonneg (W : Matrix (Terminal I) (Terminal I) ℂ)
    (hW : W.PosSemidef) : 0 ≤ bellOverlap W := by
  have hP := (phaseBell_posSemidef (0 : Bits I)).isHermitian.eq
  have ht := (hW.mul_mul_conjTranspose_same (phaseBell (0 : Bits I))).trace_nonneg
  rw [hP, Matrix.trace_mul_cycle, phaseBell_zero_mul_self] at ht
  exact (Complex.nonneg_iff.mp ht).1

theorem bellOverlap_bell : bellOverlap (phaseBell (0 : Bits I)) = 1 := by
  rw [bellOverlap, phaseBell_zero_mul_self, phaseBell_trace]
  rfl

theorem bellOverlap_sum {K : Type*} [Fintype K]
    (W : K → Matrix (Terminal I) (Terminal I) ℂ) :
    bellOverlap (∑ k, W k) = ∑ k, bellOverlap (W k) := by
  simp [bellOverlap, Matrix.mul_sum, Matrix.trace_sum]

theorem bellOverlap_smul (p : ℝ) (W : Matrix (Terminal I) (Terminal I) ℂ) :
    bellOverlap (p • W) = p * bellOverlap W := by
  simp [bellOverlap, Matrix.trace_smul, Complex.real_smul]

/-- Move only the classical label to the final factor for its local
computational-basis measurement. -/
def labelToEnd : LabelCoreIndex I J L ≃ (CoreIndex I J × L) where
  toFun x := ((x.1, (x.2.1.2, x.2.2)), x.2.1.1)
  invFun x := (x.1.1, ((x.2, x.1.2.1), x.1.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- A single label-measurement branch at C, with all quantum registers
unchanged. -/
def eraseLabel (l : L) : Matrix (CoreIndex I J) (LabelCoreIndex I J L) ℂ :=
  (helperMeasure (T := CoreIndex I J) l).submatrix id labelToEnd

theorem eraseLabel_apply (l : L) (x : CoreIndex I J) (y : LabelCoreIndex I J L) :
    eraseLabel (I := I) (J := J) l x y =
      (if (y.1, (y.2.1.2, y.2.2)) = x then 1 else 0) *
        (if y.2.1.1 = l then 1 else 0) := by
  by_cases hx : (y.1, (y.2.1.2, y.2.2)) = x <;>
    by_cases hl : y.2.1.1 = l <;>
      simp [eraseLabel, helperMeasure, labelToEnd, hx, hl]

theorem eraseLabel_complete [Fintype L] :
    (∑ l : L, (eraseLabel (I := I) (J := J) l)ᴴ * eraseLabel (I := I) (J := J) l) = 1 := by
  have he (l : L) : (eraseLabel (I := I) (J := J) l)ᴴ * eraseLabel (I := I) (J := J) l =
      ((helperMeasure (T := CoreIndex I J) l)ᴴ * helperMeasure l).submatrix
        labelToEnd labelToEnd := by
    simp only [eraseLabel, Matrix.conjTranspose_submatrix]
    exact (Matrix.submatrix_mul_equiv
      (helperMeasure (T := CoreIndex I J) l)ᴴ (helperMeasure (T := CoreIndex I J) l)
      labelToEnd (Equiv.refl (CoreIndex I J)) labelToEnd)
  simp_rw [he]
  have hsum : (∑ l : L,
      ((helperMeasure (T := CoreIndex I J) l)ᴴ * helperMeasure l).submatrix
        labelToEnd labelToEnd) =
      (∑ l : L, (helperMeasure (T := CoreIndex I J) l)ᴴ * helperMeasure l).submatrix
        labelToEnd labelToEnd := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.submatrix_apply]
  rw [hsum, helperMeasure_complete]
  ext x y
  by_cases h : x = y <;>
    simp only [Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq, h, ↓reduceIte]

theorem eraseLabel_block [Fintype L] (l : L)
    (W : Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ)
    (x y : CoreIndex I J) :
    (eraseLabel (I := I) (J := J) l * W * (eraseLabel (I := I) (J := J) l)ᴴ) x y =
      W (x.1, ((l, x.2.1), x.2.2)) (y.1, ((l, y.2.1), y.2.2)) := by
  have he : eraseLabel (I := I) (J := J) l * W * (eraseLabel (I := I) (J := J) l)ᴴ =
      helperMeasure l * (W.submatrix labelToEnd.symm labelToEnd.symm) *
        (helperMeasure (T := CoreIndex I J) l)ᴴ := by
    simp only [eraseLabel, Matrix.conjTranspose_submatrix]
    have ht := Matrix.submatrix_id_mul_right
      (helperMeasure (T := CoreIndex I J) l) W id labelToEnd
    simp only [Matrix.submatrix_id_id] at ht
    rw [ht, Matrix.mul_assoc, Matrix.submatrix_id_mul_left, ← Matrix.mul_assoc]
  rw [he, helperMeasure_block]
  rfl

theorem eraseLabel_labelledCore [Fintype L]
    (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) (l : L) :
    eraseLabel (I := I) (J := J) l * labelledCore H (fun a => (p a : ℂ)) c * (eraseLabel (I := I) (J := J) l)ᴴ =
      p l • codedCore H (!(c l)) := by
  ext x y
  simp [eraseLabel_block, labelledCore_apply, Matrix.smul_apply, Complex.real_smul]

/-- Actual Kraus branch of label measurement followed by the helper/phase
decoder.  Its finite outcomes are the local C label and the two helper bases. -/
def labelDecoderKraus (H : Matrix I J Bit) (l : L) (q : RecordBasis J) :
    Matrix (Terminal I) (LabelCoreIndex I J L) ℂ :=
  decoderKraus H q * eraseLabel (I := I) (J := J) l

theorem labelDecoderKraus_apply (H : Matrix I J Bit) (l : L) (q : RecordBasis J)
    (a : Terminal I) (z : LabelCoreIndex I J L) :
    labelDecoderKraus H l q a z =
      decoderKraus H q a (z.1, (z.2.1.2, z.2.2)) *
        (if z.2.1.1 = l then 1 else 0) := by
  simp [labelDecoderKraus, Matrix.mul_apply, eraseLabel_apply, mul_ite]

/-- Each branch consists of A's identity, B's unitary phase correction,
C's local measurement of its label and helper, and D's helper measurement.
Only the classical helper outcomes determine the correction at B. -/
theorem labelDecoderKraus_local_form (H : Matrix I J Bit) (l : L)
    (q : RecordBasis J) (a : Terminal I) (z : LabelCoreIndex I J L) :
    labelDecoderKraus H l q a z =
      (1 : Matrix (Bits I) (Bits I) ℂ) a.1 z.1.1 *
      phaseMatrix (announcedPhase H q) a.2 z.1.2 *
      basisBra (l, q.1) () z.2.1 * basisBra q.2 () z.2.2 := by
  rw [labelDecoderKraus_apply, decoderKraus_local_form]
  by_cases hl : z.2.1.1 = l <;>
    simp [basisBra, Prod.ext_iff, hl]

theorem labelDecoderKraus_complete [Fintype L] (H : Matrix I J Bit) :
    (∑ l : L, ∑ q : RecordBasis J,
      (labelDecoderKraus H l q)ᴴ * labelDecoderKraus H l q) = 1 := by
  have he (l : L) : (∑ q : RecordBasis J,
      (labelDecoderKraus H l q)ᴴ * labelDecoderKraus H l q) =
        (eraseLabel (I := I) (J := J) l)ᴴ * eraseLabel (I := I) (J := J) l := by
    simp only [labelDecoderKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [← Matrix.mul_assoc (decoderKraus H _)ᴴ (decoderKraus H _)]
    rw [← Matrix.mul_sum, ← Matrix.sum_mul, decoderKraus_complete,
      Matrix.one_mul]
  simp_rw [he]
  exact eraseLabel_complete

/-- The unconditional output of the complete finite local protocol. -/
def labelDecode [Fintype L] (H : Matrix I J Bit)
    (W : Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ) :
    Matrix (Terminal I) (Terminal I) ℂ :=
  ∑ l : L, decode H (eraseLabel (I := I) (J := J) l * W * (eraseLabel (I := I) (J := J) l)ᴴ)

theorem labelDecode_eq_kraus [Fintype L] (H : Matrix I J Bit)
    (W : Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ) :
    labelDecode H W = ∑ l : L, ∑ q : RecordBasis J,
      labelDecoderKraus H l q * W * (labelDecoderKraus H l q)ᴴ := by
  simp only [labelDecode, decode, labelDecoderKraus, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem labelDecode_posSemidef [Fintype L] (H : Matrix I J Bit)
    (W : Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ)
    (hW : W.PosSemidef) : (labelDecode H W).PosSemidef :=
  Matrix.posSemidef_sum univ (fun l _ =>
    decode_posSemidef H _ (hW.mul_mul_conjTranspose_same (eraseLabel l)))

theorem labelDecode_trace [Fintype L] (H : Matrix I J Bit)
    (W : Matrix (LabelCoreIndex I J L) (LabelCoreIndex I J L) ℂ) :
    Matrix.trace (labelDecode H W) = Matrix.trace W := by
  calc
    Matrix.trace (labelDecode H W) = ∑ l : L,
        Matrix.trace (W * ((eraseLabel (I := I) (J := J) l)ᴴ * eraseLabel l)) := by
      simp only [labelDecode, Matrix.trace_sum, decode_trace]
      apply Finset.sum_congr rfl
      intro l _
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    _ = Matrix.trace (W * ∑ l : L,
        (eraseLabel (I := I) (J := J) l)ᴴ * eraseLabel l) := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = Matrix.trace W := by rw [eraseLabel_complete, Matrix.mul_one]

theorem labelDecode_labelledCore [Fintype L]
    (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    labelDecode H (labelledCore H (fun l => (p l : ℂ)) c) =
      ∑ l : L, p l • decode H (codedCore H (!(c l))) := by
  simp only [labelDecode, eraseLabel_labelledCore, decode_smul]

/-- The actual protocol's Bell-test probability is at least the mass of its
type-zero branches.  Positivity of every other branch is derived. -/
theorem labelDecode_overlap_lower [Fintype L]
    (H : Matrix I J Bit) (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (c : L → Bool) :
    (∑ l : L, if c l then p l else 0) ≤
      bellOverlap (labelDecode H (labelledCore H (fun l => (p l : ℂ)) c)) := by
  rw [labelDecode_labelledCore, bellOverlap_sum]
  apply Finset.sum_le_sum
  intro l _
  rw [bellOverlap_smul]
  cases hc : c l
  · simp only [Bool.false_eq_true, if_false, Bool.not_false]
    exact mul_nonneg (hp l)
      (bellOverlap_nonneg _ (decode_posSemidef H _ (codedCore_posSemidef H true)))
  · simp only [ite_true, Bool.not_true, decode_type_zero_core, bellOverlap_bell, mul_one]
    exact le_rfl

theorem positive_tag_mass {R k : ℕ} (hR : 1 < R) :
    (∑ a : Tag R k, if choice a then tagProb a else 0) =
      (1 + ∑ a : Tag R k, tagSign a * tagProb a) / 2 := by
  have ha (a : Tag R k) :
      2 * (if choice a then tagProb a else 0) = tagProb a + tagSign a * tagProb a := by
    have hs : tagSign a = 1 ∨ tagSign a = -1 := (abs_eq (by norm_num)).mp (tag_sign a)
    rcases hs with hs | hs
    · simp [choice, hs]
      ring
    · norm_num [choice, hs]
  have ht := congrArg (fun f : Tag R k → ℝ => ∑ a, f a) (funext ha)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, (tag_distribution hR).2] at ht
  linarith

theorem positive_tag_mass_lower {R k : ℕ} (hR : 1 < R) :
    1 - 1 / ((R : ℝ) - 1) ≤ ∑ a : Tag R k, if choice a then tagProb a else 0 := by
  rw [positive_tag_mass hR]
  have hb := label_bias (k := k) hR
  have he : 2 / ((R : ℝ) - 1) = 2 * (1 / ((R : ℝ) - 1)) := by ring
  rw [he] at hb
  linarith

/-- A quantitative achievable bound for the actual rational labelled source
and the complete four-local measurement-and-correction protocol above. -/
theorem rationalCorePlus_overlap_lower (H : Matrix I J Bit) {R k : ℕ} (hR : 1 < R) :
    1 - 1 / ((R : ℝ) - 1) ≤ bellOverlap (labelDecode H (rationalCorePlus H R k)) := by
  exact (positive_tag_mass_lower (k := k) hR).trans
    (labelDecode_overlap_lower H tagProb
      (fun a => ((tag_distribution hR).1 a).le) choice)

/-- The protocol output is an actual density matrix, with the proved Bell
overlap bound.  No optimality or converse hypothesis is part of the statement. -/
theorem rationalCorePlus_decoder (H : Matrix I J Bit) {R k : ℕ} (hR : 1 < R) :
    (labelDecode H (rationalCorePlus H R k)).PosSemidef ∧
      Matrix.trace (labelDecode H (rationalCorePlus H R k)) = 1 ∧
      1 - 1 / ((R : ℝ) - 1) ≤ bellOverlap (labelDecode H (rationalCorePlus H R k)) := by
  exact ⟨labelDecode_posSemidef H _ (rationalCorePlus_posSemidef H hR),
    (labelDecode_trace H _).trans (rationalCorePlus_trace H hR),
    rationalCorePlus_overlap_lower H hR⟩

/-- Choosing the rational-label parameter as one plus the square of the
terminal dimension gives the stated inverse-square achievable Bell error. -/
theorem rationalCorePlus_overlap_dimension_bound (H : Matrix I J Bit) (k : ℕ) :
    1 - 1 / (Fintype.card (Bits I) : ℝ) ^ 2 ≤
      bellOverlap (labelDecode H
        (rationalCorePlus H (Fintype.card (Bits I) ^ 2 + 1) k)) := by
  have hd : 0 < Fintype.card (Bits I) := Fintype.card_pos
  have hR : 1 < Fintype.card (Bits I) ^ 2 + 1 := by nlinarith
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_sub_cancel_right] using
    (rationalCorePlus_overlap_lower H (k := k) hR)

end Extensions.ObservationCodedFidelity

#print axioms Extensions.ObservationCodedFidelity.labelDecoderKraus_local_form
#print axioms Extensions.ObservationCodedFidelity.labelDecoderKraus_complete
#print axioms Extensions.ObservationCodedFidelity.rationalCorePlus_decoder
#print axioms Extensions.ObservationCodedFidelity.rationalCorePlus_overlap_dimension_bound
