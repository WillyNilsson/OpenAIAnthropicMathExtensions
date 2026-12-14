import Extensions.ObservationFiniteLOCC
import Extensions.ObservationLabeledCover

/-!
# The constructive Bell decoder as an actual adaptive local protocol

The protocol first measures the complete C record, including its label,
and communicates that outcome.  It then measures D and applies the known
phase correction at B.  In the BD | AC grouping these are a right-local
instrument followed by an outcome-dependent left-local instrument.  The
matrix identity below connects that grammar with the already proved
four-laboratory decoder, including every outcome and its normalization.
-/

noncomputable section
open Matrix Finset
open scoped Classical ComplexOrder MatrixOrder Kronecker

namespace Extensions.ObservationOperationalDecoder

open ObservationCodedOperators ObservationCodedPreparation ObservationCodedDecoder
open ObservationCodedFidelity ObservationCodedLabels ObservationLabeledCover
open ObservationLocalOperations ObservationFiniteLOCC BellCompletion

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-- D is measured and B is corrected using both announced helper records. -/
def leftDecoderKraus (H : Matrix I J Bit) (c d : Helper J) :
    Matrix (Bits I) (Bits I × Helper J) ℂ :=
  phaseMatrix (announcedPhase H (c,d)) * helperMeasure d

theorem leftDecoderKraus_complete (H : Matrix I J Bit) (c : Helper J) :
    (∑ d, (leftDecoderKraus H c d)ᴴ * leftDecoderKraus H c d) = 1 := by
  have he (d : Helper J) :
      (leftDecoderKraus H c d)ᴴ * leftDecoderKraus H c d =
        (helperMeasure (T := Bits I) d)ᴴ * helperMeasure d := by
    simp only [leftDecoderKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (phaseMatrix (announcedPhase H (c,d)))ᴴ
      (phaseMatrix (announcedPhase H (c,d))), phaseMatrix_star_mul, Matrix.one_mul]
  simp_rw [he]
  exact helperMeasure_complete

theorem leftDecoderKraus_apply (H : Matrix I J Bit) (c d : Helper J)
    (a : Bits I) (z : Bits I × Helper J) :
    leftDecoderKraus H c d a z =
      phaseMatrix (announcedPhase H (c,d)) a z.1 * (if z.2 = d then 1 else 0) := by
  simp [leftDecoderKraus, Matrix.mul_apply, helperMeasure, mul_ite]

def afterC (H : Matrix I J Bit) (c : Helper J) :
    Mat ((Bits I × Helper J) × Bits I) →ₗ[ℂ] Mat (Bits I × Bits I) :=
  leftStep (leftDecoderKraus H c) (fun _ => LinearMap.id)

def highMap (H : Matrix I J Bit) :
    Mat ((Bits I × Helper J) × (Bits I × (L × Helper J))) →ₗ[ℂ]
      Mat (Bits I × Bits I) :=
  rightStep (fun lc : L × Helper J => helperMeasure (T := Bits I) lc)
    (fun lc => afterC H lc.2)

theorem highMap_finiteLOCC (H : Matrix I J Bit) : FiniteLOCC (highMap (L := L) H) := by
  apply FiniteLOCC.right _ helperMeasure_complete
  intro lc
  exact FiniteLOCC.left _ (leftDecoderKraus_complete H lc.2) _ (fun _ => .done)

/-- The old four-laboratory Kraus matrix, with input BD | AC and output BA. -/
def cutDecoderKraus (H : Matrix I J Bit) (l : L) (q : RecordBasis J) :
    Matrix (Bits I × Bits I) ((Bits I × Helper J) × (Bits I × (L × Helper J))) ℂ :=
  (labelDecoderKraus H l q).submatrix (Equiv.prodComm _ _) labelCutEquiv.symm

omit [Fintype L] in
theorem cutDecoderKraus_factor (H : Matrix I J Bit) (l : L) (q : RecordBasis J) :
    cutDecoderKraus H l q = leftDecoderKraus H q.1 q.2 ⊗ₖ
      helperMeasure (T := Bits I) (l,q.1) := by
  ext ⟨b,a⟩ ⟨⟨b',d⟩,⟨a',⟨l',c⟩⟩⟩
  simp only [cutDecoderKraus, Matrix.submatrix_apply, Equiv.prodComm_apply,
    labelCutEquiv, Equiv.coe_fn_symm_mk, labelDecoderKraus_local_form,
    Matrix.kroneckerMap_apply, leftDecoderKraus_apply, helperMeasure, basisBra,
    Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem highMap_apply (H : Matrix I J Bit)
    (W : Mat ((Bits I × Helper J) × (Bits I × (L × Helper J)))) :
    highMap H W = ∑ l : L, ∑ q : RecordBasis J,
      cutDecoderKraus H l q * W * (cutDecoderKraus H l q)ᴴ := by
  simp only [highMap, afterC, rightStep, leftStep, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.id_apply, sandwich_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  rw [cutDecoderKraus_factor]
  have hmul : (leftDecoderKraus H c d ⊗ₖ (1 : Mat (Bits I))) *
      ((1 : Mat (Bits I × Helper J)) ⊗ₖ helperMeasure (T := Bits I) (l,c)) =
        leftDecoderKraus H c d ⊗ₖ helperMeasure (T := Bits I) (l,c) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [← hmul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem highMap_labelCut (H : Matrix I J Bit)
    (W : Mat (LabelCoreIndex I J L)) :
    highMap H (labelCut W) =
      (labelDecode H W).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
  rw [highMap_apply, labelDecode_eq_kraus]
  have he (l : L) (q : RecordBasis J) :
      cutDecoderKraus H l q * labelCut W * (cutDecoderKraus H l q)ᴴ =
        (labelDecoderKraus H l q * W * (labelDecoderKraus H l q)ᴴ).submatrix
          (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    simp only [cutDecoderKraus, labelCut, Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp_rw [he]
  ext x y
  simp [Matrix.sum_apply]

theorem bellOverlap_swap (W : Mat (Bits I × Bits I)) :
    bellOverlap (W.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)) =
      bellOverlap W := by
  have hb : (phaseBell (0 : Bits I)).submatrix (Equiv.prodComm _ _)
      (Equiv.prodComm _ _) = phaseBell (0 : Bits I) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [phaseBell, character_zero, eq_comm]
  rw [bellOverlap, ← hb, Matrix.submatrix_mul_equiv]
  exact congrArg Complex.re
    (Equiv.sum_comp (Equiv.prodComm (Bits I) (Bits I))
      (fun p => (phaseBell (0 : Bits I) * W) p p))

/-- The finite adaptive local channel attains the original complete
decoder's exact unconditional Bell overlap on every labelled input. -/
theorem highMap_overlap (H : Matrix I J Bit) (W : Mat (LabelCoreIndex I J L)) :
    bellOverlap (highMap H (labelCut W)) = bellOverlap (labelDecode H W) := by
  rw [highMap_labelCut, bellOverlap_swap]

end Extensions.ObservationOperationalDecoder
