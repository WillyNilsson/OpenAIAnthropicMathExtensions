import Extensions.ObservationCodedPreparation
import Extensions.ObservationCodedStates

/-!
# An actual finite local decoder for the type-zero coded state

The two helpers measure in their computational bases and announce their
outcomes. Their flag sum determines the raw phase string. Laboratory B then
applies the diagonal binary phase correction; A is unchanged. The local
measurement families and correction are complete, and the resulting
unconditional quantum output is computed on the actual prepared state.
-/

open Finset Matrix
open scoped Classical ComplexOrder Kronecker
noncomputable section

namespace Extensions.ObservationCodedDecoder

open ObservationCodedOperators ObservationCodedPreparation

variable {I J : Type*}

@[simp] theorem conj_character [Fintype I] (x a : Bits I) :
    (starRingEnd ℂ) (character x a) = character x a := star_character x a

abbrev Terminal (I : Type*) := Bits I × Bits I
abbrev RecordBasis (J : Type*) := Helper J × Helper J
abbrev SourceBasis (I J : Type*) := Terminal I × RecordBasis J

/-- Destructive computational-basis measurement at one laboratory. -/
def basisBra {Q : Type*} (q : Q) : Matrix Unit Q ℂ :=
  fun _ r => if r = q then 1 else 0

/-- All local outcomes are retained, so this is a complete measurement. -/
theorem basisBra_complete {Q : Type*} [Fintype Q] [DecidableEq Q] :
    (∑ q : Q, (basisBra q)ᴴ * basisBra q) = (1 : Matrix Q Q ℂ) := by
  ext r s
  by_cases hrs : r = s
  · subst s
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      basisBra]
  · simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      basisBra, hrs]

/-- The phase correction acts only at terminal B. -/
def phaseMatrix [Fintype I] (x : Bits I) : Matrix (Bits I) (Bits I) ℂ :=
  Matrix.diagonal (character x)

theorem phaseMatrix_star_mul [Fintype I] (x : Bits I) :
    (phaseMatrix x)ᴴ * phaseMatrix x = 1 := by
  ext a b
  by_cases hab : a = b
  · subst b
    simp [phaseMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal, character_mul_self]
  · simp [phaseMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal, hab, Ne.symm hab]

def phaseUnitary [Fintype I] (x : Bits I) : Matrix.unitaryGroup (Bits I) ℂ :=
  ⟨phaseMatrix x, by rw [Matrix.mem_unitaryGroup_iff']; exact phaseMatrix_star_mul x⟩

/-- The simultaneous helper outcomes, with the terminal systems untouched. -/
def helperMeasure {T Q : Type*} (q : Q) : Matrix T (T × Q) ℂ :=
  fun a z => (if z.1 = a then 1 else 0) * (if z.2 = q then 1 else 0)

theorem helperMeasure_local_form (q : RecordBasis J) (a : Terminal I)
    (z : SourceBasis I J) :
    helperMeasure q a z =
      (1 : Matrix (Bits I) (Bits I) ℂ) a.1 z.1.1 *
      (1 : Matrix (Bits I) (Bits I) ℂ) a.2 z.1.2 *
      basisBra q.1 () z.2.1 * basisBra q.2 () z.2.2 := by
  simp only [helperMeasure, basisBra, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

theorem helperMeasure_complete {T Q : Type*} [Fintype T] [Fintype Q]
    [DecidableEq T] [DecidableEq Q] :
    (∑ q : Q, (helperMeasure (T := T) q)ᴴ * helperMeasure q) =
      (1 : Matrix (T × Q) (T × Q) ℂ) := by
  ext ⟨a,q⟩ ⟨b,r⟩
  by_cases hab : a = b <;> by_cases hqr : q = r <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      helperMeasure, hab, hqr, Matrix.one_apply, Prod.ext_iff, mul_ite]

/-- The flags reveal the entire raw binary phase string in the type-zero record. -/
def readRaw (q : RecordBasis J) : Bits J :=
  fun j => (q.1 j).1 + (q.2 j).1

def announcedPhase [Fintype J] (H : Matrix I J Bit) (q : RecordBasis J) : Bits I :=
  forwardWord H (readRaw q)

def terminalCorrection [Fintype I] (x : Bits I) :
    Matrix (Terminal I) (Terminal I) ℂ :=
  (1 : Matrix (Bits I) (Bits I) ℂ) ⊗ₖ phaseMatrix x

theorem terminalCorrection_diagonal [Fintype I] (x : Bits I) :
    terminalCorrection x = Matrix.diagonal (fun a : Terminal I => character x a.2) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases hac : a = c <;> by_cases hbd : b = d <;>
    simp [terminalCorrection, phaseMatrix, Matrix.diagonal, hac, hbd, Prod.ext_iff]

theorem terminalCorrection_star_mul [Fintype I] (x : Bits I) :
    (terminalCorrection x)ᴴ * terminalCorrection x = 1 := by
  rw [terminalCorrection_diagonal]
  ext a b
  by_cases hab : a = b
  · subst b
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal, character_mul_self]
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal, hab, Ne.symm hab]

/-- One branch of the actual protocol: local helper measurements, announced
classical outcomes, then the B-only phase correction. -/
def decoderKraus [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (q : RecordBasis J) :
    Matrix (Terminal I) (SourceBasis I J) ℂ :=
  terminalCorrection (announcedPhase H q) * helperMeasure q

theorem decoderKraus_complete [Fintype I] [Fintype J] (H : Matrix I J Bit) :
    (∑ q : RecordBasis J, (decoderKraus H q)ᴴ * decoderKraus H q) =
      (1 : Matrix (SourceBasis I J) (SourceBasis I J) ℂ) := by
  have hbranch (q : RecordBasis J) :
      (decoderKraus H q)ᴴ * decoderKraus H q =
        (helperMeasure (T := Terminal I) q)ᴴ * helperMeasure (T := Terminal I) q := by
    simp only [decoderKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (terminalCorrection (announcedPhase H q))ᴴ
        (terminalCorrection (announcedPhase H q)),
      terminalCorrection_star_mul, Matrix.one_mul]
  simp_rw [hbranch]
  exact helperMeasure_complete (T := Terminal I) (Q := RecordBasis J)

/-- The unconditional output includes every helper outcome. -/
def decode [Fintype I] [Fintype J] (H : Matrix I J Bit)
    (W : Matrix (SourceBasis I J) (SourceBasis I J) ℂ) :
    Matrix (Terminal I) (Terminal I) ℂ :=
  ∑ q : RecordBasis J, decoderKraus H q * W * (decoderKraus H q)ᴴ

theorem helperMeasure_block {T Q : Type*} [Fintype T] [Fintype Q]
    (q : Q) (W : Matrix (T × Q) (T × Q) ℂ) (a b : T) :
    (helperMeasure (T := T) q * W * (helperMeasure (T := T) q)ᴴ) a b = W (a,q) (b,q) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    helperMeasure, apply_ite, ite_mul]

theorem terminalCorrection_apply [Fintype I] (x : Bits I)
    (W : Matrix (Terminal I) (Terminal I) ℂ) (a b : Terminal I) :
    (terminalCorrection x * W * (terminalCorrection x)ᴴ) a b =
      character x a.2 * W a b * character x b.2 := by
  simp [terminalCorrection_diagonal, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.diagonal, apply_ite]

theorem decoder_branch_apply [Fintype I] [Fintype J] (H : Matrix I J Bit)
    (q : RecordBasis J) (W : Matrix (SourceBasis I J) (SourceBasis I J) ℂ)
    (a b : Terminal I) :
    (decoderKraus H q * W * (decoderKraus H q)ᴴ) a b =
      character (announcedPhase H q) a.2 * W (a,q) (b,q) *
        character (announcedPhase H q) b.2 := by
  have he : decoderKraus H q * W * (decoderKraus H q)ᴴ =
      terminalCorrection (announcedPhase H q) *
        (helperMeasure (T := Terminal I) q * W * (helperMeasure (T := Terminal I) q)ᴴ) *
          (terminalCorrection (announcedPhase H q))ᴴ := by
    simp only [decoderKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [he, terminalCorrection_apply, helperMeasure_block]

/-- Each branch is the product of independent C and D measurement bras,
the identity at A, and the announced-outcome unitary at B. -/
theorem decoderKraus_local_form [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (q : RecordBasis J) (a : Terminal I)
    (z : SourceBasis I J) :
    decoderKraus H q a z =
      (1 : Matrix (Bits I) (Bits I) ℂ) a.1 z.1.1 *
      phaseMatrix (announcedPhase H q) a.2 z.1.2 *
      basisBra q.1 () z.2.1 * basisBra q.2 () z.2.2 := by
  have he : decoderKraus H q a z =
      character (announcedPhase H q) a.2 * helperMeasure q a z := by
    simp [decoderKraus, terminalCorrection_diagonal, Matrix.mul_apply, Matrix.diagonal]
  rw [he, helperMeasure_local_form]
  by_cases hab : a.2 = z.1.2 <;>
    simp [phaseMatrix, Matrix.diagonal, Matrix.one_apply, hab]
  ring

theorem decode_posSemidef [Fintype I] [Fintype J] (H : Matrix I J Bit)
    (W : Matrix (SourceBasis I J) (SourceBasis I J) ℂ) (hW : W.PosSemidef) :
    (decode H W).PosSemidef :=
  Matrix.posSemidef_sum univ (fun q _ => hW.mul_mul_conjTranspose_same (decoderKraus H q))

theorem decode_trace [Fintype I] [Fintype J] (H : Matrix I J Bit)
    (W : Matrix (SourceBasis I J) (SourceBasis I J) ℂ) :
    Matrix.trace (decode H W) = Matrix.trace W := by
  calc
    Matrix.trace (decode H W) = ∑ q : RecordBasis J,
        Matrix.trace (W * ((decoderKraus H q)ᴴ * decoderKraus H q)) := by
      simp only [decode, Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    _ = Matrix.trace (W * ∑ q : RecordBasis J,
        (decoderKraus H q)ᴴ * decoderKraus H q) := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = Matrix.trace W := by rw [decoderKraus_complete, Matrix.mul_one]

theorem localRecord_wrong_flag (y : Bit) (c d : LocalHelper)
    (h : y ≠ c.1 + d.1) : localRecord false y (c,d) (c,d) = 0 := by
  rcases c with ⟨cf,cd⟩
  rcases d with ⟨df,dd⟩
  rcases bit_eq_zero_or_one y with rfl | rfl <;>
    rcases bit_eq_zero_or_one cf with rfl | rfl <;>
    rcases bit_eq_zero_or_one df with rfl | rfl <;>
    norm_num [localRecord, localOperator, localSwap, sign] at *
  exact h (by decide)

/-- An incompatible announced flag string has exactly zero branch weight. -/
theorem helperRecord_wrong_flag [Fintype J] (y : Bits J) (q : RecordBasis J)
    (h : readRaw q ≠ y) : helperRecord false y q q = 0 := by
  have hex : ∃ j, readRaw q j ≠ y j := by
    by_contra hn
    push Not at hn
    exact h (funext hn)
  obtain ⟨j,hj⟩ := hex
  unfold helperRecord
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  exact localRecord_wrong_flag _ _ _ (Ne.symm hj)

@[simp] theorem character_zero [Fintype I] (a : Bits I) :
    character (0 : Bits I) a = 1 := by
  simp [character, ObservationCodedOperators.sign_zero]

/-- The B-only correction sends the indicated phase Bell state to the full
standard Bell state, in the same terminal dimension. -/
theorem correct_phaseBell [Fintype I] (x : Bits I) :
    terminalCorrection x * phaseBell x * (terminalCorrection x)ᴴ = phaseBell 0 := by
  ext a b
  rw [terminalCorrection_apply]
  by_cases ha : a.1 = a.2 <;> by_cases hb : b.1 = b.2
  · simp only [phaseBell, ha, hb, and_self, ite_true, character_add_right,
      character_zero, mul_one]
    calc
      _ = (Fintype.card (Bits I) : ℂ)⁻¹ *
          (character x a.2 * character x a.2) *
          (character x b.2 * character x b.2) := by ring
      _ = _ := by rw [character_mul_self, character_mul_self]; ring
  · simp [phaseBell, ha, hb]
  · simp [phaseBell, ha, hb]
  · simp [phaseBell, ha, hb]

theorem decode_component [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (y : Bits J) :
    decode H (phaseBell (forwardWord H y) ⊗ₖ helperRecord false y) = phaseBell 0 := by
  ext a b
  have hbranch (q : RecordBasis J) :
      character (announcedPhase H q) a.2 *
          (phaseBell (forwardWord H y) a b * helperRecord false y q q) *
          character (announcedPhase H q) b.2 =
        phaseBell (0 : Bits I) a b * helperRecord false y q q := by
    by_cases h : readRaw q = y
    · have hc := congrArg (fun M : Matrix (Terminal I) (Terminal I) ℂ => M a b)
        (correct_phaseBell (forwardWord H y))
      rw [terminalCorrection_apply] at hc
      simp only [announcedPhase, h]
      calc
        _ = (character (forwardWord H y) a.2 * phaseBell (forwardWord H y) a b *
            character (forwardWord H y) b.2) * helperRecord false y q q := by ring
        _ = _ := by rw [hc]
    · rw [helperRecord_wrong_flag y q h]
      simp
  simp only [decode, Matrix.sum_apply, decoder_branch_apply, Matrix.kronecker_apply,
    hbranch, ← Finset.mul_sum]
  have ht : (∑ q : RecordBasis J, helperRecord false y q q) = 1 :=
    helperRecord_trace false y
  rw [ht, mul_one]

theorem decode_sum [Fintype I] [Fintype J] {K : Type*} [Fintype K]
    (H : Matrix I J Bit)
    (W : K → Matrix (SourceBasis I J) (SourceBasis I J) ℂ) :
    decode H (∑ k, W k) = ∑ k, decode H (W k) := by
  simp only [decode, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

theorem decode_smul [Fintype I] [Fintype J] (H : Matrix I J Bit)
    (r : ℝ) (W : Matrix (SourceBasis I J) (SourceBasis I J) ℂ) :
    decode H (r • W) = r • decode H W := by
  simp only [decode, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- The complete finite local protocol outputs a perfect full-size Bell state
unconditionally from the actual type-zero preparation. No success, fidelity,
normalization, or local-operation hypothesis is supplied to this endpoint. -/
theorem decode_type_zero [Fintype I] [Fintype J] (H : Matrix I J Bit) :
    decode H (preparedState H false) = phaseBell (0 : Bits I) := by
  rw [preparedState_eq_mixture, decode_smul, decode_sum]
  simp_rw [decode_component]
  ext a b
  simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  have hcard : (Fintype.card (Bits J) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- The same protocol acts on the exact Fourier/Gram core used by the
observation and spectral theorems. -/
theorem decode_type_zero_core [Fintype I] [Fintype J] (H : Matrix I J Bit) :
    decode H (ObservationCodedStates.codedCore H false) = phaseBell (0 : Bits I) := by
  rw [← ObservationCodedStates.preparedState_eq_codedCore]
  exact decode_type_zero H

#print axioms Extensions.ObservationCodedDecoder.decoderKraus_complete
#print axioms Extensions.ObservationCodedDecoder.decode_type_zero
#print axioms Extensions.ObservationCodedDecoder.decode_type_zero_core

end Extensions.ObservationCodedDecoder
