import Extensions.ObservationCodedOperators
import Mathlib.Analysis.Matrix.Order

/-!
# The coded cores as the stated phase-Bell and helper-record preparation

The uniform classical string is averaged over its actual finite basis.  The
normalizing factors are the cardinalities of the actual registers.  The
Fourier expansion is derived coordinate by coordinate from the two binary
values, so no character-orthogonality or preparation identity is assumed.
-/

open Finset Matrix
open scoped Classical ComplexOrder Kronecker
noncomputable section

namespace Extensions.ObservationCodedPreparation

open ObservationCodedOperators

variable {I J : Type*}

/-- The sign of a binary dot product, in its coordinate-product form. -/
def character [Fintype I] (u v : Bits I) : ℂ :=
  ∏ i, sign (u i * v i)

/-- The actual code action on the uniformly sampled raw phase string. -/
def forwardWord [Fintype J] (H : Matrix I J Bit) (y : Bits J) : Bits I :=
  fun i => ∑ j, H i j * y j

/-- The phase Bell projector on the two terminal registers. -/
def phaseBell [Fintype I] (x : Bits I) :
    Matrix (Bits I × Bits I) (Bits I × Bits I) ℂ :=
  fun a b => if a.1 = a.2 ∧ b.1 = b.2 then
    (Fintype.card (Bits I) : ℂ)⁻¹ * character x (a.1 + b.1) else 0

/-- One binary helper record, with its actual sixteen-dimensional normalization. -/
def localRecord (t : Bool) (y : Bit) :
    Matrix (LocalHelper × LocalHelper) (LocalHelper × LocalHelper) ℂ :=
  fun a b => (16 : ℂ)⁻¹ * ((1 : Matrix _ _ ℂ) a b + sign y * localOperator t a b)

/-- The tensor product of the actual one-coordinate records, regrouped by lab. -/
def helperRecord [Fintype J] (t : Bool) (y : Bits J) :
    Matrix (Helper J × Helper J) (Helper J × Helper J) ℂ :=
  fun a b => ∏ j, localRecord t (y j) (a.1 j, a.2 j) (b.1 j, b.2 j)

/-- Uniform raw phases, the corresponding terminal Bell phase, and the same
per-coordinate helper records used by the manuscript's decoding experiment. -/
def preparedState [Fintype I] [Fintype J] (H : Matrix I J Bit) (t : Bool) :
    Matrix ((Bits I × Bits I) × (Helper J × Helper J))
      ((Bits I × Bits I) × (Helper J × Helper J)) ℂ :=
  fun a b => (Fintype.card (Bits J) : ℂ)⁻¹ *
    ∑ y : Bits J, phaseBell (forwardWord H y) a.1 b.1 * helperRecord t y a.2 b.2

theorem sign_sum {K : Type*} (s : Finset K) (f : K → Bit) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [sum_insert ha, prod_insert ha, sign_add, ih]

theorem character_eq_sign_dot [Fintype I] (u v : Bits I) :
    character u v = sign (∑ i, u i * v i) := by
  simpa only [character] using
    (sign_sum (Finset.univ : Finset I) (fun i => u i * v i)).symm

theorem character_add_right [Fintype I] (u v w : Bits I) :
    character u (v + w) = character u v * character u w := by
  simp only [character, Pi.add_apply, mul_add, sign_add, Finset.prod_mul_distrib]

theorem character_mul_self [Fintype I] (u v : Bits I) :
    character u v * character u v = 1 := by
  rw [character, ← Finset.prod_mul_distrib]
  simp only [sign_mul_self, Finset.prod_const_one]

@[simp] theorem star_character [Fintype I] (u v : Bits I) :
    star (character u v) = character u v := by
  simp only [character, star_prod, star_sign]

/-- The phase Bell vector before division by the square root of the terminal
dimension. Its squared norm is the terminal dimension. -/
def phaseAmplitude [Fintype I] (x : Bits I) (a : Bits I × Bits I) : ℂ :=
  if a.1 = a.2 then character x a.1 else 0

theorem phaseBell_eq_gram [Fintype I] (x : Bits I) :
    phaseBell x = (Fintype.card (Bits I) : ℝ)⁻¹ •
      Matrix.vecMulVec (phaseAmplitude x) (star (phaseAmplitude x)) := by
  ext a b
  by_cases ha : a.1 = a.2 <;> by_cases hb : b.1 = b.2 <;>
    simp [phaseBell, phaseAmplitude, ha, hb, character_add_right,
      Matrix.vecMulVec_apply, Matrix.smul_apply, Complex.real_smul]

/-- Every terminal preparation factor is a genuine positive matrix. -/
theorem phaseBell_posSemidef [Fintype I] (x : Bits I) :
    (phaseBell x).PosSemidef := by
  rw [phaseBell_eq_gram]
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Every terminal preparation factor has unit trace. -/
theorem phaseBell_trace [Fintype I] (x : Bits I) :
    Matrix.trace (phaseBell x) = 1 := by
  simp [Matrix.trace, Matrix.diag_apply, phaseBell, Fintype.sum_prod_type,
    character_add_right, character_mul_self]

/-- Twice the signed eigenspace projector defining a one-bit record. -/
def recordFactor (t : Bool) (y : Bit) :
    Matrix (LocalHelper × LocalHelper) (LocalHelper × LocalHelper) ℂ :=
  1 + sign y • localOperator t

theorem recordFactor_conjTranspose (t : Bool) (y : Bit) :
    (recordFactor t y)ᴴ = recordFactor t y := by
  simp [recordFactor, localOperator_conjTranspose]

theorem recordFactor_square (t : Bool) (y : Bit) :
    recordFactor t y * recordFactor t y = (2 : ℂ) • recordFactor t y := by
  simp only [recordFactor, add_mul, mul_add, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, localOperator_mul_self]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hs : sign y ^ 2 = 1 := by rw [pow_two, sign_mul_self]
  ring_nf
  rw [hs]
  ring

theorem localRecord_eq_gram (t : Bool) (y : Bit) :
    localRecord t y = (32 : ℝ)⁻¹ • (recordFactor t y * (recordFactor t y)ᴴ) := by
  rw [recordFactor_conjTranspose, recordFactor_square]
  ext a b
  simp only [localRecord, recordFactor, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul, smul_eq_mul]
  norm_num
  ring

/-- Each conditional helper record is positive semidefinite. -/
theorem localRecord_posSemidef (t : Bool) (y : Bit) :
    (localRecord t y).PosSemidef := by
  rw [localRecord_eq_gram]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by norm_num)

theorem localOperator_trace (t : Bool) : Matrix.trace (localOperator t) = 0 := by
  change (∑ a : LocalHelper × LocalHelper, localOperator t a a) = 0
  rw [Fintype.sum_prod_type]
  simp only [localOperator_trace_right, Finset.sum_const_zero]

/-- Each conditional helper record has trace one, for either value of its bit. -/
theorem localRecord_trace (t : Bool) (y : Bit) :
    Matrix.trace (localRecord t y) = 1 := by
  have htrace : (∑ a : LocalHelper × LocalHelper, localOperator t a a) = 0 :=
    localOperator_trace t
  simp only [Matrix.trace, Matrix.diag_apply, localRecord, Matrix.one_apply_eq,
    ← Finset.mul_sum, Finset.sum_add_distrib, htrace, mul_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  norm_num [LocalHelper, Fintype.card_prod, ZMod.card]

theorem helperProduct_trace [Fintype J]
    (A : J → Matrix (LocalHelper × LocalHelper) (LocalHelper × LocalHelper) ℂ) :
    Matrix.trace (helperProduct A) = ∏ j, Matrix.trace (A j) := by
  simp only [Matrix.trace, Matrix.diag_apply, helperProduct]
  rw [← Equiv.sum_comp
    (ObservationTensorBlocks.regroupCopies
      (I := J) (E := LocalHelper) (H := LocalHelper))
    (fun z : Helper J × Helper J => ∏ j, A j (z.1 j, z.2 j) (z.1 j, z.2 j))]
  exact (Fintype.prod_sum (fun j (a : LocalHelper × LocalHelper) => A j a a)).symm

theorem helperRecord_eq_gram [Fintype J] (t : Bool) (y : Bits J) :
    helperRecord t y = ((32 : ℝ) ^ Fintype.card J)⁻¹ •
      (helperProduct (fun j => recordFactor t (y j)) *
        (helperProduct (fun j => recordFactor t (y j)))ᴴ) := by
  rw [helperProduct_conjTranspose, ← helperProduct_mul]
  ext a b
  simp only [helperRecord, localRecord_eq_gram, Matrix.smul_apply, Complex.real_smul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, helperProduct,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat, inv_pow]

/-- The complete conditional helper record is a density matrix for every raw
string, before the uniform mixture is taken. -/
theorem helperRecord_posSemidef [Fintype J] (t : Bool) (y : Bits J) :
    (helperRecord t y).PosSemidef := by
  rw [helperRecord_eq_gram]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by positivity)

theorem helperRecord_trace [Fintype J] (t : Bool) (y : Bits J) :
    Matrix.trace (helperRecord t y) = 1 := by
  change Matrix.trace (helperProduct (fun j => localRecord t (y j))) = 1
  rw [helperProduct_trace]
  simp only [localRecord_trace, Finset.prod_const_one]

theorem preparedState_eq_mixture [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (t : Bool) :
    preparedState H t = (Fintype.card (Bits J) : ℝ)⁻¹ •
      ∑ y : Bits J, phaseBell (forwardWord H y) ⊗ₖ helperRecord t y := by
  ext a b
  simp [preparedState, Matrix.smul_apply, Complex.real_smul, Matrix.sum_apply]

/-- Positivity of the actual classical preparation, proved from its normalized
positive conditional factors before invoking the Fourier identity. -/
theorem preparedState_posSemidef [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (t : Bool) : (preparedState H t).PosSemidef := by
  rw [preparedState_eq_mixture]
  exact (Matrix.posSemidef_sum univ (fun y _ =>
    (phaseBell_posSemidef (forwardWord H y)).kronecker
      (helperRecord_posSemidef t y))).smul (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem preparedState_trace [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (t : Bool) : Matrix.trace (preparedState H t) = 1 := by
  rw [preparedState_eq_mixture, Matrix.trace_smul, Matrix.trace_sum]
  simp [Matrix.trace_kronecker, phaseBell_trace, helperRecord_trace,
    Complex.real_smul]

/-- Transposing the binary code transfers the Bell character to the raw bits. -/
theorem character_forward [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (y : Bits J) (u : Bits I) :
    character (forwardWord H y) u = character (codeWord H u) y := by
  rw [character_eq_sign_dot, character_eq_sign_dot]
  congr 1
  simp only [forwardWord, codeWord, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact binary Fourier averaging of one coordinate. -/
theorem localRecord_character_sum (t : Bool) (z : Bit)
    (a b : LocalHelper × LocalHelper) :
    (∑ y : Bit, sign (z * y) * localRecord t y a b) =
      (2 : ℂ) * (16 : ℂ)⁻¹ * localPower t z a b := by
  rw [sum_bit]
  rcases bit_eq_zero_or_one z with rfl | rfl
  · simp only [zero_mul, ObservationCodedOperators.sign_zero, one_mul,
      localPower_zero, localRecord]
    rw [ObservationCodedOperators.sign_one]
    ring
  · simp only [one_mul, localPower_one, localRecord]
    rw [ObservationCodedOperators.sign_zero, ObservationCodedOperators.sign_one]
    ring

/-- The actual helper-register cardinality is sixteen per raw coordinate. -/
theorem card_helper_pair [Fintype J] :
    Fintype.card (Helper J × Helper J) = 16 ^ Fintype.card J := by
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Helper, LocalHelper]
  rw [← mul_pow]
  norm_num

/-- The number of sampled raw binary strings is two per raw coordinate. -/
theorem card_bits [Fintype J] : Fintype.card (Bits J) = 2 ^ Fintype.card J := by
  simp only [Bits, Fintype.card_fun, ZMod.card]

/-- The uniform helper preparation has precisely the raw tensor operator as
its binary Fourier coefficient, with the physical helper normalization. -/
theorem helperRecord_character_average [Fintype J]
    (t : Bool) (z : Bits J) (a b : Helper J × Helper J) :
    (Fintype.card (Bits J) : ℂ)⁻¹ *
      (∑ y : Bits J, character z y * helperRecord t y a b) =
    (Fintype.card (Helper J × Helper J) : ℂ)⁻¹ * rawMatrix t z a b := by
  have hsum : (∑ y : Bits J, character z y * helperRecord t y a b) =
      ∏ j, ∑ y : Bit, sign (z j * y) *
        localRecord t y (a.1 j, a.2 j) (b.1 j, b.2 j) := by
    simp only [character, helperRecord, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun j (y : Bit) =>
      sign (z j * y) * localRecord t y (a.1 j, a.2 j) (b.1 j, b.2 j))).symm
  rw [hsum]
  simp only [localRecord_character_sum, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]
  rw [card_bits, card_helper_pair]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have htwo : (2 : ℂ) ^ Fintype.card J ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [rawMatrix, inv_pow, ← mul_assoc, inv_mul_cancel₀ htwo, one_mul]

/-- Entrywise equality between the stated physical preparation and the actual
Fourier-coded core. This holds for every binary matrix, including rank-deficient
ones; rank is a separate premise of the later strict witness and code bound. -/
theorem preparedState_fourier [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (t : Bool)
    (a b : (Bits I × Bits I) × (Helper J × Helper J)) :
    preparedState H t a b =
      if a.1.1 = a.1.2 ∧ b.1.1 = b.1.2 then
        ((Fintype.card (Bits I) : ℂ) *
          (Fintype.card (Helper J × Helper J) : ℂ))⁻¹ *
          codedMatrix H t (a.1.1 + b.1.1) a.2 b.2
      else 0 := by
  by_cases hab : a.1.1 = a.1.2 ∧ b.1.1 = b.1.2
  · simp only [preparedState, phaseBell, hab, and_self, ite_true, character_forward]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← mul_assoc, mul_comm _ (Fintype.card (Bits I) : ℂ)⁻¹, mul_assoc,
      helperRecord_character_average]
    simp only [codedMatrix, _root_.mul_inv_rev]
    ring
  · simp [preparedState, phaseBell, hab]

#print axioms Extensions.ObservationCodedPreparation.preparedState_fourier

end Extensions.ObservationCodedPreparation
