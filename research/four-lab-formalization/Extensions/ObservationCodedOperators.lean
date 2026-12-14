import Extensions.ObservationTensorBlocks
import Mathlib.Data.ZMod.Basic

/-!
# Actual flag-and-data operators for the coded four-laboratory cores

Each helper has a flag qubit and a data qubit at every raw coordinate.  Type
zero applies the two flag signs; type one also swaps the two data qubits.
The definitions below use the laboratory order throughout, and the coordinate
product is regrouped explicitly.  No unitary or partial-trace identity is
assumed of the construction.
-/

open Finset Matrix
open scoped Classical
noncomputable section

namespace Extensions.ObservationCodedOperators

abbrev Bit := ZMod 2
abbrev Bits (I : Type*) := I → Bit
abbrev LocalHelper := Bit × Bit
abbrev Helper (J : Type*) := J → LocalHelper

/-- The real binary character, regarded as a complex scalar. -/
def sign (b : Bit) : ℂ := if b = 0 then 1 else -1

/-- Type one exchanges the data qubits, while both flags stay at their
original laboratories. -/
def localSwap (t : Bool) (x : LocalHelper × LocalHelper) :
    LocalHelper × LocalHelper :=
  if t then ((x.1.1, x.2.2), (x.2.1, x.1.2)) else x

/-- `Z ⊗ Z ⊗ I` or `Z ⊗ Z ⊗ F`, in laboratory rather than flag-first order. -/
def localOperator (t : Bool) :
    Matrix (LocalHelper × LocalHelper) (LocalHelper × LocalHelper) ℂ :=
  fun x y => if y = localSwap t x then sign x.1.1 * sign x.2.1 else 0

/-- The zeroth or first power of the actual one-coordinate involution. -/
def localPower (t : Bool) (z : Bit) :
    Matrix (LocalHelper × LocalHelper) (LocalHelper × LocalHelper) ℂ :=
  if z = 0 then 1 else localOperator t

/-- Product of actual coordinate operators, already indexed by the two
laboratories C and D. -/
def rawMatrix {J : Type*} [Fintype J] (t : Bool) (z : Bits J) :
    Matrix (Helper J × Helper J) (Helper J × Helper J) ℂ :=
  fun x y => ∏ j, localPower t (z j) (x.1 j, x.2 j) (y.1 j, y.2 j)

/-- The transpose-code word `Hᵀ u`, written entrywise over the binary field. -/
def codeWord {I J : Type*} [Fintype I] (H : Matrix I J Bit) (u : Bits I) : Bits J :=
  fun j => ∑ i, H i j * u i

/-- The manuscript's actual helper representation `R_{T,u}`. -/
def codedMatrix {I J : Type*} [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (t : Bool) (u : Bits I) :
    Matrix (Helper J × Helper J) (Helper J × Helper J) ℂ :=
  rawMatrix t (codeWord H u)

theorem bit_eq_zero_or_one (b : Bit) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sum_bit {A : Type*} [AddCommMonoid A] (f : Bit → A) :
    (∑ b : Bit, f b) = f 0 + f 1 := by
  change (∑ b : Fin 2, f b) = f 0 + f 1
  exact Fin.sum_univ_two f

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by norm_num [sign]

theorem sign_mul_self (b : Bit) : sign b * sign b = 1 := by
  rcases bit_eq_zero_or_one b with rfl | rfl <;> simp

theorem sign_add (a b : Bit) : sign (a + b) = sign a * sign b := by
  rcases bit_eq_zero_or_one a with rfl | rfl <;>
    rcases bit_eq_zero_or_one b with rfl | rfl
  · simp
  · simp
  · simp
  · have h : (1 + 1 : Bit) = 0 := by decide
    rw [h]
    simp

@[simp] theorem star_sign (b : Bit) : star (sign b) = sign b := by
  rcases bit_eq_zero_or_one b with rfl | rfl <;> simp

@[simp] theorem localSwap_involutive (t : Bool) (x : LocalHelper × LocalHelper) :
    localSwap t (localSwap t x) = x := by
  cases t <;> rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩ <;> rfl

@[simp] theorem localSwap_flag_left (t : Bool) (x : LocalHelper × LocalHelper) :
    (localSwap t x).1.1 = x.1.1 := by cases t <;> rfl

@[simp] theorem localSwap_flag_right (t : Bool) (x : LocalHelper × LocalHelper) :
    (localSwap t x).2.1 = x.2.1 := by cases t <;> rfl

theorem localSwap_eq_iff (t : Bool) (x y : LocalHelper × LocalHelper) :
    x = localSwap t y ↔ y = localSwap t x := by
  constructor
  · intro h
    rw [h, localSwap_involutive]
  · intro h
    rw [h, localSwap_involutive]

theorem localOperator_mul_self (t : Bool) : localOperator t * localOperator t = 1 := by
  ext x y
  simp only [Matrix.mul_apply, localOperator]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]
  simp only [localSwap_involutive, localSwap_flag_left, localSwap_flag_right]
  by_cases h : y = x
  · subst y
    simp only [ite_true, Matrix.one_apply_eq]
    calc
      (sign x.1.1 * sign x.2.1) * (sign x.1.1 * sign x.2.1) =
          (sign x.1.1 * sign x.1.1) * (sign x.2.1 * sign x.2.1) := by ring
      _ = 1 := by rw [sign_mul_self, sign_mul_self, one_mul]
  · simp [h, Ne.symm h]

theorem localOperator_conjTranspose (t : Bool) : (localOperator t)ᴴ = localOperator t := by
  ext x y
  by_cases h : y = localSwap t x
  · subst y
    simp [Matrix.conjTranspose_apply, localOperator]
  · have h' : x ≠ localSwap t y := mt (localSwap_eq_iff t x y).mp h
    simp [Matrix.conjTranspose_apply, localOperator, h, h']

theorem localPower_zero (t : Bool) : localPower t 0 = 1 := by simp [localPower]
theorem localPower_one (t : Bool) : localPower t 1 = localOperator t := by
  norm_num [localPower]

theorem localPower_add (t : Bool) (a b : Bit) :
    localPower t (a + b) = localPower t a * localPower t b := by
  rcases bit_eq_zero_or_one a with rfl | rfl <;>
    rcases bit_eq_zero_or_one b with rfl | rfl
  · simp [localPower_zero]
  · simp [localPower_zero]
  · simp [localPower_zero]
  · have h : (1 + 1 : Bit) = 0 := by decide
    rw [h, localPower_zero, localPower_one, localOperator_mul_self]

theorem localPower_conjTranspose (t : Bool) (a : Bit) :
    (localPower t a)ᴴ = localPower t a := by
  rcases bit_eq_zero_or_one a with rfl | rfl
  · simp [localPower_zero]
  · rw [localPower_one, localOperator_conjTranspose]

/-- Coordinate products, with the C/D register grouping made explicit. -/
def helperProduct {J : Type*} [Fintype J]
    (A : J → Matrix (LocalHelper × LocalHelper) (LocalHelper × LocalHelper) ℂ) :
    Matrix (Helper J × Helper J) (Helper J × Helper J) ℂ :=
  fun x y => ∏ j, A j (x.1 j, x.2 j) (y.1 j, y.2 j)

theorem helperProduct_mul {J : Type*} [Fintype J]
    (A B : J → Matrix (LocalHelper × LocalHelper) (LocalHelper × LocalHelper) ℂ) :
    helperProduct (fun j => A j * B j) = helperProduct A * helperProduct B := by
  ext x y
  simp only [helperProduct, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  rw [← Equiv.sum_comp
    (Extensions.ObservationTensorBlocks.regroupCopies
      (I := J) (E := LocalHelper) (H := LocalHelper))
    (fun z : Helper J × Helper J =>
      (∏ j, A j (x.1 j, x.2 j) (z.1 j, z.2 j)) *
      (∏ j, B j (z.1 j, z.2 j) (y.1 j, y.2 j)))]
  apply sum_congr rfl
  intro z _
  exact prod_mul_distrib

theorem helperProduct_one {J : Type*} [Fintype J] :
    helperProduct (fun _ : J => (1 : Matrix (LocalHelper × LocalHelper)
      (LocalHelper × LocalHelper) ℂ)) = 1 := by
  ext x y
  simp only [helperProduct, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  · rw [if_neg h]
    have hex : ∃ j, (x.1 j, x.2 j) ≠ (y.1 j, y.2 j) := by
      by_contra hn
      push Not at hn
      have h1 : x.1 = y.1 := funext (fun j => congrArg Prod.fst (hn j))
      have h2 : x.2 = y.2 := funext (fun j => congrArg Prod.snd (hn j))
      exact h (Prod.ext h1 h2)
    obtain ⟨j,hj⟩ := hex
    exact prod_eq_zero (mem_univ j) (if_neg hj)

theorem helperProduct_conjTranspose {J : Type*} [Fintype J]
    (A : J → Matrix (LocalHelper × LocalHelper) (LocalHelper × LocalHelper) ℂ) :
    (helperProduct A)ᴴ = helperProduct (fun j => (A j)ᴴ) := by
  ext x y
  simp [helperProduct, Matrix.conjTranspose_apply]

theorem rawMatrix_zero {J : Type*} [Fintype J] (t : Bool) :
    rawMatrix t (0 : Bits J) = 1 := by
  change helperProduct (fun j => localPower t ((0 : Bits J) j)) = 1
  simp only [Pi.zero_apply, localPower_zero]
  exact helperProduct_one

theorem rawMatrix_add {J : Type*} [Fintype J] (t : Bool) (a b : Bits J) :
    rawMatrix t (a + b) = rawMatrix t a * rawMatrix t b := by
  change helperProduct (fun j => localPower t ((a+b) j)) = _
  simp only [Pi.add_apply, localPower_add]
  exact helperProduct_mul _ _

theorem rawMatrix_conjTranspose {J : Type*} [Fintype J] (t : Bool) (a : Bits J) :
    (rawMatrix t a)ᴴ = rawMatrix t a := by
  change (helperProduct (fun j => localPower t (a j)))ᴴ = _
  rw [helperProduct_conjTranspose]
  simp only [localPower_conjTranspose]
  rfl

theorem codeWord_zero {I J : Type*} [Fintype I] (H : Matrix I J Bit) :
    codeWord H 0 = 0 := by ext j; simp [codeWord]

theorem codeWord_add {I J : Type*} [Fintype I]
    (H : Matrix I J Bit) (a b : Bits I) : codeWord H (a+b) = codeWord H a + codeWord H b := by
  ext j
  simp [codeWord, mul_add, sum_add_distrib]

theorem codedMatrix_zero {I J : Type*} [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (t : Bool) : codedMatrix H t 0 = 1 := by
  rw [codedMatrix, codeWord_zero, rawMatrix_zero]

theorem codedMatrix_add {I J : Type*} [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (t : Bool) (a b : Bits I) :
    codedMatrix H t (a+b) = codedMatrix H t a * codedMatrix H t b := by
  simp only [codedMatrix, codeWord_add, rawMatrix_add]

theorem codedMatrix_conjTranspose {I J : Type*} [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (t : Bool) (a : Bits I) :
    (codedMatrix H t a)ᴴ = codedMatrix H t a := rawMatrix_conjTranspose _ _

theorem codedMatrix_mul_star {I J : Type*} [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (t : Bool) (a b : Bits I) :
    codedMatrix H t a * (codedMatrix H t b)ᴴ = codedMatrix H t (a+b) := by
  rw [codedMatrix_conjTranspose, ← codedMatrix_add]

theorem bits_add_self {I : Type*} (a : Bits I) : a+a = 0 := by
  ext i
  change a i + a i = 0
  rcases bit_eq_zero_or_one (a i) with h | h <;> rw [h] <;> rfl

/-- The actual code-dependent helper unitary, with no supplied physical premise. -/
def codedUnitary {I J : Type*} [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (t : Bool) (a : Bits I) :
    Matrix.unitaryGroup (Helper J × Helper J) ℂ := by
  refine ⟨codedMatrix H t a, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff']
  change (codedMatrix H t a)ᴴ * codedMatrix H t a = 1
  rw [codedMatrix_conjTranspose, ← codedMatrix_add, bits_add_self, codedMatrix_zero]

theorem codedUnitary_val {I J : Type*} [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (t : Bool) (a : Bits I) :
    (codedUnitary H t a : Matrix (Helper J × Helper J) (Helper J × Helper J) ℂ) =
      codedMatrix H t a := rfl

/-- A flag at C kills the partial trace of each nontrivial local operator. -/
theorem localOperator_trace_left (t : Bool) (d e : LocalHelper) :
    (∑ c : LocalHelper, localOperator t (c,d) (c,e)) = 0 := by
  rcases d with ⟨df,dd⟩
  rcases e with ⟨ef,ed⟩
  cases t <;> rcases bit_eq_zero_or_one df with rfl | rfl <;>
    rcases bit_eq_zero_or_one dd with rfl | rfl <;>
    rcases bit_eq_zero_or_one ef with rfl | rfl <;>
    rcases bit_eq_zero_or_one ed with rfl | rfl <;>
    norm_num [Fintype.sum_prod_type, sum_bit, localOperator, localSwap, sign]

/-- The same cancellation occurs when the D laboratory is discarded. -/
theorem localOperator_trace_right (t : Bool) (c e : LocalHelper) :
    (∑ d : LocalHelper, localOperator t (c,d) (e,d)) = 0 := by
  rcases c with ⟨cf,cd⟩
  rcases e with ⟨ef,ed⟩
  cases t <;> rcases bit_eq_zero_or_one cf with rfl | rfl <;>
    rcases bit_eq_zero_or_one cd with rfl | rfl <;>
    rcases bit_eq_zero_or_one ef with rfl | rfl <;>
    rcases bit_eq_zero_or_one ed with rfl | rfl <;>
    norm_num [Fintype.sum_prod_type, sum_bit, localOperator, localSwap, sign]

theorem localPower_trace_left_eq (z : Bit) (d e : LocalHelper) :
    (∑ c : LocalHelper, localPower false z (c,d) (c,e)) =
      ∑ c : LocalHelper, localPower true z (c,d) (c,e) := by
  by_cases hz : z = 0
  · simp [localPower, hz]
  · simp only [localPower, if_neg hz, localOperator_trace_left]

theorem localPower_trace_right_eq (z : Bit) (c e : LocalHelper) :
    (∑ d : LocalHelper, localPower false z (c,d) (e,d)) =
      ∑ d : LocalHelper, localPower true z (c,d) (e,d) := by
  by_cases hz : z = 0
  · simp [localPower, hz]
  · simp only [localPower, if_neg hz, localOperator_trace_right]

theorem rawMatrix_trace_left_eq {J : Type*} [Fintype J]
    (z : Bits J) (d e : Helper J) :
    (∑ c : Helper J, rawMatrix false z (c,d) (c,e)) =
      ∑ c : Helper J, rawMatrix true z (c,d) (c,e) := by
  calc
    (∑ c : Helper J, rawMatrix false z (c,d) (c,e)) =
        ∏ j, ∑ c : LocalHelper, localPower false (z j) (c,d j) (c,e j) :=
      (Fintype.prod_sum (fun j (c : LocalHelper) =>
        localPower false (z j) (c,d j) (c,e j))).symm
    _ = ∏ j, ∑ c : LocalHelper, localPower true (z j) (c,d j) (c,e j) := by
      apply prod_congr rfl
      intro j _
      exact localPower_trace_left_eq _ _ _
    _ = ∑ c : Helper J, rawMatrix true z (c,d) (c,e) :=
      Fintype.prod_sum (fun j (c : LocalHelper) =>
        localPower true (z j) (c,d j) (c,e j))

theorem rawMatrix_trace_right_eq {J : Type*} [Fintype J]
    (z : Bits J) (c e : Helper J) :
    (∑ d : Helper J, rawMatrix false z (c,d) (e,d)) =
      ∑ d : Helper J, rawMatrix true z (c,d) (e,d) := by
  calc
    (∑ d : Helper J, rawMatrix false z (c,d) (e,d)) =
        ∏ j, ∑ d : LocalHelper, localPower false (z j) (c j,d) (e j,d) :=
      (Fintype.prod_sum (fun j (d : LocalHelper) =>
        localPower false (z j) (c j,d) (e j,d))).symm
    _ = ∏ j, ∑ d : LocalHelper, localPower true (z j) (c j,d) (e j,d) := by
      apply prod_congr rfl
      intro j _
      exact localPower_trace_right_eq _ _ _
    _ = ∑ d : Helper J, rawMatrix true z (c,d) (e,d) :=
      Fintype.prod_sum (fun j (d : LocalHelper) =>
        localPower true (z j) (c j,d) (e j,d))

/-- Equality of the actual C-discard contractions, without any rank premise. -/
theorem codedMatrix_trace_left_eq {I J : Type*} [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (u : Bits I) (d e : Helper J) :
    (∑ c : Helper J, codedMatrix H false u (c,d) (c,e)) =
      ∑ c : Helper J, codedMatrix H true u (c,d) (c,e) :=
  rawMatrix_trace_left_eq _ _ _

/-- Equality of the actual D-discard contractions, without any rank premise. -/
theorem codedMatrix_trace_right_eq {I J : Type*} [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (u : Bits I) (c e : Helper J) :
    (∑ d : Helper J, codedMatrix H false u (c,d) (e,d)) =
      ∑ d : Helper J, codedMatrix H true u (c,d) (e,d) :=
  rawMatrix_trace_right_eq _ _ _

#print axioms Extensions.ObservationCodedOperators.codedMatrix_mul_star
#print axioms Extensions.ObservationCodedOperators.codedMatrix_trace_left_eq
#print axioms Extensions.ObservationCodedOperators.codedMatrix_trace_right_eq

end Extensions.ObservationCodedOperators
