import Extensions.BellPPTChannel
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Boolean Walsh laws and physical Bell-sign matrices

The words, characters, projectors and Fourier budget in this file are the
actual Boolean objects of the finite formation problem. No orthogonality,
uniform-row, or spectral hypothesis is supplied by the caller.
-/

noncomputable section

namespace Extensions.BellWalsh

open Matrix Finset BellCompletion
open scoped MatrixOrder ComplexOrder ComplexConjugate

abbrev Word (n : ℕ) := Fin n → Bool

def dimension (n : ℕ) : ℝ := 2 ^ n

def zeroWord (n : ℕ) : Word n := fun _ => false

def xor {n : ℕ} (x y : Word n) : Word n := fun i => Bool.xor (x i) (y i)

def bitCharacter (s z : Bool) : ℝ := if s && z then -1 else 1

def character {n : ℕ} (s z : Word n) : ℝ := ∏ i, bitCharacter (s i) (z i)

variable {n : ℕ}

theorem card_word (n : ℕ) : Fintype.card (Word n) = 2 ^ n := by
  simp [Word]

theorem card_word_real (n : ℕ) : (Fintype.card (Word n) : ℝ) = dimension n := by
  simp [dimension]

theorem dimension_pos (n : ℕ) : 0 < dimension n := by
  exact pow_pos (by norm_num) n

theorem xor_comm (x y : Word n) : xor x y = xor y x := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [xor, hx, hy]

theorem xor_self (x : Word n) : xor x x = zeroWord n := by
  funext i
  cases h : x i <;> simp [xor, zeroWord, h]

theorem xor_left_self (x y : Word n) : xor x (xor x y) = y := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [xor, hx, hy]

def xorEquiv (x : Word n) : Word n ≃ Word n where
  toFun := xor x
  invFun := xor x
  left_inv := xor_left_self x
  right_inv := xor_left_self x

theorem sum_xor {R : Type} [AddCommMonoid R] (x : Word n) (f : Word n → R) :
    ∑ y, f (xor x y) = ∑ y, f y := (xorEquiv x).sum_comp f

theorem bitCharacter_symm (s z : Bool) : bitCharacter s z = bitCharacter z s := by
  cases s <;> cases z <;> rfl

theorem bitCharacter_xor (s x y : Bool) :
    bitCharacter s (Bool.xor x y) = bitCharacter s x * bitCharacter s y := by
  cases s <;> cases x <;> cases y <;> norm_num [bitCharacter]

theorem bitCharacter_orthogonality (s t : Bool) :
    ∑ z : Bool, bitCharacter s z * bitCharacter t z = if s = t then 2 else 0 := by
  cases s <;> cases t <;> norm_num [bitCharacter]

theorem character_symm (s z : Word n) : character s z = character z s := by
  apply Finset.prod_congr rfl
  intro i _
  exact bitCharacter_symm _ _

theorem character_xor (s x y : Word n) :
    character s (xor x y) = character s x * character s y := by
  simp only [character, xor, bitCharacter_xor, Finset.prod_mul_distrib]

theorem character_zero (s : Word n) : character s (zeroWord n) = 1 := by
  simp [character, zeroWord, bitCharacter]

theorem character_mul_self (s z : Word n) : character s z * character s z = 1 := by
  rw [← character_xor, xor_self, character_zero]

theorem character_abs (s z : Word n) : |character s z| = 1 := by
  have h := character_mul_self s z
  have ha := sq_abs (character s z)
  nlinarith [abs_nonneg (character s z)]

/-- Full Walsh orthogonality, for every copy number including zero. -/
theorem character_orthogonality (s t : Word n) :
    ∑ z, character s z * character t z = if s = t then dimension n else 0 := by
  simp only [character, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i z => bitCharacter (s i) z * bitCharacter (t i) z)]
  simp only [bitCharacter_orthogonality]
  by_cases h : s = t
  · subst t
    simp [dimension]
  · rw [if_neg h]
    have hn : ¬ ∀ i, s i = t i := fun hi => h (funext hi)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

def transform (q : Word n → ℝ) (u : Word n) : ℝ :=
  ∑ s, q s * character s u

def fourierBudget (q : Word n → ℝ) : ℝ := ∑ u, |transform q u|

def coefficient (q : Word n → ℝ) : Matrix (Word n) (Word n) ℝ :=
  Matrix.of fun z v => transform q (xor z v) / dimension n

theorem transform_zero (q : Word n → ℝ) : transform q (zeroWord n) = ∑ s, q s := by
  simp [transform, character_zero]

theorem transform_inversion (q : Word n → ℝ) (s : Word n) :
    transform (transform q) s = dimension n * q s := by
  simp only [transform, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← character_symm s]
  simp only [← Finset.mul_sum, character_orthogonality]
  simp [mul_comm]

theorem coefficient_symm (q : Word n → ℝ) (z v : Word n) :
    coefficient q v z = coefficient q z v := by
  simp only [coefficient, Matrix.of_apply, xor_comm]

theorem coefficient_diagonal (q : Word n → ℝ) (z : Word n) :
    coefficient q z z = (∑ s, q s) / dimension n := by
  rw [coefficient, Matrix.of_apply, xor_self, transform_zero]

theorem coefficient_rows (q : Word n → ℝ) (z : Word n) :
    ∑ v, |coefficient q z v| = fourierBudget q / dimension n := by
  simp only [coefficient, Matrix.of_apply, abs_div,
    abs_of_pos (dimension_pos n), ← Finset.sum_div]
  rw [sum_xor z (fun u => |transform q u|)]
  rfl

/-- The entrywise matrix budget is exactly the unnormalized Fourier
one-norm from the finite program. -/
theorem coefficient_budget (q : Word n → ℝ) :
    BellCompletion.budget (coefficient q) = fourierBudget q := by
  simp only [BellCompletion.budget, coefficient_rows, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_word_real]
  field_simp [(dimension_pos n).ne']

/-- The unnormalized real Bell-sign vector, embedded in the physical
two-register word space. -/
def rawBell (s : Word n) : Word n × Word n → ℂ :=
  fun p => if p.1 = p.2 then (character s p.1 : ℂ) else 0

def bellProjector (s : Word n) : Mat (Word n × Word n) :=
  (dimension n)⁻¹ • Matrix.vecMulVec (rawBell s) (star (rawBell s))

def mixture (q : Word n → ℝ) : Mat (Word n × Word n) :=
  ∑ s, q s • bellProjector s

def born (σ : Mat (Word n × Word n)) (s : Word n) : ℝ :=
  Third.rt (bellProjector s * σ)

theorem rawBell_inner (s t : Word n) :
    star (rawBell s) ⬝ᵥ rawBell t =
      ((if s = t then dimension n else 0 : ℝ) : ℂ) := by
  simp only [dotProduct]
  rw [Fintype.sum_prod_type]
  simpa [rawBell, ← Complex.ofReal_mul, ← Complex.ofReal_sum] using
    congrArg Complex.ofReal (character_orthogonality s t)

theorem bellProjector_nonneg (s : Word n) : 0 ≤ bellProjector s := by
  exact ((Matrix.posSemidef_vecMulVec_self_star (rawBell s)).smul
    (inv_nonneg.mpr (dimension_pos n).le)).nonneg

theorem bellProjector_trace (s : Word n) : (bellProjector s).trace = 1 := by
  rw [bellProjector, Matrix.trace_smul, Matrix.trace_vecMulVec,
    dotProduct_comm, rawBell_inner]
  simp [Complex.real_smul, (dimension_pos n).ne']

theorem bellProjector_rt (s : Word n) : Third.rt (bellProjector s) = 1 := by
  simp [Third.rt, bellProjector_trace]

theorem bellProjector_mul (s t : Word n) :
    bellProjector s * bellProjector t = if s = t then bellProjector s else 0 := by
  simp only [bellProjector, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.vecMulVec_mul_vecMulVec, rawBell_inner]
  by_cases h : s = t
  · subst t
    simp only [if_true]
    ext p q
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      Complex.real_smul]
    push_cast
    field_simp [(dimension_pos n).ne']
    ring
  · simp [h]

theorem bellProjector_apply (s : Word n) (p q : Word n × Word n) :
    bellProjector s p q =
      if p.1 = p.2 ∧ q.1 = q.2 then
        ((character s p.1 * character s q.1 / dimension n : ℝ) : ℂ) else 0 := by
  simp only [bellProjector, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, rawBell]
  split_ifs <;> simp_all [Complex.real_smul, mul_comm, div_eq_mul_inv]

theorem sum_bellProjector :
    ∑ s : Word n, bellProjector s = (equalWord : Mat (Word n × Word n)) := by
  ext ⟨z,w⟩ ⟨v,x⟩
  simp only [Matrix.sum_apply, bellProjector_apply, equalWord,
    Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hzw : z = w
  · subst w
    by_cases hvx : v = x
    · subst x
      simp only [and_self, if_true, ← Complex.ofReal_sum, ← Finset.sum_div]
      simp_rw [character_symm _ z, character_symm _ v]
      rw [character_orthogonality]
      by_cases hzv : z = v <;> simp [hzv, (dimension_pos n).ne']
    · simp [hvx]
      intro hzv
      exact fun hzx => hvx (hzv.symm.trans hzx)
  · simp [hzw]

theorem mixture_nonneg (q : Word n → ℝ) (hq : ∀ s, 0 ≤ q s) : 0 ≤ mixture q := by
  apply Finset.sum_nonneg
  intro s _
  exact ((bellProjector_nonneg s).posSemidef.smul (hq s)).nonneg

theorem mixture_eq_core (q : Word n → ℝ) : mixture q = core (coefficient q) := by
  ext p v
  simp only [mixture, Matrix.sum_apply, Matrix.smul_apply, bellProjector_apply,
    core, Matrix.of_apply, coefficient]
  by_cases h : p.1 = p.2 ∧ v.1 = v.2
  · simp only [if_pos h, Complex.real_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, transform, character_xor]
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    ring
  · simp [h]

theorem coefficient_nonneg (q : Word n → ℝ) (hq : ∀ s, 0 ≤ q s) :
    0 ≤ (coefficient q).map Complex.ofReal := by
  have h := (mixture_nonneg q hq).posSemidef.submatrix (fun z => (z,z))
  rw [mixture_eq_core] at h
  have he : (core (coefficient q)).submatrix (fun z => (z,z)) (fun z => (z,z)) =
      (coefficient q).map Complex.ofReal := by
    ext i j
    simp [core]
  rw [he] at h
  exact h.nonneg

theorem mixture_rt (q : Word n → ℝ) : Third.rt (mixture q) = ∑ s, q s := by
  simp [mixture, Third.rt, Matrix.trace_sum, Matrix.trace_smul, bellProjector_trace]

theorem born_mixture (q : Word n → ℝ) (s : Word n) : born (mixture q) s = q s := by
  simp only [born, mixture, Matrix.mul_sum, Matrix.mul_smul, bellProjector_mul]
  simp [Third.rt, Matrix.trace_smul, bellProjector_trace]

theorem born_nonneg {σ : Mat (Word n × Word n)} (hσ : 0 ≤ σ) (s : Word n) :
    0 ≤ born σ s := by
  have h := Third.tr_mono (bellProjector_nonneg s) hσ
  simpa [born, Third.rt] using h

theorem sum_born (σ : Mat (Word n × Word n)) :
    ∑ s, born σ s = Third.rt (equalWord * σ) := by
  rw [← sum_bellProjector]
  simp [born, Matrix.sum_mul, Third.rt, Matrix.trace_sum]

theorem one_sub_equalWord_nonneg :
    0 ≤ (1 : Mat (Word n × Word n)) - equalWord := by
  have he : (1 : Mat (Word n × Word n)) - equalWord =
      Matrix.diagonal (fun p => if p.1 = p.2 then 0 else 1) := by
    ext p q
    by_cases h : p = q
    · subst q
      simp [equalWord]
      split_ifs <;> norm_num
    · simp [equalWord, h]
  rw [he]
  apply Matrix.PosSemidef.nonneg
  apply Matrix.PosSemidef.diagonal
  intro p
  change (0 : ℂ) ≤ if p.1 = p.2 then 0 else 1
  split_ifs <;> simp

theorem sum_born_le {σ : Mat (Word n × Word n)} (hσ : 0 ≤ σ) :
    ∑ s, born σ s ≤ Third.rt σ := by
  rw [sum_born]
  have h := Third.tr_mono hσ (sub_nonneg.mp (one_sub_equalWord_nonneg (n := n)))
  change (σ * equalWord).trace.re ≤ (σ * 1).trace.re at h
  rw [Matrix.mul_one, Matrix.trace_mul_comm] at h
  exact h

theorem transform_character (u v : Word n) :
    transform (fun s => character s u) v = if u = v then dimension n else 0 := by
  simpa only [transform, character_symm _ u, character_symm _ v] using
    character_orthogonality u v

theorem xor_eq_right (u z v : Word n) : u = xor z v ↔ v = xor z u := by
  constructor
  · intro h
    rw [h, xor_left_self]
  · intro h
    rw [h, xor_left_self]

/-- Signed Bell test associated with a Boolean Fourier character. -/
def fourierTest (u : Word n) : Mat (Word n × Word n) :=
  mixture (fun s => character s u)

theorem fourierTest_apply (u : Word n) (p q : Word n × Word n) :
    fourierTest u p q =
      if p.1 = p.2 ∧ q.1 = q.2 ∧ q.1 = xor p.1 u then 1 else 0 := by
  rw [fourierTest, mixture_eq_core]
  simp only [core, Matrix.of_apply, coefficient, transform_character, xor_eq_right]
  split_ifs <;> simp_all [(dimension_pos n).ne']

theorem transform_born_eq_test (σ : Mat (Word n × Word n)) (u : Word n) :
    transform (born σ) u = Third.rt (fourierTest u * σ) := by
  simp [transform, born, fourierTest, mixture, Matrix.sum_mul,
    Third.rt, Matrix.trace_sum, Matrix.trace_smul, mul_comm]

/-- Exact Fourier coefficients of the observed Bell-sign law in terms of
the physical equal-word coherences. This identity does not require positivity. -/
theorem transform_born (σ : Mat (Word n × Word n)) (u : Word n) :
    transform (born σ) u = ∑ z, (σ (z,z) (xor z u,xor z u)).re := by
  rw [transform_born_eq_test]
  have ht : (fourierTest u * σ).trace =
      ∑ z, σ (xor z u,xor z u) (z,z) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, fourierTest_apply,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, ite_and]
    simp
  rw [Third.rt, ht, Complex.re_sum]
  have hr := sum_xor u (fun z => (σ (z,z) (xor z u,xor z u)).re)
  have hrw (z : Word n) : xor (xor u z) u = z := by
    rw [xor_comm (xor u z) u, xor_left_self]
  simp only [hrw] at hr
  simpa only [xor_comm u] using hr

end Extensions.BellWalsh
