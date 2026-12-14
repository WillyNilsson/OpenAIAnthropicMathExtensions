import Extensions.ObservationCodedOperators
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Actual opposing-cycle contractions for the coded helper operators

The four-slot observable below cycles C forward and D backward.  Its matrix
trace is related to an ordinary product after a genuine D-partial transpose.
This module computes the contraction on the actual flag/data operators; it
does not identify the full labelled four-laboratory distinguishing threshold.
-/

open Finset Matrix
open scoped Classical Kronecker
noncomputable section

namespace Extensions.ObservationCodedWitness

open ObservationCodedOperators

abbrev Four (X : Type*) := (X × X) × (X × X)

/-- Partial transposition at D in the actual C-by-D laboratory basis. -/
def partialTransposeD {C D : Type*} (A : Matrix (C×D) (C×D) ℂ) :
    Matrix (C×D) (C×D) ℂ := fun x y => A (x.1,y.2) (y.1,x.2)

/-- C moves forward and D backward on the four slots. -/
def opposingShuffle {C D : Type*} : Equiv.Perm (Four (C×D)) where
  toFun x := (((x.1.2.1,x.2.2.2),(x.2.1.1,x.1.1.2)),
    ((x.2.2.1,x.1.2.2),(x.1.1.1,x.2.1.2)))
  invFun x := (((x.2.2.1,x.1.2.2),(x.1.1.1,x.2.1.2)),
    ((x.1.2.1,x.2.2.2),(x.2.1.1,x.1.1.2)))
  left_inv x := by rcases x with ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,⟨⟨_,_⟩,⟨_,_⟩⟩⟩; rfl
  right_inv x := by rcases x with ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,⟨⟨_,_⟩,⟨_,_⟩⟩⟩; rfl

/-- Tensor product of four potentially different joint helper matrices. -/
def fourTensor {Q : Type*} (A B C D : Matrix Q Q ℂ) : Matrix (Four Q) (Four Q) ℂ :=
  fun x y => A x.1.1 y.1.1 * (B x.1.2 y.1.2 * (C x.2.1 y.2.1 * D x.2.2 y.2.2))

/-- The literal permutation matrix for opposing four-cycles. -/
def opposingObservable {C D : Type*} : Matrix (Four (C×D)) (Four (C×D)) ℂ :=
  fun x y => if x = opposingShuffle y then 1 else 0

/-- The index contraction of four copies with the specified local cycles. -/
def opposingFour {C D : Type*} [Fintype C] [Fintype D]
    (A B C' D' : Matrix (C×D) (C×D) ℂ) : ℂ :=
  ∑ x : Four (C×D), fourTensor A B C' D' x (opposingShuffle x)

theorem opposingFour_eq_observable_trace {C D : Type*} [Fintype C] [Fintype D]
    (A B C' D' : Matrix (C×D) (C×D) ℂ) :
    opposingFour A B C' D' = Matrix.trace (fourTensor A B C' D' * opposingObservable) := by
  simp [opposingFour, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    opposingObservable, mul_ite]

private theorem trace_four {Q : Type*} [Fintype Q] (A B C D : Matrix Q Q ℂ) :
    Matrix.trace (A * (B * (C * D))) =
      ∑ x : Four Q, A x.1.1 x.1.2 *
        (B x.1.2 x.2.1 * (C x.2.1 x.2.2 * D x.2.2 x.1.1)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, mul_sum]

/-- Shift only the summed D indices to expose ordinary matrix multiplication. -/
private def shiftD {C D : Type*} : Equiv.Perm (Four (C×D)) where
  toFun x := (((x.1.1.1,x.1.2.2),(x.1.2.1,x.2.1.2)),
    ((x.2.1.1,x.2.2.2),(x.2.2.1,x.1.1.2)))
  invFun x := (((x.1.1.1,x.2.2.2),(x.1.2.1,x.1.1.2)),
    ((x.2.1.1,x.1.2.2),(x.2.2.1,x.2.1.2)))
  left_inv x := by rcases x with ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,⟨⟨_,_⟩,⟨_,_⟩⟩⟩; rfl
  right_inv x := by rcases x with ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,⟨⟨_,_⟩,⟨_,_⟩⟩⟩; rfl

/-- Opposing local cycles are an ordinary cyclic product after partial
transposition.  This is derived from the actual permutation contraction. -/
theorem opposingFour_eq_partialTranspose_trace {C D : Type*} [Fintype C] [Fintype D]
    (A B C' D' : Matrix (C×D) (C×D) ℂ) :
    opposingFour A B C' D' = Matrix.trace
      (partialTransposeD A * (partialTransposeD B *
        (partialTransposeD C' * partialTransposeD D'))) := by
  unfold opposingFour
  calc
    (∑ x : Four (C×D), fourTensor A B C' D' x (opposingShuffle x)) =
        ∑ x : Four (C×D), fourTensor A B C' D' (shiftD x)
          (opposingShuffle (shiftD x)) :=
      (Equiv.sum_comp shiftD (fun x => fourTensor A B C' D' x (opposingShuffle x))).symm
    _ = _ := (trace_four (partialTransposeD A) (partialTransposeD B)
      (partialTransposeD C') (partialTransposeD D')).symm

theorem partialTransposeD_one {C D : Type*} [DecidableEq (C×D)] :
    partialTransposeD (1 : Matrix (C×D) (C×D) ℂ) = 1 := by
  ext ⟨c,d⟩ ⟨e,f⟩
  simp [partialTransposeD, Matrix.one_apply, Prod.mk.injEq, eq_comm]

private def flagsData : (LocalHelper × LocalHelper) ≃ ((Bit×Bit)×(Bit×Bit)) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv x := by rcases x with ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl
  right_inv x := by rcases x with ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl

private def flagMatrix : Matrix (Bit×Bit) (Bit×Bit) ℂ :=
  Matrix.diagonal (fun x => sign x.1 * sign x.2)

/-- The unnormalized Bell projector obtained by partial transposition of swap. -/
def dataBell : Matrix (Bit×Bit) (Bit×Bit) ℂ :=
  fun x y => if x.1 = x.2 ∧ y.1 = y.2 then 1 else 0

private theorem flagMatrix_mul_self : flagMatrix * flagMatrix = 1 := by
  rw [flagMatrix, Matrix.diagonal_mul_diagonal]
  ext x y
  have h (z : Bit×Bit) :
      (sign z.1 * sign z.2) * (sign z.1 * sign z.2) = 1 := by
    calc
      _ = (sign z.1 * sign z.1) * (sign z.2 * sign z.2) := by ring
      _ = 1 := by rw [sign_mul_self, sign_mul_self, one_mul]
  simp [h]

theorem dataBell_mul_self : dataBell * dataBell = (2 : ℂ) • dataBell := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rcases bit_eq_zero_or_one a with rfl | rfl <;>
    rcases bit_eq_zero_or_one b with rfl | rfl <;>
    rcases bit_eq_zero_or_one c with rfl | rfl <;>
    rcases bit_eq_zero_or_one d with rfl | rfl <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, sum_bit, dataBell]

theorem dataBell_trace : Matrix.trace dataBell = 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, dataBell]
  simp only [sum_bit]
  norm_num

private def packedPartial (t : Bool) : Matrix ((Bit×Bit)×(Bit×Bit))
    ((Bit×Bit)×(Bit×Bit)) ℂ := flagMatrix ⊗ₖ (if t then dataBell else 1)

private theorem partialTranspose_localOperator (t : Bool) :
    partialTransposeD (localOperator t) =
      Matrix.reindex flagsData.symm flagsData.symm (packedPartial t) := by
  cases t <;> ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩ <;>
    simp [partialTransposeD, localOperator, localSwap, packedPartial, flagMatrix,
      dataBell, Matrix.kroneckerMap_apply, Matrix.reindex, Matrix.submatrix,
      flagsData, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq] <;> aesop

private theorem trace_reindex_eq {P Q : Type*} [Fintype P] [Fintype Q]
    (e : P ≃ Q) (A : Matrix P P ℂ) :
    Matrix.trace (Matrix.reindex e e A) = Matrix.trace A :=
  Equiv.sum_comp e.symm (fun i => A i i)

private theorem packedPartial_zero_square : packedPartial false * packedPartial false = 1 := by
  simp only [packedPartial, Bool.false_eq_true, if_false]
  rw [← Matrix.mul_kronecker_mul, flagMatrix_mul_self, Matrix.mul_one,
    Matrix.one_kronecker_one]

private theorem packedPartial_one_square : packedPartial true * packedPartial true =
    (2 : ℂ) • ((1 : Matrix (Bit×Bit) (Bit×Bit) ℂ) ⊗ₖ dataBell) := by
  simp only [packedPartial, if_true]
  rw [← Matrix.mul_kronecker_mul, flagMatrix_mul_self, dataBell_mul_self,
    Matrix.kronecker_smul]

theorem partialTranspose_localOperator_square_trace (t : Bool) :
    Matrix.trace (partialTransposeD (localOperator t) *
      partialTransposeD (localOperator t)) = 16 := by
  rw [partialTranspose_localOperator]
  change Matrix.trace (Matrix.reindexRingEquiv ℂ flagsData.symm (packedPartial t) *
    Matrix.reindexRingEquiv ℂ flagsData.symm (packedPartial t)) = 16
  rw [← map_mul]
  change Matrix.trace (Matrix.reindex flagsData.symm flagsData.symm
    (packedPartial t * packedPartial t)) = 16
  rw [trace_reindex_eq]
  cases t
  · rw [packedPartial_zero_square, Matrix.trace_one]
    norm_num [Fintype.card_prod, ZMod.card]
  · rw [packedPartial_one_square, Matrix.trace_smul, Matrix.trace_kronecker,
      Matrix.trace_one, dataBell_trace]
    norm_num [Fintype.card_prod, ZMod.card]

theorem partialTranspose_localOperator_four_trace (t : Bool) :
    Matrix.trace (partialTransposeD (localOperator t) *
      (partialTransposeD (localOperator t) *
        (partialTransposeD (localOperator t) * partialTransposeD (localOperator t)))) =
      if t then 64 else 16 := by
  rw [partialTranspose_localOperator]
  change Matrix.trace (Matrix.reindexRingEquiv ℂ flagsData.symm (packedPartial t) *
    (Matrix.reindexRingEquiv ℂ flagsData.symm (packedPartial t) *
      (Matrix.reindexRingEquiv ℂ flagsData.symm (packedPartial t) *
        Matrix.reindexRingEquiv ℂ flagsData.symm (packedPartial t)))) = _
  rw [← map_mul, ← map_mul, ← map_mul]
  change Matrix.trace (Matrix.reindex flagsData.symm flagsData.symm
    (packedPartial t * (packedPartial t * (packedPartial t * packedPartial t)))) = _
  rw [trace_reindex_eq, ← Matrix.mul_assoc]
  cases t
  · rw [packedPartial_zero_square, Matrix.one_mul, Matrix.trace_one]
    norm_num [Fintype.card_prod, ZMod.card]
  · rw [packedPartial_one_square,
      smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, dataBell_mul_self, Matrix.kronecker_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_kronecker, Matrix.trace_one, dataBell_trace]
    norm_num [Fintype.card_prod, ZMod.card]

/-- Exact one-coordinate opposing-cycle value, obtained from the actual
four-copy observable.  The enhanced value occurs precisely when both code
bits are active and the data swap is present. -/
theorem local_opposingFour (t : Bool) (a b : Bit) :
    opposingFour (localPower t a) (localPower t a)
      (localPower t b) (localPower t b) =
      if t = true ∧ a = 1 ∧ b = 1 then 64 else 16 := by
  rw [opposingFour_eq_partialTranspose_trace]
  rcases bit_eq_zero_or_one a with rfl | rfl <;>
    rcases bit_eq_zero_or_one b with rfl | rfl
  · simp only [localPower_zero, partialTransposeD_one, Matrix.mul_one, Matrix.trace_one]
    norm_num [Fintype.card_prod, ZMod.card]
  · simp only [localPower_zero, localPower_one, partialTransposeD_one, Matrix.one_mul]
    rw [partialTranspose_localOperator_square_trace]
    norm_num
  · simp only [localPower_zero, localPower_one, partialTransposeD_one, Matrix.mul_one]
    rw [partialTranspose_localOperator_square_trace]
    norm_num
  · simp only [localPower_one]
    rw [partialTranspose_localOperator_four_trace]
    simp

theorem partialTransposeD_helperProduct {J : Type*} [Fintype J]
    (A : J → Matrix (LocalHelper×LocalHelper) (LocalHelper×LocalHelper) ℂ) :
    partialTransposeD (helperProduct A) = helperProduct (fun j => partialTransposeD (A j)) := rfl

theorem helperProduct_trace {J : Type*} [Fintype J]
    (A : J → Matrix (LocalHelper×LocalHelper) (LocalHelper×LocalHelper) ℂ) :
    Matrix.trace (helperProduct A) = ∏ j, Matrix.trace (A j) := by
  change (∑ x : Helper J × Helper J, ∏ j, A j (x.1 j,x.2 j) (x.1 j,x.2 j)) =
    ∏ j, ∑ x : LocalHelper×LocalHelper, A j x x
  rw [Fintype.prod_sum]
  exact (Equiv.sum_comp
    (Extensions.ObservationTensorBlocks.regroupCopies
      (I := J) (E := LocalHelper) (H := LocalHelper))
    (fun x : Helper J × Helper J => ∏ j, A j (x.1 j,x.2 j) (x.1 j,x.2 j))).symm

/-- Coordinate factorization of the actual four-copy opposing-cycle trace. -/
theorem raw_opposingFour {J : Type*} [Fintype J] (t : Bool) (a b : Bits J) :
    opposingFour (rawMatrix t a) (rawMatrix t a) (rawMatrix t b) (rawMatrix t b) =
      ∏ j, if t = true ∧ a j = 1 ∧ b j = 1 then 64 else 16 := by
  rw [opposingFour_eq_partialTranspose_trace]
  change Matrix.trace (partialTransposeD (helperProduct (fun j => localPower t (a j))) *
    (partialTransposeD (helperProduct (fun j => localPower t (a j))) *
      (partialTransposeD (helperProduct (fun j => localPower t (b j))) *
        partialTransposeD (helperProduct (fun j => localPower t (b j)))))) = _
  simp only [partialTransposeD_helperProduct]
  rw [← helperProduct_mul, ← helperProduct_mul, ← helperProduct_mul, helperProduct_trace]
  apply prod_congr rfl
  intro j _
  rw [← opposingFour_eq_partialTranspose_trace]
  exact local_opposingFour _ _ _

/-- Number of raw coordinates active in both binary words. -/
def overlap {J : Type*} [Fintype J] (a b : Bits J) : ℕ :=
  (univ.filter (fun j => a j = 1 ∧ b j = 1)).card

theorem raw_opposingFour_zero {J : Type*} [Fintype J] (a b : Bits J) :
    opposingFour (rawMatrix false a) (rawMatrix false a)
      (rawMatrix false b) (rawMatrix false b) = (16 : ℂ) ^ Fintype.card J := by
  rw [raw_opposingFour]
  simp

theorem raw_opposingFour_one {J : Type*} [Fintype J] (a b : Bits J) :
    opposingFour (rawMatrix true a) (rawMatrix true a)
      (rawMatrix true b) (rawMatrix true b) =
      (16 : ℂ) ^ Fintype.card J * 4 ^ overlap a b := by
  rw [raw_opposingFour]
  have h (j : J) : (if true = true ∧ a j = 1 ∧ b j = 1 then (64 : ℂ) else 16) =
      16 * (if a j = 1 ∧ b j = 1 then 4 else 1) := by
    by_cases hj : a j = 1 ∧ b j = 1 <;> norm_num [hj]
  trans ∏ j, (16 : ℂ) * (if a j = 1 ∧ b j = 1 then 4 else 1)
  · apply prod_congr rfl
    intro j _
    exact h j
  rw [prod_mul_distrib]
  simp only [prod_const, card_univ]
  congr 1
  rw [← prod_filter]
  simp only [prod_const, overlap]

theorem coded_opposingFour_zero {I J : Type*} [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (a b : Bits I) :
    opposingFour (codedMatrix H false a) (codedMatrix H false a)
      (codedMatrix H false b) (codedMatrix H false b) =
      (16 : ℂ) ^ Fintype.card J := raw_opposingFour_zero _ _

theorem coded_opposingFour_one {I J : Type*} [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (a b : Bits I) :
    opposingFour (codedMatrix H true a) (codedMatrix H true a)
      (codedMatrix H true b) (codedMatrix H true b) =
      (16 : ℂ) ^ Fintype.card J * 4 ^ overlap (codeWord H a) (codeWord H b) :=
  raw_opposingFour_one _ _

theorem sum_fin_cons {Q : Type*} [Fintype Q] (n : ℕ)
    (f : (Fin (n+1) → Q) → ℂ) :
    (∑ x : Fin (n+1) → Q, f x) =
      ∑ a : Q, ∑ x : Fin n → Q, f (Fin.cons a x) := by
  calc
    (∑ x : Fin (n+1) → Q, f x) =
        ∑ p : Q × (Fin n → Q), f (Fin.cons p.1 p.2) :=
      (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Q)) f).symm
    _ = _ := Fintype.sum_prod_type _

/-- Matrix multiplication is the sum over its actual open index paths. -/
theorem matrixPath_apply {Q : Type*} [Fintype Q] [DecidableEq Q] (n : ℕ)
    (A : Fin (n+1) → Matrix Q Q ℂ) (a b : Q) :
    (List.ofFn A).prod a b =
      ∑ x : Fin n → Q, ∏ i : Fin (n+1),
        A i (@Fin.cons n (fun _ => Q) a x i) (@Fin.snoc n (fun _ => Q) x b i) := by
  induction n generalizing a b with
  | zero => simp [List.ofFn_succ, Fin.snoc_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih]
    rw [sum_fin_cons]
    apply sum_congr rfl
    intro c _
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [← Fin.cons_snoc_eq_snoc_cons, Fin.cons_zero, Fin.cons_succ]

/-- Closing the endpoints gives the actual natural-cycle contraction. -/
theorem trace_matrixPath {Q : Type*} [Fintype Q] [DecidableEq Q] (n : ℕ)
    (A : Fin (n+1) → Matrix Q Q ℂ) :
    Matrix.trace (List.ofFn A).prod =
      ∑ x : Fin (n+1) → Q, ∏ i : Fin (n+1), A i (x i) (x (finRotate (n+1) i)) := by
  simp only [Matrix.trace, Matrix.diag_apply, matrixPath_apply, sum_fin_cons,
    Fin.snoc_eq_cons_rotate]

/-- Opposing full local cycles on any number of copies. -/
def opposingCycleShuffle {C D : Type*} (m : ℕ) : Equiv.Perm (Fin m → C×D) where
  toFun x i := ((x (finRotate m i)).1,(x ((finRotate m).symm i)).2)
  invFun x i := ((x ((finRotate m).symm i)).1,(x (finRotate m i)).2)
  left_inv x := by
    funext i
    change ((x (finRotate m ((finRotate m).symm i))).1,
      (x ((finRotate m).symm (finRotate m i))).2) = x i
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Prod.eta]
  right_inv x := by
    funext i
    change ((x ((finRotate m).symm (finRotate m i))).1,
      (x (finRotate m ((finRotate m).symm i))).2) = x i
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Prod.eta]

def cycleTensor {Q : Type*} {m : ℕ} (A : Fin m → Matrix Q Q ℂ) :
    Matrix (Fin m → Q) (Fin m → Q) ℂ := fun x y => ∏ i, A i (x i) (y i)

def opposingCycleObservable {C D : Type*} (m : ℕ) :
    Matrix (Fin m → C×D) (Fin m → C×D) ℂ :=
  fun x y => if x = opposingCycleShuffle m y then 1 else 0

def opposingCycle {C D : Type*} [Fintype C] [Fintype D] {m : ℕ}
    (A : Fin m → Matrix (C×D) (C×D) ℂ) : ℂ :=
  ∑ x : Fin m → C×D, cycleTensor A x (opposingCycleShuffle m x)

theorem opposingCycle_eq_observable_trace {C D : Type*} [Fintype C] [Fintype D] {m : ℕ}
    (A : Fin m → Matrix (C×D) (C×D) ℂ) :
    opposingCycle A = Matrix.trace (cycleTensor A * opposingCycleObservable m) := by
  simp [opposingCycle, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    opposingCycleObservable, mul_ite]

private def shiftCycleD {C D : Type*} (m : ℕ) : Equiv.Perm (Fin m → C×D) where
  toFun x i := ((x i).1,(x (finRotate m i)).2)
  invFun x i := ((x i).1,(x ((finRotate m).symm i)).2)
  left_inv x := by
    funext i
    change ((x i).1,(x (finRotate m ((finRotate m).symm i))).2) = x i
    simp only [Equiv.apply_symm_apply, Prod.eta]
  right_inv x := by
    funext i
    change ((x i).1,(x ((finRotate m).symm (finRotate m i))).2) = x i
    simp only [Equiv.symm_apply_apply, Prod.eta]

/-- General opposing cycles, derived from their actual tensor/permutation
matrix, become the trace of the ordered partial-transpose product. -/
theorem opposingCycle_eq_partialTranspose_trace {C D : Type*} [Fintype C] [Fintype D]
    [DecidableEq (C×D)]
    (n : ℕ) (A : Fin (n+1) → Matrix (C×D) (C×D) ℂ) :
    opposingCycle A = Matrix.trace (List.ofFn (fun i => partialTransposeD (A i))).prod := by
  unfold opposingCycle
  calc
    (∑ x : Fin (n+1) → C×D, cycleTensor A x (opposingCycleShuffle (n+1) x)) =
      ∑ x : Fin (n+1) → C×D, cycleTensor A (shiftCycleD (n+1) x)
        (opposingCycleShuffle (n+1) (shiftCycleD (n+1) x)) :=
      (Equiv.sum_comp (shiftCycleD (n+1))
        (fun x => cycleTensor A x (opposingCycleShuffle (n+1) x))).symm
    _ = ∑ x : Fin (n+1) → C×D, ∏ i : Fin (n+1),
        partialTransposeD (A i) (x i) (x (finRotate (n+1) i)) := by
      dsimp only [cycleTensor]
      apply sum_congr rfl
      intro x _
      apply prod_congr rfl
      intro i _
      simp only [opposingCycleShuffle, shiftCycleD, partialTransposeD,
        Equiv.coe_fn_mk, Equiv.apply_symm_apply]
    _ = _ := (trace_matrixPath n (fun i => partialTransposeD (A i))).symm

/-- The four nontrivial slots followed by an arbitrary identity tail. -/
def witnessSlots {Q : Type*} [DecidableEq Q] (r : ℕ) (A B : Matrix Q Q ℂ) :
    Fin (r+4) → Matrix Q Q ℂ :=
  Fin.cons A (Fin.cons A (Fin.cons B (Fin.cons B (fun _ : Fin r => 1))))

/-- Identity slots are removed only after proving the actual full-cycle
contraction identity.  No distinct-cycle substitute is made. -/
theorem opposingCycle_witnessSlots {C D : Type*} [Fintype C] [Fintype D]
    [DecidableEq (C×D)]
    (r : ℕ) (A B : Matrix (C×D) (C×D) ℂ) :
    opposingCycle (witnessSlots r A B) = opposingFour A A B B := by
  rw [opposingCycle_eq_partialTranspose_trace (r+3), opposingFour_eq_partialTranspose_trace]
  simp only [witnessSlots, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    partialTransposeD_one (C := C) (D := D), List.ofFn_const,
    List.prod_cons, List.prod_replicate, one_pow, Matrix.mul_one]

theorem coded_opposingCycle_zero {I J : Type*} [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (r : ℕ) (a b : Bits I) :
    opposingCycle (witnessSlots r (codedMatrix H false a) (codedMatrix H false b)) =
      (16 : ℂ) ^ Fintype.card J := by
  exact (opposingCycle_witnessSlots r _ _).trans (coded_opposingFour_zero H a b)

theorem coded_opposingCycle_one {I J : Type*} [Fintype I] [Fintype J]
    (H : Matrix I J Bit) (r : ℕ) (a b : Bits I) :
    opposingCycle (witnessSlots r (codedMatrix H true a) (codedMatrix H true b)) =
      (16 : ℂ) ^ Fintype.card J * 4 ^ overlap (codeWord H a) (codeWord H b) := by
  exact (opposingCycle_witnessSlots r _ _).trans (coded_opposingFour_one H a b)

#print axioms Extensions.ObservationCodedWitness.local_opposingFour
#print axioms Extensions.ObservationCodedWitness.coded_opposingFour_one
#print axioms Extensions.ObservationCodedWitness.coded_opposingCycle_one

end Extensions.ObservationCodedWitness
