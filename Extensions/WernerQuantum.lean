import Extensions.WernerTwoCopy
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Hull

/-!
# The finite quantum two-copy Werner optimization

Local two-column vectors are represented by their complex coefficient matrices.
This file derives the swap contractions from actual product-vector matrix
expectations, proves their constraints, and constructs physical endpoint vectors.
It does not use a repetition theorem or an asymptotic entropy formula.
-/

noncomputable section

open scoped BigOperators ComplexConjugate Kronecker MatrixOrder ComplexOrder
open Matrix Complex

namespace Extensions
namespace WernerQuantum

variable {D : Type} [Fintype D]

/-- Squared Frobenius norm: the squared Hilbert norm of the reshaped local vector. -/
def normSq (X : Matrix D D ℂ) : ℝ := ∑ i, ∑ j, ‖X i j‖ ^ 2

/-- Reshaping is a genuine bijection between local two-column amplitude vectors
    and coefficient matrices; it imposes no restriction on the local state. -/
def reshape : (D × D → ℂ) ≃ Matrix D D ℂ where
  toFun v i j := v (i, j)
  invFun X p := X p.1 p.2
  left_inv v := by funext p; cases p; rfl
  right_inv X := rfl

theorem reshape_normSq (v : D × D → ℂ) : normSq (reshape v) = ∑ p, ‖v p‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  rfl

/-- Squared overlap of the two normalized local vectors. -/
def overlap (X Y : Matrix D D ℂ) : ℝ := ‖(Xᴴ * Y).trace‖ ^ 2

/-- First-column swap contraction. -/
def marginalOne (X Y : Matrix D D ℂ) : ℝ := normSq (Xᴴ * Y)

/-- Second-column swap contraction. -/
def marginalTwo (X Y : Matrix D D ℂ) : ℝ := normSq (Xᵀᴴ * Yᵀ)

theorem normSq_eq_rt (X : Matrix D D ℂ) : normSq X = Third.rt (X * Xᴴ) := by
  simpa only [normSq, Fintype.sum_prod_type] using (Third.rt_sq X).symm

theorem normSq_nonneg (X : Matrix D D ℂ) : 0 ≤ normSq X := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normSq_transpose (X : Matrix D D ℂ) : normSq Xᵀ = normSq X := by
  unfold normSq
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm

theorem inner_trace (X Y : Matrix D D ℂ) :
    (Xᴴ * Y).trace = ∑ i, ∑ j, conj (X i j) * Y i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

theorem overlap_transpose (X Y : Matrix D D ℂ) : overlap Xᵀ Yᵀ = overlap X Y := by
  unfold overlap
  rw [inner_trace, inner_trace]
  congr 2
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm

theorem overlap_nonneg (X Y : Matrix D D ℂ) : 0 ≤ overlap X Y := sq_nonneg _

theorem overlap_le_one (X Y : Matrix D D ℂ)
    (hX : normSq X = 1) (hY : normSq Y = 1) : overlap X Y ≤ 1 := by
  have h := Third.trace_cauchy Xᴴ Yᴴ
  simp only [Matrix.conjTranspose_conjTranspose] at h
  have hx : Third.rt (Xᴴ * X) = 1 := by
    rw [Third.rt, Matrix.trace_mul_comm]
    exact (normSq_eq_rt X).symm.trans hX
  have hy : Third.rt (Yᴴ * Y) = 1 := by
    rw [Third.rt, Matrix.trace_mul_comm]
    exact (normSq_eq_rt Y).symm.trans hY
  simpa only [overlap, hx, hy, mul_one] using h

theorem marginalOne_lower [DecidableEq D] (X Y : Matrix D D ℂ)
    (hd : 0 < (Fintype.card D : ℝ)) :
    overlap X Y / (Fintype.card D : ℝ) ≤ marginalOne X Y := by
  apply (div_le_iff₀ hd).2
  simpa only [overlap, marginalOne, normSq, mul_comm] using
    WernerTwoCopy.trace_hilbert_schmidt (Xᴴ * Y)

theorem marginalTwo_lower [DecidableEq D] (X Y : Matrix D D ℂ)
    (hd : 0 < (Fintype.card D : ℝ)) :
    overlap X Y / (Fintype.card D : ℝ) ≤ marginalTwo X Y := by
  simpa only [overlap_transpose, marginalOne, marginalTwo] using
    marginalOne_lower Xᵀ Yᵀ hd

/-- The actual pure product vector across the two laboratories. Each laboratory
    has two d-dimensional column registers. -/
def productVector (X Y : Matrix D D ℂ) (p : (D × D) × (D × D)) : ℂ :=
  X p.1.1 p.1.2 * Y p.2.1 p.2.2

/-- Exchange the laboratories' first-column registers. -/
def swapFirst (p : (D × D) × (D × D)) : (D × D) × (D × D) :=
  ((p.2.1, p.1.2), (p.1.1, p.2.2))

/-- Exchange the laboratories' second-column registers. -/
def swapSecond (p : (D × D) × (D × D)) : (D × D) × (D × D) :=
  ((p.1.1, p.2.2), (p.2.1, p.1.2))

private theorem sum_four_reorder (f : D → D → D → D → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ j, ∑ l, ∑ i, ∑ k, f i j k l := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ i, ∑ k, ∑ l, f i j k l) = ∑ i, ∑ l, ∑ k, f i j k l := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Evaluating the first physical swap gives the first matrix contraction. -/
theorem swapFirst_trace (X Y : Matrix D D ℂ) :
    (∑ p, conj (productVector X Y p) * productVector X Y (swapFirst p)) =
      ((Xᴴ * Y) * (Xᴴ * Y)ᴴ).trace := by
  simp only [productVector, swapFirst, Fintype.sum_prod_type, map_mul]
  rw [sum_four_reorder, Third.trace_rect]
  simp only [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, map_sum, map_mul, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem swapFirst_contraction (X Y : Matrix D D ℂ) :
    (∑ p, conj (productVector X Y p) * productVector X Y (swapFirst p)).re =
      marginalOne X Y := by
  rw [swapFirst_trace]
  exact (normSq_eq_rt (Xᴴ * Y)).symm

/-- The second physical swap is the first after transposing both local
    coefficient matrices. -/
theorem swapSecond_contraction (X Y : Matrix D D ℂ) :
    (∑ p, conj (productVector X Y p) * productVector X Y (swapSecond p)).re =
      marginalTwo X Y := by
  have h :
      (∑ p, conj (productVector X Y p) * productVector X Y (swapSecond p)) =
      ∑ p, conj (productVector Xᵀ Yᵀ p) * productVector Xᵀ Yᵀ (swapFirst p) := by
    apply Fintype.sum_equiv
      (Equiv.prodCongr (Equiv.prodComm D D) (Equiv.prodComm D D))
    intro p
    rfl
  rw [h, swapFirst_contraction]
  rfl

/-- Swapping both columns gives the squared overlap of the two local vectors. -/
theorem swapBoth_contraction (X Y : Matrix D D ℂ) :
    (∑ p, conj (productVector X Y p) * productVector X Y p.swap).re = overlap X Y := by
  let z : ℂ := ∑ p : D × D, conj (X p.1 p.2) * Y p.1 p.2
  have hz : (Xᴴ * Y).trace = z := by
    simpa only [z, Fintype.sum_prod_type] using inner_trace X Y
  have h :
      (∑ p, conj (productVector X Y p) * productVector X Y p.swap) = z * conj z := by
    rw [Fintype.sum_prod_type]
    dsimp only [z, productVector, Prod.swap]
    simp only [map_mul, map_sum, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h, Complex.mul_conj]
  simp only [Complex.ofReal_re, overlap, hz, Complex.sq_norm]

/-- The product-vector normalization is the product of the local normalizations. -/
theorem productVector_normSq (X Y : Matrix D D ℂ) :
    (∑ p, ‖productVector X Y p‖ ^ 2) = normSq X * normSq Y := by
  calc
    (∑ p, ‖productVector X Y p‖ ^ 2) =
        (∑ i : D × D, ‖X i.1 i.2‖ ^ 2) * (∑ j : D × D, ‖Y j.1 j.2‖ ^ 2) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [productVector, norm_mul, mul_pow]
    _ = _ := by simp only [normSq, Fintype.sum_prod_type]

/-- A matrix quadratic form, with its real part explicitly selected. -/
def expectation {H : Type} [Fintype H] (v : H → ℂ) (M : Matrix H H ℂ) : ℝ :=
  (∑ p, conj (v p) * (M *ᵥ v) p).re

theorem expectation_add {H : Type} [Fintype H] (v : H → ℂ) (M N : Matrix H H ℂ) :
    expectation v (M + N) = expectation v M + expectation v N := by
  simp only [expectation, Matrix.add_mulVec, Pi.add_apply, mul_add,
    Finset.sum_add_distrib, Complex.add_re]

theorem expectation_sub {H : Type} [Fintype H] (v : H → ℂ) (M N : Matrix H H ℂ) :
    expectation v (M - N) = expectation v M - expectation v N := by
  simp only [expectation, Matrix.sub_mulVec, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib, Complex.sub_re]

theorem expectation_real_smul {H : Type} [Fintype H]
    (v : H → ℂ) (M : Matrix H H ℂ) (c : ℝ) :
    expectation v ((c : ℂ) • M) = c * expectation v M := by
  unfold expectation
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have h : (∑ p, conj (v p) * ((c : ℂ) * (M *ᵥ v) p)) =
      (c : ℂ) * ∑ p, conj (v p) * (M *ᵥ v) p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem expectation_one {H : Type} [Fintype H] [DecidableEq H] (v : H → ℂ) :
    expectation v (1 : Matrix H H ℂ) = ∑ p, ‖v p‖ ^ 2 := by
  simp only [expectation, Matrix.one_mulVec, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

/-- The matrix of a coordinate permutation, specified by its action on amplitudes. -/
def permutationMatrix {H : Type} [DecidableEq H] (s : H → H) : Matrix H H ℂ :=
  fun p q => if s p = q then 1 else 0

theorem permutationMatrix_mulVec {H : Type} [Fintype H] [DecidableEq H]
    (s : H → H) (v : H → ℂ) : permutationMatrix s *ᵥ v = v ∘ s := by
  ext p
  simp [permutationMatrix, Matrix.mulVec, dotProduct]

theorem expectation_permutation {H : Type} [Fintype H] [DecidableEq H]
    (s : H → H) (v : H → ℂ) :
    expectation v (permutationMatrix s) = (∑ p, conj (v p) * v (s p)).re := by
  rw [expectation, permutationMatrix_mulVec]
  rfl

variable [DecidableEq D]

/-- Convert laboratory ordering `(A₁,A₂; B₁,B₂)` to column ordering
    `(A₁,B₁; A₂,B₂)`. This map is its own inverse. -/
def groupColumns (p : (D × D) × (D × D)) : (D × D) × (D × D) :=
  ((p.1.1, p.2.1), (p.1.2, p.2.2))

/-- The actual tensor product of two one-column operators, in laboratory order. -/
def columnTensor (M N : Matrix (D × D) (D × D) ℂ) :
    Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) ℂ :=
  (M ⊗ₖ N).submatrix groupColumns groupColumns

/-- The one-column Werner score `A I - B F`, where `F` exchanges laboratories. -/
def oneColumnScore (A B : ℝ) : Matrix (D × D) (D × D) ℂ :=
  (A : ℂ) • 1 - (B : ℂ) • permutationMatrix Prod.swap

/-- The two-column quantum score, defined by its literal tensor product. -/
def twoColumnScore (A B : ℝ) :
    Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) ℂ :=
  columnTensor (oneColumnScore A B) (oneColumnScore A B)

omit [Fintype D] in
private theorem columnTensor_one_one :
    columnTensor (1 : Matrix (D × D) (D × D) ℂ) 1 = 1 := by
  ext ⟨⟨i, j⟩, ⟨k, l⟩⟩ ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp only [columnTensor, Matrix.submatrix_apply, Matrix.kronecker_apply, groupColumns,
    Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

omit [Fintype D] in
private theorem columnTensor_swap_one :
    columnTensor (permutationMatrix (Prod.swap : D × D → D × D)) 1 =
      permutationMatrix swapFirst := by
  ext ⟨⟨i, j⟩, ⟨k, l⟩⟩ ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp only [columnTensor, Matrix.submatrix_apply, Matrix.kronecker_apply, groupColumns,
    Matrix.one_apply, permutationMatrix, swapFirst, Prod.swap, Prod.mk.injEq]
  split_ifs <;> simp_all

omit [Fintype D] in
private theorem columnTensor_one_swap :
    columnTensor (1 : Matrix (D × D) (D × D) ℂ) (permutationMatrix Prod.swap) =
      permutationMatrix swapSecond := by
  ext ⟨⟨i, j⟩, ⟨k, l⟩⟩ ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp only [columnTensor, Matrix.submatrix_apply, Matrix.kronecker_apply, groupColumns,
    Matrix.one_apply, permutationMatrix, swapSecond, Prod.swap, Prod.mk.injEq]
  split_ifs <;> simp_all

omit [Fintype D] in
private theorem columnTensor_swap_swap :
    columnTensor (permutationMatrix (Prod.swap : D × D → D × D))
      (permutationMatrix Prod.swap) = permutationMatrix Prod.swap := by
  ext ⟨⟨i, j⟩, ⟨k, l⟩⟩ ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp only [columnTensor, Matrix.submatrix_apply, Matrix.kronecker_apply, groupColumns,
    permutationMatrix, Prod.swap, Prod.mk.injEq]
  split_ifs <;> simp_all

omit [Fintype D] in
/-- The tensor-product score is precisely the four physically defined swaps. -/
theorem twoColumnScore_expansion (A B : ℝ) :
    (twoColumnScore (D := D) A B) =
      ((A ^ 2 : ℝ) : ℂ) • 1 - ((A * B : ℝ) : ℂ) •
        (permutationMatrix swapFirst + permutationMatrix swapSecond) +
      ((B ^ 2 : ℝ) : ℂ) • permutationMatrix Prod.swap := by
  have h : (twoColumnScore (D := D) A B) =
      ((A ^ 2 : ℝ) : ℂ) • columnTensor (1 : Matrix (D × D) (D × D) ℂ) 1 -
      ((A * B : ℝ) : ℂ) •
        (columnTensor (permutationMatrix Prod.swap) 1 +
         columnTensor (1 : Matrix (D × D) (D × D) ℂ) (permutationMatrix Prod.swap)) +
      ((B ^ 2 : ℝ) : ℂ) • columnTensor (permutationMatrix Prod.swap)
        (permutationMatrix (Prod.swap : D × D → D × D)) := by
    ext p q
    simp only [twoColumnScore, oneColumnScore, columnTensor, Matrix.submatrix_apply, groupColumns,
      Matrix.kronecker_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_pow, Complex.ofReal_mul]
    ring
  rw [h, columnTensor_one_one, columnTensor_swap_one, columnTensor_one_swap,
    columnTensor_swap_swap]

/-- Quantum expectation of the two-column Werner score on a product of local vectors. -/
def score (A B : ℝ) (X Y : Matrix D D ℂ) : ℝ :=
  expectation (productVector X Y) (twoColumnScore A B)

/-- The physical two-column expectation, with normalization factors retained. -/
theorem score_expansion (A B : ℝ) (X Y : Matrix D D ℂ) :
    score A B X Y =
      A ^ 2 * (normSq X * normSq Y) -
      A * B * (marginalOne X Y + marginalTwo X Y) + B ^ 2 * overlap X Y := by
  unfold score
  rw [twoColumnScore_expansion, expectation_add, expectation_sub,
    expectation_real_smul, expectation_real_smul, expectation_real_smul,
    expectation_add, expectation_one, productVector_normSq,
    expectation_permutation, expectation_permutation, expectation_permutation,
    swapFirst_contraction, swapSecond_contraction, swapBoth_contraction]

/-- A universal quantum upper bound, with no assumed contraction inequalities. -/
theorem score_upper (A B : ℝ) (X Y : Matrix D D ℂ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 < (Fintype.card D : ℝ))
    (hX : normSq X = 1) (hY : normSq Y = 1) :
    score A B X Y ≤ max (A ^ 2) (A ^ 2 - 2 * A * B / (Fintype.card D : ℝ) + B ^ 2) := by
  rw [score_expansion, hX, hY, mul_one, mul_one]
  exact WernerTwoCopy.scalar_upper hA hB hd
    (overlap_nonneg X Y) (overlap_le_one X Y hX hY)
    (marginalOne_lower X Y hd) (marginalTwo_lower X Y hd)

/-- The physical local product letter `|i,i⟩`. -/
def productLetter (i : D) : Matrix D D ℂ := Matrix.single i i 1

theorem productLetter_normalized (i : D) : normSq (productLetter i) = 1 := by
  simp [normSq, productLetter, Matrix.single_apply, apply_ite, ite_and]

private theorem productLetter_cross {i j : D} (hij : i ≠ j) :
    (productLetter i)ᴴ * productLetter j = 0 := by
  simp only [productLetter, Matrix.conjTranspose_single, star_one]
  exact Matrix.single_mul_single_of_ne (1 : ℂ) i i j hij (1 : ℂ)

omit [Fintype D] in
private theorem productLetter_transpose (i : D) : (productLetter i)ᵀ = productLetter i := by
  simp only [productLetter, Matrix.transpose_single]

/-- Orthogonal product letters realize the first scalar endpoint as actual vectors. -/
theorem score_productLetters (A B : ℝ) {i j : D} (hij : i ≠ j) :
    score A B (productLetter i) (productLetter j) = A ^ 2 := by
  rw [score_expansion, productLetter_normalized, productLetter_normalized]
  simp [marginalOne, marginalTwo, overlap, productLetter_transpose,
    productLetter_cross hij, normSq]

/-- A real multiple of the diagonal coefficient matrix. -/
def diagonalVector (c : ℝ) : Matrix D D ℂ := (c : ℂ) • 1

omit [DecidableEq D] in
theorem normSq_real_smul (c : ℝ) (X : Matrix D D ℂ) :
    normSq ((c : ℂ) • X) = c ^ 2 * normSq X := by
  simp only [normSq, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

theorem normSq_identity : normSq (1 : Matrix D D ℂ) = (Fintype.card D : ℝ) := by
  simp [normSq, Matrix.one_apply, apply_ite]

theorem diagonalVector_normSq (c : ℝ) :
    normSq (diagonalVector (D := D) c) = (Fintype.card D : ℝ) * c ^ 2 := by
  rw [diagonalVector, normSq_real_smul, normSq_identity]
  ring

omit [Fintype D] in
private theorem diagonalVector_transpose (c : ℝ) :
    (diagonalVector (D := D) c)ᵀ = diagonalVector c := by
  simp [diagonalVector]

private theorem diagonalVector_cross (c : ℝ) :
    (diagonalVector (D := D) c)ᴴ * diagonalVector c = diagonalVector (c ^ 2) := by
  unfold diagonalVector
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_smul, one_mul]
  congr 1
  simp [pow_two]

private theorem diagonalVector_trace (c : ℝ) :
    (diagonalVector (D := D) c).trace = (((Fintype.card D : ℝ) * c : ℝ) : ℂ) := by
  simp only [diagonalVector, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

private theorem diagonalVector_overlap (c : ℝ) :
    overlap (diagonalVector (D := D) c) (diagonalVector c) =
      ((Fintype.card D : ℝ) * c ^ 2) ^ 2 := by
  rw [overlap, diagonalVector_cross, diagonalVector_trace]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The physical normalized local maximally entangled vector
    `d^(-1/2) ∑ᵢ |i,i⟩`, represented by its coefficient matrix. -/
def maximallyEntangled : Matrix D D ℂ :=
  diagonalVector ((Real.sqrt (Fintype.card D : ℝ))⁻¹)

omit [DecidableEq D] in
private theorem maximallyEntangled_coefficient (hd : 0 < (Fintype.card D : ℝ)) :
    (Fintype.card D : ℝ) * ((Real.sqrt (Fintype.card D : ℝ))⁻¹) ^ 2 = 1 := by
  calc
    (Fintype.card D : ℝ) * ((Real.sqrt (Fintype.card D : ℝ))⁻¹) ^ 2 =
        (Fintype.card D : ℝ) / (Real.sqrt (Fintype.card D : ℝ)) ^ 2 := by
      simp only [div_eq_mul_inv, inv_pow]
    _ = 1 := by rw [Real.sq_sqrt hd.le, div_self (ne_of_gt hd)]

theorem maximallyEntangled_normalized (hd : 0 < (Fintype.card D : ℝ)) :
    normSq (maximallyEntangled (D := D)) = 1 := by
  rw [maximallyEntangled, diagonalVector_normSq, maximallyEntangled_coefficient hd]

theorem maximallyEntangled_overlap (hd : 0 < (Fintype.card D : ℝ)) :
    overlap (maximallyEntangled (D := D)) maximallyEntangled = 1 := by
  rw [maximallyEntangled, diagonalVector_overlap, maximallyEntangled_coefficient hd]
  norm_num

theorem maximallyEntangled_marginalOne (hd : 0 < (Fintype.card D : ℝ)) :
    marginalOne (maximallyEntangled (D := D)) maximallyEntangled =
      1 / (Fintype.card D : ℝ) := by
  rw [marginalOne, maximallyEntangled, diagonalVector_cross, diagonalVector_normSq]
  let c := (Real.sqrt (Fintype.card D : ℝ))⁻¹
  have hc : (Fintype.card D : ℝ) * c ^ 2 = 1 := maximallyEntangled_coefficient hd
  have hc' : c ^ 2 = 1 / (Fintype.card D : ℝ) :=
    (eq_div_iff (ne_of_gt hd)).2 (by simpa only [mul_comm] using hc)
  change (Fintype.card D : ℝ) * (c ^ 2) ^ 2 = _
  calc
    (Fintype.card D : ℝ) * (c ^ 2) ^ 2 = ((Fintype.card D : ℝ) * c ^ 2) * c ^ 2 := by ring
    _ = 1 / (Fintype.card D : ℝ) := by rw [hc, one_mul, hc']

theorem maximallyEntangled_marginalTwo (hd : 0 < (Fintype.card D : ℝ)) :
    marginalTwo (maximallyEntangled (D := D)) maximallyEntangled =
      1 / (Fintype.card D : ℝ) := by
  simp only [marginalTwo, maximallyEntangled, diagonalVector_transpose]
  exact maximallyEntangled_marginalOne hd

/-- Identical local maximally entangled vectors realize the second scalar endpoint. -/
theorem score_maximallyEntangled (A B : ℝ) (hd : 0 < (Fintype.card D : ℝ)) :
    score A B (maximallyEntangled (D := D)) maximallyEntangled =
      A ^ 2 - 2 * A * B / (Fintype.card D : ℝ) + B ^ 2 := by
  rw [score_expansion, maximallyEntangled_normalized hd,
    maximallyEntangled_marginalOne hd, maximallyEntangled_marginalTwo hd,
    maximallyEntangled_overlap hd]
  ring

/-- The set of scores of normalized product vectors across the laboratories. -/
def productScores (A B : ℝ) : Set ℝ :=
  {s | ∃ X Y : Matrix D D ℂ, normSq X = 1 ∧ normSq Y = 1 ∧ score A B X Y = s}

/-- Exact finite two-column quantum optimization. The upper bound and both
    endpoint states are proved from the displayed physical matrix definitions. -/
theorem twoColumn_optimum (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : 2 ≤ Fintype.card D) :
    IsGreatest (productScores (D := D) A B)
      (max (A ^ 2) (A ^ 2 - 2 * A * B / (Fintype.card D : ℝ) + B ^ 2)) := by
  have hdpos : 0 < (Fintype.card D : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hd)
  constructor
  · by_cases h : A ^ 2 - 2 * A * B / (Fintype.card D : ℝ) + B ^ 2 ≤ A ^ 2
    · obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card
        (lt_of_lt_of_le (by decide : 1 < 2) hd)
      refine ⟨productLetter i, productLetter j, productLetter_normalized i,
        productLetter_normalized j, ?_⟩
      rw [score_productLetters A B hij, max_eq_left h]
    · refine ⟨maximallyEntangled, maximallyEntangled, maximallyEntangled_normalized hdpos,
        maximallyEntangled_normalized hdpos, ?_⟩
      rw [score_maximallyEntangled A B hdpos, max_eq_right (le_of_lt (lt_of_not_ge h))]
  · intro s hs
    obtain ⟨X, Y, hX, hY, rfl⟩ := hs
    exact score_upper A B X Y hA hB hdpos hX hY

/-- The rank-one density matrix `|v⟩⟨v|`, without a normalization assumption. -/
def pureDensity {H : Type} (v : H → ℂ) : Matrix H H ℂ := Matrix.vecMulVec v (star v)

theorem pureDensity_posSemidef {H : Type} [Fintype H] (v : H → ℂ) : (pureDensity v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

/-- The matrix trace pairing agrees with the actual vector expectation. -/
theorem pureDensity_expectation {H : Type} [Fintype H]
    (v : H → ℂ) (M : Matrix H H ℂ) :
    Third.rt (pureDensity v * M) = expectation v M := by
  unfold Third.rt pureDensity
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rfl

theorem pureDensity_trace {H : Type} [Fintype H] [DecidableEq H] (v : H → ℂ) :
    Third.rt (pureDensity v) = ∑ p, ‖v p‖ ^ 2 := by
  have h := pureDensity_expectation v (1 : Matrix H H ℂ)
  rw [mul_one, expectation_one] at h
  exact h

/-- Trace against a fixed matrix, as a real-linear functional. -/
def traceFunctional {H : Type} [Fintype H] (M : Matrix H H ℂ) :
    Matrix H H ℂ →ₗ[ℝ] ℝ where
  toFun ρ := Third.rt (ρ * M)
  map_add' ρ σ := by simp [Third.rt, add_mul, Matrix.trace_add]
  map_smul' c ρ := by simp [Third.rt, smul_mul_assoc, Matrix.trace_smul]

/-- All normalized pure product states across `A₁A₂ : B₁B₂`. The local
    vectors themselves may be entangled across their two column registers. -/
def productPureStates : Set (Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) ℂ) :=
  {ρ | ∃ X Y : Matrix D D ℂ, normSq X = 1 ∧ normSq Y = 1 ∧
    pureDensity (productVector X Y) = ρ}

/-- Finite-dimensional separable states, defined as the convex hull of normalized
    pure products across the laboratories. This includes arbitrary finite mixtures. -/
def separableStates : Set (Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) ℂ) :=
  convexHull ℝ (productPureStates (D := D))

/-- Every matrix in the displayed separable set is positive semidefinite and has
    unit trace; normalization is not left as an external convention. -/
theorem separableStates_density {ρ : Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) ℂ}
    (hρ : ρ ∈ separableStates (D := D)) : ρ.PosSemidef ∧ Third.rt ρ = 1 := by
  have hconv : Convex ℝ {σ : Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) ℂ |
      σ.PosSemidef ∧ Third.rt σ = 1} := by
    intro R hR S hS a b ha hb hab
    constructor
    · exact (hR.1.smul ha).add (hS.1.smul hb)
    · simp only [Third.rt, Matrix.trace_add, Matrix.trace_smul, Complex.add_re,
        Complex.smul_re, smul_eq_mul]
      change a * Third.rt R + b * Third.rt S = 1
      rw [hR.2, hS.2, mul_one, mul_one, hab]
  apply (convexHull_min (t := {σ | σ.PosSemidef ∧ Third.rt σ = 1}) ?_ hconv) hρ
  intro σ hσ
  obtain ⟨X, Y, hX, hY, rfl⟩ := hσ
  refine ⟨pureDensity_posSemidef _, ?_⟩
  rw [pureDensity_trace, productVector_normSq, hX, hY, mul_one]

/-- The universal upper bound extends to every separable density matrix by
    linearity of the actual quantum trace pairing. -/
theorem separable_score_upper (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : 0 < (Fintype.card D : ℝ))
    {ρ : Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) ℂ}
    (hρ : ρ ∈ separableStates (D := D)) :
    Third.rt (ρ * twoColumnScore A B) ≤
      max (A ^ 2) (A ^ 2 - 2 * A * B / (Fintype.card D : ℝ) + B ^ 2) := by
  let bound := max (A ^ 2) (A ^ 2 - 2 * A * B / (Fintype.card D : ℝ) + B ^ 2)
  have hconv : Convex ℝ {σ | traceFunctional (twoColumnScore (D := D) A B) σ ≤ bound} :=
    (convex_Iic bound).linear_preimage (traceFunctional (twoColumnScore (D := D) A B))
  apply (convexHull_min (t := {σ | traceFunctional (twoColumnScore (D := D) A B) σ ≤ bound})
    ?_ hconv) hρ
  intro σ hσ
  obtain ⟨X, Y, hX, hY, rfl⟩ := hσ
  change Third.rt (pureDensity (productVector X Y) * twoColumnScore A B) ≤ bound
  rw [pureDensity_expectation]
  exact score_upper A B X Y hA hB hd hX hY

/-- The full finite quantum optimization over separable density matrices.
    The maximum is attained by a physical state, and both endpoint states were
    constructed explicitly. No scalar feasibility assumption is imported. -/
theorem separable_twoColumn_optimum (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : 2 ≤ Fintype.card D) :
    IsGreatest ((traceFunctional (twoColumnScore (D := D) A B)) '' separableStates)
      (max (A ^ 2) (A ^ 2 - 2 * A * B / (Fintype.card D : ℝ) + B ^ 2)) := by
  have hdpos : 0 < (Fintype.card D : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hd)
  constructor
  · obtain ⟨X, Y, hX, hY, hscore⟩ := (twoColumn_optimum A B hA hB hd).1
    refine ⟨pureDensity (productVector X Y), ?_, ?_⟩
    · exact subset_convexHull ℝ productPureStates ⟨X, Y, hX, hY, rfl⟩
    · change Third.rt (pureDensity (productVector X Y) * twoColumnScore A B) = _
      rw [pureDensity_expectation]
      exact hscore
  · intro s hs
    obtain ⟨ρ, hρ, rfl⟩ := hs
    exact separable_score_upper A B hA hB hdpos hρ

/-- The two-column tilted Werner score used in the manuscript. -/
def tiltedScore (u : ℝ) :
    Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) ℂ :=
  twoColumnScore ((1 + Real.exp u) / 2) ((Real.exp u - 1) / 2)

/-- Direct nonnegative-tilt specialization of the complete finite quantum
    maximum, before taking a logarithm or invoking any repetition theorem. -/
theorem tilted_nonnegative_optimum (u : ℝ) (hu : 0 ≤ u) (hd : 2 ≤ Fintype.card D) :
    IsGreatest ((traceFunctional (tiltedScore (D := D) u)) '' separableStates)
      (max (((1 + Real.exp u) / 2) ^ 2)
        (1 - ((Fintype.card D : ℝ) - 1) / (2 * (Fintype.card D : ℝ)) +
          (((Fintype.card D : ℝ) - 1) / (2 * (Fintype.card D : ℝ))) * Real.exp (2 * u))) := by
  have hdpos : 0 < (Fintype.card D : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hd)
  have hA : 0 ≤ (1 + Real.exp u) / 2 := by positivity
  have hB : 0 ≤ (Real.exp u - 1) / 2 :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp hu)) (by norm_num)
  have h := separable_twoColumn_optimum ((1 + Real.exp u) / 2)
    ((Real.exp u - 1) / 2) hA hB hd
  have he : Real.exp (2 * u) = (Real.exp u) ^ 2 := by
    simpa using Real.exp_nat_mul u 2
  have hv : ((1 + Real.exp u) / 2) ^ 2 -
      2 * ((1 + Real.exp u) / 2) * ((Real.exp u - 1) / 2) / (Fintype.card D : ℝ) +
      ((Real.exp u - 1) / 2) ^ 2 =
      1 - ((Fintype.card D : ℝ) - 1) / (2 * (Fintype.card D : ℝ)) +
        (((Fintype.card D : ℝ) - 1) / (2 * (Fintype.card D : ℝ))) * Real.exp (2 * u) := by
    rw [he]
    field_simp
    ring
  simpa only [tiltedScore, hv] using h

/-- The known antisymmetric two-copy endpoint, now derived from the same
    fully specified quantum optimization. -/
theorem antisymmetric_twoColumn_optimum (hd : 2 ≤ Fintype.card D) :
    IsGreatest ((traceFunctional (twoColumnScore (D := D) (1 / 2) (1 / 2))) '' separableStates)
      (((Fintype.card D : ℝ) - 1) / (2 * (Fintype.card D : ℝ))) := by
  have hdreal : (2 : ℝ) ≤ (Fintype.card D : ℝ) := by exact_mod_cast hd
  have hdpos : 0 < (Fintype.card D : ℝ) := lt_of_lt_of_le (by norm_num) hdreal
  have h := separable_twoColumn_optimum (D := D) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) hd
  have he : (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2) * (1 / 2) / (Fintype.card D : ℝ) +
      (1 / 2) ^ 2 = ((Fintype.card D : ℝ) - 1) / (2 * (Fintype.card D : ℝ)) := by
    field_simp
    ring
  have hdom : (1 / 2 : ℝ) ^ 2 ≤
      ((Fintype.card D : ℝ) - 1) / (2 * (Fintype.card D : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith
  simpa only [he, max_eq_right hdom] using h

omit [Fintype D] in
private theorem swap_adjoint :
    (permutationMatrix (Prod.swap : D × D → D × D))ᴴ = permutationMatrix Prod.swap := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [permutationMatrix, Matrix.conjTranspose_apply, Prod.mk.injEq, Prod.swap,
    and_comm, eq_comm]

private theorem swap_square :
    permutationMatrix (Prod.swap : D × D → D × D) * permutationMatrix Prod.swap = 1 := by
  ext p q
  simp only [Matrix.mul_apply, permutationMatrix, ite_mul, one_mul, zero_mul]
  simp [Matrix.one_apply]

/-- The symmetric sector matrix `(I+F)/2`. -/
def symmetricProjector : Matrix (D × D) (D × D) ℂ :=
  (1 / 2 : ℝ) • (1 + permutationMatrix Prod.swap)

/-- The antisymmetric sector matrix `(I-F)/2`. -/
def antisymmetricProjector : Matrix (D × D) (D × D) ℂ :=
  (1 / 2 : ℝ) • (1 - permutationMatrix Prod.swap)

private theorem symmetric_square_factor :
    ((1 : Matrix (D × D) (D × D) ℂ) + permutationMatrix Prod.swap) *
      (1 + permutationMatrix Prod.swap)ᴴ =
      (2 : ℝ) • (1 + permutationMatrix Prod.swap) := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, swap_adjoint,
    add_mul, mul_add, mul_add]
  simp only [one_mul, mul_one, swap_square]
  module

private theorem antisymmetric_square_factor :
    ((1 : Matrix (D × D) (D × D) ℂ) - permutationMatrix Prod.swap) *
      (1 - permutationMatrix Prod.swap)ᴴ =
      (2 : ℝ) • (1 - permutationMatrix Prod.swap) := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, swap_adjoint,
    sub_mul, mul_sub, mul_sub]
  simp only [one_mul, mul_one, swap_square]
  module

theorem symmetricProjector_posSemidef : (symmetricProjector (D := D)).PosSemidef := by
  have h := (Matrix.posSemidef_self_mul_conjTranspose
    ((1 : Matrix (D × D) (D × D) ℂ) + permutationMatrix Prod.swap)).smul
    (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  rw [symmetric_square_factor, smul_smul] at h
  norm_num at h
  simpa [symmetricProjector, smul_add] using h

theorem antisymmetricProjector_posSemidef : (antisymmetricProjector (D := D)).PosSemidef := by
  have h := (Matrix.posSemidef_self_mul_conjTranspose
    ((1 : Matrix (D × D) (D × D) ℂ) - permutationMatrix Prod.swap)).smul
    (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  rw [antisymmetric_square_factor, smul_smul] at h
  norm_num at h
  exact h

omit [Fintype D] in
theorem projectors_sum : symmetricProjector (D := D) + antisymmetricProjector = 1 := by
  unfold symmetricProjector antisymmetricProjector
  module

omit [Fintype D] in
/-- The tilted matrix is exactly `P₊ + exp(u) P₋`. -/
theorem oneColumnScore_tilted (u : ℝ) :
    oneColumnScore (D := D) ((1 + Real.exp u) / 2) ((Real.exp u - 1) / 2) =
      symmetricProjector + Real.exp u • antisymmetricProjector := by
  ext p q
  simp only [oneColumnScore, symmetricProjector, antisymmetricProjector,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

private theorem tilted_oneColumn_posSemidef (u : ℝ) :
    (oneColumnScore (D := D) ((1 + Real.exp u) / 2) ((Real.exp u - 1) / 2)).PosSemidef := by
  rw [oneColumnScore_tilted]
  exact symmetricProjector_posSemidef.add
    (antisymmetricProjector_posSemidef.smul (Real.exp_nonneg u))

/-- The explicit tilted two-column operator is positive for every real tilt. -/
theorem tiltedScore_posSemidef (u : ℝ) : (tiltedScore (D := D) u).PosSemidef := by
  exact ((tilted_oneColumn_posSemidef (D := D) u).kronecker
    (tilted_oneColumn_posSemidef (D := D) u)).submatrix groupColumns

/-- For nonpositive tilt, the complete two-column score is at most the identity. -/
theorem tiltedScore_le_one (u : ℝ) (hu : u ≤ 0) : tiltedScore (D := D) u ≤ 1 := by
  let Y : Matrix (D × D) (D × D) ℂ :=
    oneColumnScore ((1 + Real.exp u) / 2) ((Real.exp u - 1) / 2)
  have hY : Y.PosSemidef := tilted_oneColumn_posSemidef u
  have hdiff : (1 - Y).PosSemidef := by
    have he : 1 - Y = (1 - Real.exp u) • (antisymmetricProjector (D := D)) := by
      dsimp only [Y]
      rw [oneColumnScore_tilted, ← projectors_sum]
      module
    rw [he]
    exact antisymmetricProjector_posSemidef.smul
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hu))
  have he : ((1 : Matrix (D × D) (D × D) ℂ) ⊗ₖ 1) - (Y ⊗ₖ Y) =
      ((1 - Y) ⊗ₖ (1 : Matrix (D × D) (D × D) ℂ)) + (Y ⊗ₖ (1 - Y)) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply]
    ring
  have hpos : (((1 : Matrix (D × D) (D × D) ℂ) ⊗ₖ 1) - (Y ⊗ₖ Y)).PosSemidef := by
    rw [he]
    exact (hdiff.kronecker Matrix.PosSemidef.one).add (hY.kronecker hdiff)
  have h := hpos.submatrix groupColumns
  change (columnTensor (1 : Matrix (D × D) (D × D) ℂ) 1 - columnTensor Y Y).PosSemidef at h
  rw [columnTensor_one_one] at h
  exact Matrix.le_iff.mpr h

/-- Identical local product letters attain the symmetric value `(A-B)²`. -/
theorem score_identicalLetter (A B : ℝ) (i : D) :
    score A B (productLetter i) (productLetter i) = (A - B) ^ 2 := by
  have hc : (productLetter i)ᴴ * productLetter i = productLetter i := by
    simp [productLetter]
  have hf : marginalOne (productLetter i) (productLetter i) = 1 := by
    rw [marginalOne, hc, productLetter_normalized]
  have hg : marginalTwo (productLetter i) (productLetter i) = 1 := by
    rw [marginalTwo, productLetter_transpose]
    exact hf
  have hr : overlap (productLetter i) (productLetter i) = 1 := by
    simp [overlap, productLetter]
  rw [score_expansion, productLetter_normalized, hf, hg, hr]
  ring

/-- The nonpositive-tilt branch of the exact quantum optimization. -/
theorem tilted_nonpositive_optimum (u : ℝ) (hu : u ≤ 0) (hd : 2 ≤ Fintype.card D) :
    IsGreatest ((traceFunctional (tiltedScore (D := D) u)) '' separableStates) 1 := by
  constructor
  · obtain ⟨i, _, _⟩ := Fintype.exists_pair_of_one_lt_card
      (lt_of_lt_of_le (by decide : 1 < 2) hd)
    refine ⟨pureDensity (productVector (productLetter i) (productLetter i)), ?_, ?_⟩
    · exact subset_convexHull ℝ productPureStates
        ⟨productLetter i, productLetter i, productLetter_normalized i, productLetter_normalized i, rfl⟩
    · change Third.rt (pureDensity (productVector (productLetter i) (productLetter i)) *
        tiltedScore u) = 1
      rw [pureDensity_expectation]
      change score ((1 + Real.exp u) / 2) ((Real.exp u - 1) / 2)
        (productLetter i) (productLetter i) = 1
      rw [score_identicalLetter]
      ring
  · intro s hs
    obtain ⟨ρ, hρ, rfl⟩ := hs
    have hdensity := separableStates_density hρ
    change Third.rt (ρ * tiltedScore u) ≤ 1
    calc
      Third.rt (ρ * tiltedScore u) ≤ Third.rt (ρ * 1) :=
        Third.tr_mono hdensity.1.nonneg (tiltedScore_le_one u hu)
      _ = 1 := by rw [mul_one, hdensity.2]

/-- The complete finite two-column tilted Werner maximum for every real tilt.
    Taking half its logarithm gives the finite moment in the manuscript. -/
theorem tilted_optimum (u : ℝ) (hd : 2 ≤ Fintype.card D) :
    IsGreatest ((traceFunctional (tiltedScore (D := D) u)) '' separableStates)
      (if u ≤ 0 then 1 else
        max (((1 + Real.exp u) / 2) ^ 2)
          (1 - ((Fintype.card D : ℝ) - 1) / (2 * (Fintype.card D : ℝ)) +
            (((Fintype.card D : ℝ) - 1) / (2 * (Fintype.card D : ℝ))) * Real.exp (2 * u))) := by
  by_cases hu : u ≤ 0
  · rw [if_pos hu]
    exact tilted_nonpositive_optimum u hu hd
  · rw [if_neg hu]
    exact tilted_nonnegative_optimum u (le_of_lt (lt_of_not_ge hu)) hd

end WernerQuantum

end Extensions
