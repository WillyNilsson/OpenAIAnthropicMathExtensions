import Extensions.Third
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-!
# The complex polar trace inequality for repetition

This module proves the actual finite-matrix polar inequality used to remove
the positivity restriction on Hilbert--Schmidt local test matrices. The proof
uses the positive block matrix of a matrix and its two absolute values; it
does not assume a polar factorization and includes singular matrices.

The main positive-tensor multiplicativity theorem is not a conclusion of this
module. Tensor regrouping, the common-subset selection, the universal
covariance, and the asymptotic estimate remain separate obligations.
-/

noncomputable section

namespace Extensions.RepetitionPolar

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Squared Hilbert--Schmidt norm, with the norm convention explicit. -/
def hsSq (X : Matrix I I ℂ) : ℝ := Third.rt (X * Xᴴ)

omit [DecidableEq I] in
theorem hsSq_eq_sum (X : Matrix I I ℂ) :
    hsSq X = ∑ p : I × I, ‖X p.1 p.2‖ ^ 2 := Third.rt_sq X

omit [DecidableEq I] in
theorem hsSq_nonneg (X : Matrix I I ℂ) : 0 ≤ hsSq X := by
  rw [hsSq_eq_sum]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq I] in
theorem hsSq_eq_zero_iff (X : Matrix I I ℂ) : hsSq X = 0 ↔ X = 0 := by
  constructor
  · intro h
    rw [hsSq_eq_sum] at h
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p (_ : p ∈ (Finset.univ : Finset (I × I))) => sq_nonneg ‖X p.1 p.2‖)).mp h
    ext i j
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (he (i, j) (Finset.mem_univ _)))
  · rintro rfl
    simp [hsSq, Third.rt]

omit [DecidableEq I] in
theorem hsSq_smul (c : ℂ) (X : Matrix I I ℂ) :
    hsSq (c • X) = ‖c‖ ^ 2 * hsSq X := by
  simp only [hsSq_eq_sum, Matrix.smul_apply, norm_smul, mul_pow, Finset.mul_sum]

omit [DecidableEq I] in
theorem hsSq_adjoint (X : Matrix I I ℂ) : hsSq Xᴴ = hsSq X := by
  change (Xᴴ * Xᴴᴴ).trace.re = (X * Xᴴ).trace.re
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

/-- Taking the matrix absolute value preserves squared Hilbert--Schmidt norm. -/
theorem hsSq_abs (X : Matrix I I ℂ) : hsSq (CFC.abs X) = hsSq X := by
  have h := (CFC.abs_nonneg X).posSemidef.isHermitian
  have hsq : CFC.abs X * CFC.abs X = Xᴴ * X := by
    simpa only [Matrix.star_eq_conjTranspose] using CFC.abs_mul_abs X
  unfold hsSq
  rw [h.eq, hsq, Third.rt, Matrix.trace_mul_comm]
  rfl

/-- The left absolute value also preserves squared Hilbert--Schmidt norm. -/
theorem hsSq_abs_adjoint (X : Matrix I I ℂ) : hsSq (CFC.abs Xᴴ) = hsSq X := by
  rw [hsSq_abs]
  change (Xᴴ * Xᴴᴴ).trace.re = (X * Xᴴ).trace.re
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

private theorem block_diagonal_nonneg {A B : Matrix I I ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ Matrix.fromBlocks A (0 : Matrix I I ℂ) 0 B := by
  let S := Matrix.fromBlocks (CFC.sqrt A) (0 : Matrix I I ℂ) 0 (CFC.sqrt B)
  have h := (Matrix.posSemidef_self_mul_conjTranspose S).nonneg
  have ha := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hb := (CFC.sqrt_nonneg B).posSemidef.isHermitian
  dsimp only [S] at h
  rw [Matrix.fromBlocks_conjTranspose, ha.eq, hb.eq, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply] at h
  simpa only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    CFC.sqrt_mul_sqrt_self A hA, CFC.sqrt_mul_sqrt_self B hB] using h

/-- The Hermitian dilation of an arbitrary complex matrix. -/
def dilation (X : Matrix I I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks 0 X Xᴴ 0

omit [Fintype I] [DecidableEq I] in
theorem dilation_hermitian (X : Matrix I I ℂ) : (dilation X).IsHermitian := by
  exact Matrix.IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero

/-- The dilation has the two actual matrix absolute values on its diagonal. -/
theorem abs_dilation (X : Matrix I I ℂ) :
    CFC.abs (dilation X) =
      Matrix.fromBlocks (CFC.abs Xᴴ) (0 : Matrix I I ℂ) 0 (CFC.abs X) := by
  change CFC.sqrt ((dilation X)ᴴ * dilation X) = _
  apply CFC.sqrt_unique _
    (block_diagonal_nonneg (CFC.abs_nonneg Xᴴ) (CFC.abs_nonneg X))
  rw [(dilation_hermitian X).eq]
  simp only [dilation, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, CFC.abs_mul_abs, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

/-- The positive block associated to any complex matrix, including singular ones. -/
theorem abs_block_nonneg (X : Matrix I I ℂ) :
    0 ≤ Matrix.fromBlocks (CFC.abs Xᴴ) X Xᴴ (CFC.abs X) := by
  have h : 0 ≤ CFC.abs (dilation X) + dilation X := by
    rw [CFC.abs_add_self _ (dilation_hermitian X)]
    exact nsmul_nonneg (CFC.posPart_nonneg _) 2
  rw [abs_dilation, dilation, Matrix.fromBlocks_add] at h
  simpa only [add_zero, zero_add] using h

/-- The polar trace inequality in actual matrices. Positivity is required only
of the score; the complex matrix test is arbitrary. -/
theorem trace_polar (Ω X : Matrix I I ℂ) (hΩ : 0 ≤ Ω) :
    ‖(Ω * X).trace‖ ^ 2 ≤
      Third.rt (Ω * CFC.abs X) * Third.rt (Ω * CFC.abs Xᴴ) := by
  let S := CFC.sqrt Ω
  have hs : S.IsHermitian := (CFC.sqrt_nonneg Ω).posSemidef.isHermitian
  have hss : S * S = Ω := CFC.sqrt_mul_sqrt_self Ω hΩ
  let K := Matrix.fromBlocks S (0 : Matrix I I ℂ) 0 S
  have h := ((abs_block_nonneg X).posSemidef.mul_mul_conjTranspose_same K).nonneg
  have hblocks :
      0 ≤ Matrix.fromBlocks (S * CFC.abs Xᴴ * S) (S * X * S)
        (S * X * S)ᴴ (S * CFC.abs X * S) := by
    dsimp only [K] at h
    rw [Matrix.fromBlocks_conjTranspose, hs.eq, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
    simpa only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
      Matrix.conjTranspose_mul, hs.eq, Matrix.mul_assoc] using h
  have hc := Third.block_cauchy hblocks (1 : Matrix I I ℂ)
  simp only [Matrix.conjTranspose_one, Matrix.mul_one] at hc
  have tr (A : Matrix I I ℂ) : (S * A * S).trace = (Ω * A).trace := by
    rw [Matrix.trace_mul_cycle, hss]
  rw [tr, Third.rt, tr, Third.rt, tr] at hc
  simpa only [Third.rt, mul_comm] using hc

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Matrix absolute values factor over distinct local laboratories. -/
theorem abs_kronecker (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    CFC.abs (X ⊗ₖ Y) = CFC.abs X ⊗ₖ CFC.abs Y := by
  change CFC.sqrt ((X ⊗ₖ Y)ᴴ * (X ⊗ₖ Y)) = _
  apply CFC.sqrt_unique _
    (((CFC.abs_nonneg X).posSemidef.kronecker (CFC.abs_nonneg Y).posSemidef).nonneg)
  rw [← Matrix.mul_kronecker_mul, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]
  simp only [CFC.abs_mul_abs, Matrix.star_eq_conjTranspose]

omit [DecidableEq I] [DecidableEq J] in
/-- The local Hilbert--Schmidt normalization is exactly multiplicative. -/
theorem hsSq_kronecker (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    hsSq (X ⊗ₖ Y) = hsSq X * hsSq Y := by
  have hx := (Complex.nonneg_iff.mp
    (Matrix.posSemidef_self_mul_conjTranspose X).trace_nonneg).2.symm
  simp only [hsSq, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Third.rt, Matrix.trace_kronecker, Complex.mul_re, hx, zero_mul, sub_zero]

/-- The polar bound explicitly retains the two local positive replacements. -/
theorem trace_polar_kronecker (Ω : Matrix (I × J) (I × J) ℂ)
    (hΩ : 0 ≤ Ω) (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    ‖(Ω * (X ⊗ₖ Y)).trace‖ ^ 2 ≤
      Third.rt (Ω * (CFC.abs X ⊗ₖ CFC.abs Y)) *
        Third.rt (Ω * (CFC.abs Xᴴ ⊗ₖ CFC.abs Yᴴ)) := by
  simpa only [abs_kronecker, Matrix.conjTranspose_kronecker] using
    trace_polar Ω (X ⊗ₖ Y) hΩ

private theorem rt_mul_nonneg {A B : Matrix I I ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ Third.rt (A * B) := by
  simpa only [Matrix.mul_zero, Third.rt, Matrix.trace_zero, Complex.zero_re] using
    Third.tr_mono hA hB

/-- For two laboratories, any nonnegative bound valid for normalized positive
local matrices is valid for arbitrary normalized complex local matrices.
The converse is included, so this is an equality of upper-bound predicates,
not an extra assumed polar-decomposition or norm-comparison hypothesis. -/
theorem positive_product_bound_iff (Ω : Matrix (I × J) (I × J) ℂ)
    (hΩ : 0 ≤ Ω) (c : ℝ) (hc : 0 ≤ c) :
    (∀ (A : Matrix I I ℂ) (B : Matrix J J ℂ), 0 ≤ A → 0 ≤ B →
      hsSq A = 1 → hsSq B = 1 → Third.rt (Ω * (A ⊗ₖ B)) ≤ c) ↔
    (∀ (X : Matrix I I ℂ) (Y : Matrix J J ℂ), hsSq X = 1 → hsSq Y = 1 →
      ‖(Ω * (X ⊗ₖ Y)).trace‖ ≤ c) := by
  constructor
  · intro h X Y hX hY
    have hp := trace_polar_kronecker Ω hΩ X Y
    have ha := h (CFC.abs X) (CFC.abs Y) (CFC.abs_nonneg X) (CFC.abs_nonneg Y)
      ((hsSq_abs X).trans hX) ((hsSq_abs Y).trans hY)
    have hb := h (CFC.abs Xᴴ) (CFC.abs Yᴴ) (CFC.abs_nonneg Xᴴ)
      (CFC.abs_nonneg Yᴴ) ((hsSq_abs_adjoint X).trans hX)
      ((hsSq_abs_adjoint Y).trans hY)
    have hb0 := rt_mul_nonneg hΩ
      (((CFC.abs_nonneg Xᴴ).posSemidef.kronecker (CFC.abs_nonneg Yᴴ).posSemidef).nonneg)
    have hp' := hp.trans (mul_le_mul ha hb hb0 hc)
    nlinarith [norm_nonneg ((Ω * (X ⊗ₖ Y)).trace)]
  · intro h A B _ _ hA hB
    exact (Complex.re_le_norm _).trans (h A B hA hB)

section FiniteFamilies

variable {L : Type} [Fintype L] [DecidableEq L] {H : L → Type} [∀ l, Fintype (H l)]

/-- A local matrix tensor with arbitrarily many, possibly unequal laboratories.
Rows and columns are the actual tuples of local basis labels. -/
def productMatrix (X : ∀ l, Matrix (H l) (H l) ℂ) :
    Matrix (∀ l, H l) (∀ l, H l) ℂ := fun a b => ∏ l, X l (a l) (b l)

omit [DecidableEq L] [∀ l, Fintype (H l)] in
theorem productMatrix_adjoint (X : ∀ l, Matrix (H l) (H l) ℂ) :
    (productMatrix X)ᴴ = productMatrix (fun l => (X l)ᴴ) := by
  ext a b
  simp only [productMatrix, Matrix.conjTranspose_apply, Complex.star_def, map_prod]

theorem productMatrix_mul (X Y : ∀ l, Matrix (H l) (H l) ℂ) :
    productMatrix X * productMatrix Y = productMatrix (fun l => X l * Y l) := by
  classical
  ext a b
  simp only [productMatrix, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun l j => X l (a l) j * Y l j (b l))).symm

theorem productMatrix_trace (X : ∀ l, Matrix (H l) (H l) ℂ) :
    (productMatrix X).trace = ∏ l, (X l).trace := by
  classical
  simpa only [productMatrix, Matrix.trace, Matrix.diag] using
    (Fintype.prod_sum (fun l j => X l j j)).symm

omit [DecidableEq L] [∀ l, Fintype (H l)] in
theorem productMatrix_smul (c : L → ℂ) (X : ∀ l, Matrix (H l) (H l) ℂ) :
    productMatrix (fun l => c l • X l) = (∏ l, c l) • productMatrix X := by
  ext a b
  simp only [productMatrix, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

variable [∀ l, DecidableEq (H l)]

/-- Positivity of every local factor gives positivity of the actual tensor. -/
theorem productMatrix_nonneg (X : ∀ l, Matrix (H l) (H l) ℂ)
    (hX : ∀ l, 0 ≤ X l) : 0 ≤ productMatrix X := by
  let S := productMatrix (fun l => CFC.sqrt (X l))
  have h := (Matrix.posSemidef_self_mul_conjTranspose S).nonneg
  have he : S * Sᴴ = productMatrix X := by
    dsimp only [S]
    rw [productMatrix_adjoint, productMatrix_mul]
    congr 1
    funext l
    rw [(CFC.sqrt_nonneg (X l)).posSemidef.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ (hX l)]
  exact he ▸ h

/-- Absolute values factor over any finite number of complex laboratories. -/
theorem abs_productMatrix (X : ∀ l, Matrix (H l) (H l) ℂ) :
    CFC.abs (productMatrix X) = productMatrix (fun l => CFC.abs (X l)) := by
  change CFC.sqrt ((productMatrix X)ᴴ * productMatrix X) = _
  apply CFC.sqrt_unique _ (productMatrix_nonneg _ (fun l => CFC.abs_nonneg (X l)))
  rw [productMatrix_adjoint, productMatrix_mul, productMatrix_mul]
  congr 1
  funext l
  simpa only [Matrix.star_eq_conjTranspose] using CFC.abs_mul_abs (X l)

omit [∀ l, DecidableEq (H l)] in
/-- Exact Hilbert--Schmidt normalization for the full dependent local product. -/
theorem hsSq_productMatrix (X : ∀ l, Matrix (H l) (H l) ℂ) :
    hsSq (productMatrix X) = ∏ l, hsSq (X l) := by
  rw [hsSq, productMatrix_adjoint, productMatrix_mul, Third.rt, productMatrix_trace]
  have hreal (l : L) : (X l * (X l)ᴴ).trace = (hsSq (X l) : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp
        (Matrix.posSemidef_self_mul_conjTranspose (X l)).trace_nonneg).2.symm
  simp_rw [hreal]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

/-- The polar bound with the actual arbitrary multipartite local tensor. -/
theorem trace_polar_productMatrix (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hΩ : 0 ≤ Ω) (X : ∀ l, Matrix (H l) (H l) ℂ) :
    ‖(Ω * productMatrix X).trace‖ ^ 2 ≤
      Third.rt (Ω * productMatrix (fun l => CFC.abs (X l))) *
        Third.rt (Ω * productMatrix (fun l => CFC.abs (X l)ᴴ)) := by
  simpa only [abs_productMatrix, productMatrix_adjoint] using
    trace_polar Ω (productMatrix X) hΩ

/-- The complete positive-restriction interface for any finite number of
finite complex laboratories. Each laboratory may have its own alphabet.
No symmetry, real-input restriction, or product assumption inside a local
matrix is imposed. -/
theorem positive_local_bound_iff (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hΩ : 0 ≤ Ω) (c : ℝ) (hc : 0 ≤ c) :
    (∀ A : ∀ l, Matrix (H l) (H l) ℂ, (∀ l, 0 ≤ A l) →
      (∀ l, hsSq (A l) = 1) → Third.rt (Ω * productMatrix A) ≤ c) ↔
    (∀ X : ∀ l, Matrix (H l) (H l) ℂ, (∀ l, hsSq (X l) = 1) →
      ‖(Ω * productMatrix X).trace‖ ≤ c) := by
  constructor
  · intro h X hX
    have hp := trace_polar_productMatrix Ω hΩ X
    have ha := h (fun l => CFC.abs (X l)) (fun l => CFC.abs_nonneg (X l))
      (fun l => (hsSq_abs (X l)).trans (hX l))
    have hb := h (fun l => CFC.abs (X l)ᴴ) (fun l => CFC.abs_nonneg (X l)ᴴ)
      (fun l => (hsSq_abs_adjoint (X l)).trans (hX l))
    have hb0 := rt_mul_nonneg hΩ
      (productMatrix_nonneg _ (fun l => CFC.abs_nonneg (X l)ᴴ))
    have hp' := hp.trans (mul_le_mul ha hb hb0 hc)
    nlinarith [norm_nonneg ((Ω * productMatrix X).trace)]
  · intro h A _ hA
    exact (Complex.re_le_norm _).trans (h A hA)

/-- The arbitrary-complex contraction bound needed after the cross-block
contraction. Local matrices can be unnormalized, singular, or zero. The only
optimization premise is a bound for positive normalized local tests. -/
theorem unnormalized_local_bound (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hΩ : 0 ≤ Ω) (c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ A : ∀ l, Matrix (H l) (H l) ℂ, (∀ l, 0 ≤ A l) →
      (∀ l, hsSq (A l) = 1) → Third.rt (Ω * productMatrix A) ≤ c)
    (X : ∀ l, Matrix (H l) (H l) ℂ) :
    ‖(Ω * productMatrix X).trace‖ ≤ c * ∏ l, Real.sqrt (hsSq (X l)) := by
  classical
  by_cases hz : ∃ l, hsSq (X l) = 0
  · obtain ⟨l, hl⟩ := hz
    have hx : X l = 0 := (hsSq_eq_zero_iff (X l)).mp hl
    have hp : productMatrix X = 0 := by
      ext a b
      apply Finset.prod_eq_zero (Finset.mem_univ l)
      simp only [hx, Matrix.zero_apply]
    rw [hp, Matrix.mul_zero, Matrix.trace_zero, norm_zero]
    exact mul_nonneg hc (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  · have hspos (l : L) : 0 < hsSq (X l) := by
      exact lt_of_le_of_ne (hsSq_nonneg _) (fun he => hz ⟨l, he.symm⟩)
    let r : L → ℝ := fun l => Real.sqrt (hsSq (X l))
    have hr (l : L) : 0 < r l := Real.sqrt_pos.mpr (hspos l)
    let Y : ∀ l, Matrix (H l) (H l) ℂ := fun l => ((r l)⁻¹ : ℂ) • X l
    have hY (l : L) : hsSq (Y l) = 1 := by
      dsimp only [Y]
      rw [hsSq_smul, norm_inv, Complex.norm_of_nonneg (hr l).le, inv_pow]
      change (Real.sqrt (hsSq (X l)) ^ 2)⁻¹ * hsSq (X l) = 1
      rw [Real.sq_sqrt (hsSq_nonneg _), inv_mul_cancel₀ (ne_of_gt (hspos l))]
    have hy := (positive_local_bound_iff Ω hΩ c hc).mp hbound Y hY
    have hrprod : 0 ≤ ∏ l, r l := Finset.prod_nonneg fun l _ => (hr l).le
    have hrec : productMatrix X = ((∏ l, r l : ℝ) : ℂ) • productMatrix Y := by
      rw [Complex.ofReal_prod, ← productMatrix_smul]
      congr 1
      funext l
      dsimp only [Y]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hr l))),
        one_smul]
    rw [hrec, Matrix.mul_smul, Matrix.trace_smul, norm_smul,
      Complex.norm_of_nonneg hrprod]
    simpa only [r, mul_comm] using mul_le_mul_of_nonneg_left hy hrprod

omit [∀ l, DecidableEq (H l)] in
/-- A finite global bound for normalized local scores; no positivity is needed. -/
theorem normalized_trace_bound (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (X : ∀ l, Matrix (H l) (H l) ℂ) (hX : ∀ l, hsSq (X l) = 1) :
    ‖(Ω * productMatrix X).trace‖ ≤ Real.sqrt (hsSq Ω) := by
  have h := Third.trace_cauchy Ω (productMatrix X)ᴴ
  change ‖(Ω * (productMatrix X)ᴴᴴ).trace‖ ^ 2 ≤ hsSq Ω * hsSq (productMatrix X)ᴴ at h
  rw [Matrix.conjTranspose_conjTranspose, hsSq_adjoint, hsSq_productMatrix] at h
  simp only [hX, Finset.prod_const_one, mul_one] at h
  nlinarith [norm_nonneg ((Ω * productMatrix X).trace), Real.sqrt_nonneg (hsSq Ω),
    Real.sq_sqrt (hsSq_nonneg Ω)]

/-- The literal values of positive normalized local matrix tests. -/
def positiveLocalScores (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) : Set ℝ :=
  {r | ∃ A : ∀ l, Matrix (H l) (H l) ℂ, (∀ l, 0 ≤ A l) ∧
    (∀ l, hsSq (A l) = 1) ∧ Third.rt (Ω * productMatrix A) = r}

/-- The literal absolute values of arbitrary complex normalized local tests. -/
def complexLocalScores (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) : Set ℝ :=
  {r | ∃ X : ∀ l, Matrix (H l) (H l) ℂ, (∀ l, hsSq (X l) = 1) ∧
    ‖(Ω * productMatrix X).trace‖ = r}

omit [∀ l, DecidableEq (H l)] in
theorem positiveLocalScores_bddAbove (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    BddAbove (positiveLocalScores Ω) := by
  refine ⟨Real.sqrt (hsSq Ω), ?_⟩
  rintro r ⟨A, _, hA, rfl⟩
  exact (Complex.re_le_norm _).trans (normalized_trace_bound Ω A hA)

omit [∀ l, DecidableEq (H l)] in
theorem complexLocalScores_bddAbove (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    BddAbove (complexLocalScores Ω) := by
  refine ⟨Real.sqrt (hsSq Ω), ?_⟩
  rintro r ⟨X, hX, rfl⟩
  exact normalized_trace_bound Ω X hX

/-- The positive local Hilbert--Schmidt norm defined from actual matrix tests.
The inserted zero makes the degenerate zero-dimensional convention explicit.
For nonempty local alphabets it is removed by `positiveLocalNorm_eq_sSup`. -/
def positiveLocalNorm (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) : ℝ :=
  sSup (insert 0 (positiveLocalScores Ω))

/-- The complex injective Hilbert norm defined by its actual finite local tests.
This does not use mathlib's deprecated `injectiveSeminorm` definition. -/
def complexLocalNorm (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) : ℝ :=
  sSup (insert 0 (complexLocalScores Ω))

omit [∀ l, DecidableEq (H l)] in
theorem positiveLocalNorm_nonneg (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    0 ≤ positiveLocalNorm Ω :=
  le_csSup ((positiveLocalScores_bddAbove Ω).insert 0) (Set.mem_insert _ _)

omit [∀ l, DecidableEq (H l)] in
theorem complexLocalNorm_nonneg (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    0 ≤ complexLocalNorm Ω :=
  le_csSup ((complexLocalScores_bddAbove Ω).insert 0) (Set.mem_insert _ _)

omit [∀ l, DecidableEq (H l)] in
theorem positiveLocalNorm_bound (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (A : ∀ l, Matrix (H l) (H l) ℂ) (hA : ∀ l, 0 ≤ A l)
    (hunit : ∀ l, hsSq (A l) = 1) :
    Third.rt (Ω * productMatrix A) ≤ positiveLocalNorm Ω :=
  le_csSup ((positiveLocalScores_bddAbove Ω).insert 0) (Or.inr ⟨A, hA, hunit, rfl⟩)

omit [∀ l, DecidableEq (H l)] in
theorem complexLocalNorm_bound (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (X : ∀ l, Matrix (H l) (H l) ℂ) (hunit : ∀ l, hsSq (X l) = 1) :
    ‖(Ω * productMatrix X).trace‖ ≤ complexLocalNorm Ω :=
  le_csSup ((complexLocalScores_bddAbove Ω).insert 0) (Or.inr ⟨X, hunit, rfl⟩)

/-- Equality of the actual positive and unrestricted complex local suprema. -/
theorem positiveLocalNorm_eq_complexLocalNorm
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω) :
    positiveLocalNorm Ω = complexLocalNorm Ω := by
  apply le_antisymm
  · apply csSup_le (Set.insert_nonempty _ _)
    rintro r (rfl | ⟨A, _, hA, rfl⟩)
    · exact complexLocalNorm_nonneg Ω
    · exact (Complex.re_le_norm _).trans (complexLocalNorm_bound Ω A hA)
  · have hb := (positive_local_bound_iff Ω hΩ (positiveLocalNorm Ω)
      (positiveLocalNorm_nonneg Ω)).mp (positiveLocalNorm_bound Ω)
    apply csSup_le (Set.insert_nonempty _ _)
    rintro r (rfl | ⟨X, hX, rfl⟩)
    · exact positiveLocalNorm_nonneg Ω
    · exact hb X hX

/-- The residual contraction estimate with the norm itself, with no supplied
optimization bound. This is the complex-input estimate used in the paper. -/
theorem trace_productMatrix_le (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hΩ : 0 ≤ Ω) (X : ∀ l, Matrix (H l) (H l) ℂ) :
    ‖(Ω * productMatrix X).trace‖ ≤
      positiveLocalNorm Ω * ∏ l, Real.sqrt (hsSq (X l)) :=
  unnormalized_local_bound Ω hΩ (positiveLocalNorm Ω) (positiveLocalNorm_nonneg Ω)
    (positiveLocalNorm_bound Ω) X

/-- With nonempty local alphabets the positive normalized test set is nonempty. -/
theorem positiveLocalScores_nonempty [∀ l, Nonempty (H l)]
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) : (positiveLocalScores Ω).Nonempty := by
  classical
  let e : ∀ l, H l := fun l => Classical.choice inferInstance
  let A : ∀ l, Matrix (H l) (H l) ℂ := fun l => Matrix.single (e l) (e l) 1
  have ha (l : L) : 0 ≤ A l := by
    have h := (Matrix.posSemidef_self_mul_conjTranspose (A l)).nonneg
    simpa only [A, Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same,
      mul_one] using h
  have hn (l : L) : hsSq (A l) = 1 := by
    simp only [A, hsSq, Third.rt, Matrix.conjTranspose_single, star_one,
      Matrix.single_mul_single_same, mul_one, Matrix.trace_single_eq_same, Complex.one_re]
  exact ⟨_, A, ha, hn, rfl⟩

/-- In the manuscript's nonzero-dimensional setting, inserting zero changes
nothing: the norm is the supremum of exactly the stated positive test values. -/
theorem positiveLocalNorm_eq_sSup [∀ l, Nonempty (H l)]
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω) :
    positiveLocalNorm Ω = sSup (positiveLocalScores Ω) := by
  obtain ⟨r, hr⟩ := positiveLocalScores_nonempty Ω
  have hr0 : 0 ≤ r := by
    obtain ⟨A, hA, _, rfl⟩ := hr
    exact rt_mul_nonneg hΩ (productMatrix_nonneg A hA)
  have hsup0 : 0 ≤ sSup (positiveLocalScores Ω) :=
    hr0.trans (le_csSup (positiveLocalScores_bddAbove Ω) hr)
  exact (csSup_insert (positiveLocalScores_bddAbove Ω)
    (positiveLocalScores_nonempty Ω)).trans (sup_of_le_right hsup0)

end FiniteFamilies

#print axioms hsSq_abs
#print axioms hsSq_abs_adjoint
#print axioms abs_dilation
#print axioms abs_block_nonneg
#print axioms trace_polar
#print axioms abs_kronecker
#print axioms hsSq_kronecker
#print axioms trace_polar_kronecker
#print axioms positive_product_bound_iff
#print axioms productMatrix_mul
#print axioms productMatrix_nonneg
#print axioms abs_productMatrix
#print axioms hsSq_productMatrix
#print axioms trace_polar_productMatrix
#print axioms positive_local_bound_iff
#print axioms unnormalized_local_bound
#print axioms positiveLocalNorm_eq_complexLocalNorm
#print axioms trace_productMatrix_le
#print axioms positiveLocalNorm_eq_sSup

end Extensions.RepetitionPolar
