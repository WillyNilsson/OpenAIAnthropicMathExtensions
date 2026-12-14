import Extensions.RepetitionGram
import Extensions.RepetitionPolar
import Extensions.RepetitionContraction
import Extensions.RepetitionCovariance
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-!
# Actual marginal contractions and trace-norm perturbations

An arbitrary array `Y : Matrix P Q ℂ` is the coefficient array of a
bipartite vector. Its reduced matrix on `P` is `Y * Yᴴ`. Contracting the
`P` coordinate against a vector `j` has squared Euclidean norm exactly
equal to the expectation of the rank-one operator `|j⟩⟨j|` in this
reduced matrix. The final bound propagates an actual trace-norm error
in the reduced matrix into this squared contraction norm.

These are finite matrix identities and inequalities. No selection lemma,
universal covariance, or all-copy tensor theorem is assumed or proved.
-/

noncomputable section

namespace Extensions.RepetitionMarginal

open Matrix
open RepetitionGram
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker

variable {P Q : Type} [Fintype P] [Fintype Q]

/-- The actual reduced matrix of the vector with coefficient array `Y`. -/
def marginal (Y : Matrix P Q ℂ) : Matrix P P ℂ := Y * Yᴴ

/-- The actual rank-one positive matrix associated to a complex vector. -/
def rankOne (j : P → ℂ) : Matrix P P ℂ := Matrix.vecMulVec j (star j)

/-- Contraction of one side of a bipartite coefficient array. -/
def contract (Y : Matrix P Q ℂ) (j : P → ℂ) : Q → ℂ :=
  fun q => ∑ p, conj (j p) * Y p q

theorem marginal_nonneg (Y : Matrix P Q ℂ) : 0 ≤ marginal Y :=
  (Matrix.posSemidef_self_mul_conjTranspose Y).nonneg

theorem rankOne_nonneg (j : P → ℂ) : 0 ≤ rankOne j :=
  (Matrix.posSemidef_vecMulVec_self_star j).nonneg

omit [Fintype P] in
/-- Entrywise partial trace of the actual pure-vector rank-one matrix. -/
theorem marginal_partial_trace (Y : Matrix P Q ℂ) (p p' : P) :
    marginal Y p p' =
      ∑ q, rankOne (fun z : P × Q => Y z.1 z.2) (p, q) (p', q) := by
  simp only [marginal, Matrix.mul_apply, Matrix.conjTranspose_apply,
    rankOne, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def]

/-- The marginal trace is the squared norm of the original bipartite vector. -/
theorem marginal_trace (Y : Matrix P Q ℂ) :
    Third.rt (marginal Y) = vecSq (fun z : P × Q => Y z.1 z.2) :=
  Third.rt_sq Y

theorem trace_rankOne_mul (j : P → ℂ) (M : Matrix P P ℂ) :
    Third.rt (rankOne j * M) = qform M j := by
  unfold Third.rt rankOne qform
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm]

omit [Fintype Q] in
theorem contract_eq_star_adjoint_mulVec (Y : Matrix P Q ℂ) (j : P → ℂ) :
    contract Y j = star (Yᴴ *ᵥ j) := by
  ext q
  simp only [contract, Pi.star_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Complex.star_def, map_sum, map_mul,
    Complex.conj_conj, mul_comm]

/-- This is the norm identity used for the off-diagonal local contraction.
It uses the actual reduced matrix, rather than a supplied scalar premise. -/
theorem contract_sq_eq_marginal (Y : Matrix P Q ℂ) (j : P → ℂ) :
    vecSq (contract Y j) = qform (marginal Y) j := by
  rw [contract_eq_star_adjoint_mulVec]
  have h := qform_adjoint_mul Yᴴ j
  rw [Matrix.conjTranspose_conjTranspose] at h
  rw [marginal, h]
  simp only [vecSq, Pi.star_apply, Complex.star_def, Complex.norm_conj]

/-- Rank-one trace form of the same contraction identity. -/
theorem contract_sq_eq_rankOne_trace (Y : Matrix P Q ℂ) (j : P → ℂ) :
    vecSq (contract Y j) = Third.rt (rankOne j * marginal Y) := by
  rw [trace_rankOne_mul, contract_sq_eq_marginal]

section Perturbation

variable [DecidableEq P]

omit [DecidableEq P] in
theorem qform_add (A B : Matrix P P ℂ) (j : P → ℂ) :
    qform (A + B) j = qform A j + qform B j := by
  simp only [qform, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

omit [DecidableEq P] in
theorem qform_sub (A B : Matrix P P ℂ) (j : P → ℂ) :
    qform (A - B) j = qform A j - qform B j := by
  simp only [qform, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

omit [DecidableEq P] in
/-- Loewner order preserves the expectation in every actual complex vector. -/
theorem qform_mono {A B : Matrix P P ℂ} (h : A ≤ B) (j : P → ℂ) :
    qform A j ≤ qform B j := by
  have hq := qform_nonneg (B - A) (sub_nonneg.mpr h) j
  rw [qform_sub] at hq
  exact sub_nonneg.mp hq

/-- A positive matrix expectation is bounded by its trace times the vector's
squared norm. The proof constructs its actual positive square root. -/
theorem qform_le_trace (A : Matrix P P ℂ) (hA : 0 ≤ A) (j : P → ℂ) :
    qform A j ≤ Third.rt A * vecSq j := by
  let S := CFC.sqrt A
  have hS : S.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA
  have h := apply_le_hilbertSchmidt S j
  rw [← qform_adjoint_mul S j, hS.eq, hSS] at h
  exact h

/-- The trace norm here is explicitly `Tr(sqrt(E†E))`, with real trace. -/
def traceNorm (E : Matrix P P ℂ) : ℝ := Third.rt (CFC.abs E)

theorem traceNorm_nonneg (E : Matrix P P ℂ) : 0 ≤ traceNorm E :=
  Third.tr_nonneg (CFC.abs_nonneg E)

/-- Hermitian errors obey the actual trace-norm/rank-one duality bound. -/
theorem abs_qform_le_traceNorm (E : Matrix P P ℂ) (hE : E.IsHermitian)
    (j : P → ℂ) : |qform E j| ≤ traceNorm E * vecSq j := by
  have hminus : 0 ≤ CFC.abs E - E := by
    rw [CFC.abs_sub_self E hE]
    exact nsmul_nonneg (CFC.negPart_nonneg E) 2
  have hplus : 0 ≤ CFC.abs E + E := by
    rw [CFC.abs_add_self E hE]
    exact nsmul_nonneg (CFC.posPart_nonneg E) 2
  have hu := qform_mono (sub_nonneg.mp hminus) j
  have hl := qform_nonneg _ hplus j
  rw [qform_add] at hl
  have hab : |qform E j| ≤ qform (CFC.abs E) j := by
    apply abs_le.mpr
    constructor <;> linarith
  exact hab.trans (qform_le_trace _ (CFC.abs_nonneg E) j)

/-- A trace-norm error of `η` in the actual marginal contributes at most
`η * ‖j‖₂²` to the squared contraction norm. No vector normalization is
assumed, so the scale of the selected contraction is preserved explicitly. -/
theorem contract_sq_le_of_traceNorm_le (Y : Matrix P Q ℂ)
    (R : Matrix P P ℂ) (hR : R.IsHermitian) (j : P → ℂ) (η : ℝ)
    (hη : traceNorm (marginal Y - R) ≤ η) :
    vecSq (contract Y j) ≤ qform R j + η * vecSq j := by
  have hE : (marginal Y - R).IsHermitian :=
    (marginal_nonneg Y).posSemidef.isHermitian.sub hR
  have he := abs_qform_le_traceNorm (marginal Y - R) hE j
  have hm := mul_le_mul_of_nonneg_right hη (vecSq_nonneg j)
  have ha := le_abs_self (qform (marginal Y - R) j)
  rw [qform_sub] at he ha
  rw [contract_sq_eq_marginal]
  linarith

/-- A dominating reference covariance can be substituted before applying
the trace-norm error estimate. Both matrices and the marginal are actual. -/
theorem contract_sq_le_of_marginal_approximation (Y : Matrix P Q ℂ)
    (R B : Matrix P P ℂ) (hR : R.IsHermitian) (hRB : R ≤ B)
    (j : P → ℂ) (η : ℝ) (hη : traceNorm (marginal Y - R) ≤ η) :
    vecSq (contract Y j) ≤ qform B j + η * vecSq j := by
  have h := contract_sq_le_of_traceNorm_le Y R hR j η hη
  have hm := qform_mono hRB j
  linarith

end Perturbation

section SelectedCoordinates

variable {I K : Type}

/-- The permutation taking the selected row-first/column-second coordinates
and their complement back to the original row/column pair. -/
def crossEquiv :
    ((I × I) × ((I × K) × (I × K))) ≃ ((I × I × K) × (I × I × K)) where
  toFun z := ((z.1.1, z.2.1.1, z.2.1.2), (z.2.2.1, z.1.2, z.2.2.2))
  invFun z := ((z.1.1, z.2.2.1), ((z.1.2.1, z.1.2.2), (z.2.1, z.2.2.2)))
  left_inv := by rintro ⟨⟨a, b'⟩, ⟨⟨b, u⟩, ⟨a', u'⟩⟩⟩; rfl
  right_inv := by rintro ⟨⟨a, b, u⟩, ⟨a', b', u'⟩⟩; rfl

/-- The coefficient array of `vec(X)`, with row-first and column-second
coordinates selected. No transpose of the physical score is involved. -/
def crossView (X : Matrix (I × I × K) (I × I × K) ℂ) :
    Matrix (I × I) ((I × K) × (I × K)) ℂ :=
  fun s t => X (s.1, t.1.1, t.1.2) (t.2.1, s.2, t.2.2)

/-- The vector whose conjugate coefficients contract against `J b' a`.
For real symmetric `J` this is its ordinary vectorization. -/
def weightVector (J : Matrix I I ℂ) : I × I → ℂ :=
  fun p => conj (J p.2 p.1)

/-- Selected row and column coordinates from the same block. -/
def diagonalView (X : Matrix (I × I × K) (I × I × K) ℂ) :
    Matrix (I × I) ((I × K) × (I × K)) ℂ :=
  fun s t => X (s.1, t.1.1, t.1.2) (s.2, t.2.1, t.2.2)

/-- Index permutation for the same-block partial contraction. -/
def diagonalEquiv :
    ((I × I) × ((I × K) × (I × K))) ≃ ((I × I × K) × (I × I × K)) where
  toFun z := ((z.1.1, z.2.1.1, z.2.1.2), (z.1.2, z.2.2.1, z.2.2.2))
  invFun z := ((z.1.1, z.2.1), ((z.1.2.1, z.1.2.2), (z.2.2.1, z.2.2.2)))
  left_inv := by rintro ⟨⟨a, a'⟩, ⟨⟨b, u⟩, ⟨b', u'⟩⟩⟩; rfl
  right_inv := by rintro ⟨⟨a, b, u⟩, ⟨a', b', u'⟩⟩; rfl

variable [Fintype I] [Fintype K]

/-- The selected-coordinate marginal has exactly the original squared
Hilbert--Schmidt normalization. -/
theorem cross_marginal_trace (X : Matrix (I × I × K) (I × I × K) ℂ) :
    Third.rt (marginal (crossView X)) = RepetitionPolar.hsSq X := by
  rw [marginal_trace, RepetitionPolar.hsSq_eq_sum]
  change (∑ z, ‖X (crossEquiv z).1 (crossEquiv z).2‖ ^ 2) = _
  exact Equiv.sum_comp crossEquiv (fun z => ‖X z.1 z.2‖ ^ 2)

/-- The selected weight retains the exact Hilbert--Schmidt norm of `J`. -/
theorem weightVector_sq (J : Matrix I I ℂ) :
    vecSq (weightVector J) = RepetitionPolar.hsSq J := by
  rw [RepetitionPolar.hsSq_eq_sum]
  simp only [vecSq, weightVector, Complex.norm_conj, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

omit [Fintype K] in
/-- The generic partial contraction is exactly the disjoint-block contraction
at the displayed original coordinates, including its conjugation convention. -/
theorem contract_crossView (X : Matrix (I × I × K) (I × I × K) ℂ)
    (J : Matrix I I ℂ) (p q : I × K) :
    contract (crossView X) (weightVector J) (p, q) =
      ∑ a : I, ∑ b' : I, J b' a * X (a, p.1, p.2) (q.1, b', q.2) := by
  simp only [contract, crossView, weightVector, Complex.conj_conj,
    Fintype.sum_prod_type]

/-- Squared Hilbert--Schmidt norm of the actual contracted local matrix. -/
theorem hsSq_disjoint_contract (J : Matrix I I ℂ)
    (X : Matrix (I × I × K) (I × I × K) ℂ) :
    RepetitionPolar.hsSq (RepetitionContraction.contract J X) =
      qform (marginal (crossView X)) (weightVector J) := by
  rw [← contract_sq_eq_marginal, RepetitionPolar.hsSq_eq_sum]
  unfold vecSq
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ _
  rw [contract_crossView]
  rfl

variable [DecidableEq I]

/-- The exact local estimate needed in the off-diagonal Gram term. The
reduced matrix belongs to the actual vectorized local optimizer. The
approximation error remains scaled by the actual squared norm of `J`. -/
theorem hsSq_disjoint_contract_le (J : Matrix I I ℂ)
    (X : Matrix (I × I × K) (I × I × K) ℂ)
    (R B : Matrix (I × I) (I × I) ℂ) (hR : R.IsHermitian) (hRB : R ≤ B)
    (η : ℝ) (hη : traceNorm (marginal (crossView X) - R) ≤ η) :
    RepetitionPolar.hsSq (RepetitionContraction.contract J X) ≤
      qform B (weightVector J) + η * RepetitionPolar.hsSq J := by
  have h := contract_sq_le_of_marginal_approximation
    (crossView X) R B hR hRB (weightVector J) η hη
  rw [contract_sq_eq_marginal, weightVector_sq] at h
  rw [hsSq_disjoint_contract]
  exact h

omit [DecidableEq I] in
theorem qform_real_smul (c : ℝ) (A : Matrix I I ℂ) (j : I → ℂ) :
    qform (c • A) j = c * qform A j := by
  simp only [qform, Matrix.smul_mulVec, dotProduct_smul,
    Complex.smul_re, smul_eq_mul]

/-- Covariance specialization of the preceding actual-matrix estimate.
The covariance domination and its rank-one normalization are explicit
hypotheses; this theorem does not construct the universal covariance. -/
theorem hsSq_disjoint_contract_covariance (J D : Matrix I I ℂ)
    (X : Matrix (I × I × K) (I × I × K) ℂ)
    (R : Matrix (I × I) (I × I) ℂ) (hR : R.IsHermitian)
    (C η : ℝ) (hRB : R ≤ (C ^ 2) • (D ⊗ₖ D))
    (hD : qform (D ⊗ₖ D) (weightVector J) = 1)
    (hη : traceNorm (marginal (crossView X) - R) ≤ η) :
    RepetitionPolar.hsSq (RepetitionContraction.contract J X) ≤
      C ^ 2 + η * RepetitionPolar.hsSq J := by
  have h := hsSq_disjoint_contract_le J X R ((C ^ 2) • (D ⊗ₖ D)) hR hRB η hη
  rwa [qform_real_smul, hD, mul_one] at h

omit [Fintype I] [DecidableEq I] in
/-- Symmetric Hermitian weights have exactly the real vectorization
convention used in the manuscript. -/
theorem weightVector_eq_vec (J : Matrix I I ℂ)
    (hJ : J.IsHermitian) (hJt : Jᵀ = J) : weightVector J = J.vec := by
  ext ⟨a, b⟩
  change conj (J b a) = J b a
  have h₁ : conj (J b a) = J a b := congrArg (fun M => M a b) hJ.eq
  have h₂ : J a b = J b a := congrArg (fun M => M b a) hJt
  exact h₁.trans h₂

/-- Full inverse-square-root specialization. The actual covariance supplies
the weight, its symmetry, whitening equation and rank-one normalization.
Only the selected-marginal approximation and covariance domination remain
as the genuine inputs from the separate selection/covariance construction. -/
theorem hsSq_disjoint_contract_inverseSqrt (D : Matrix I I ℂ)
    (hD : D.PosDef) (hDt : Dᵀ = D) (htrace : D.trace = 1)
    (X : Matrix (I × I × K) (I × I × K) ℂ)
    (R : Matrix (I × I) (I × I) ℂ) (hR : R.IsHermitian)
    (C η : ℝ) (hRB : R ≤ (C ^ 2) • (D ⊗ₖ D))
    (hη : traceNorm (marginal (crossView X) - R) ≤ η) :
    RepetitionPolar.hsSq
        (RepetitionContraction.contract (RepetitionCovariance.inverseSqrt D) X) ≤
      C ^ 2 + η * RepetitionPolar.hsSq (RepetitionCovariance.inverseSqrt D) := by
  apply hsSq_disjoint_contract_covariance _ D X R hR C η hRB _ hη
  rw [weightVector_eq_vec _ (RepetitionCovariance.inverseSqrt_hermitian D)
    (RepetitionCovariance.inverseSqrt_symmetric D hD hDt)]
  exact RepetitionCovariance.inverseSqrt_density_normalization D hD hDt htrace

/-- Finite-mixture form of the local off-diagonal estimate. The two-factor
covariance domination is derived from the one-block domination of every
mixture member, rather than being supplied as a separate inequality. -/
theorem hsSq_disjoint_contract_mixture {F : Type} [Fintype F]
    (D : Matrix I I ℂ) (hD : D.PosDef) (hDt : Dᵀ = D) (htrace : D.trace = 1)
    (X : Matrix (I × I × K) (I × I × K) ℂ)
    (p : F → ℝ) (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1)
    (A B : F → Matrix I I ℂ) (hA : ∀ s, 0 ≤ A s) (hB : ∀ s, 0 ≤ B s)
    (C η : ℝ) (hC : 0 ≤ C)
    (hAD : ∀ s, A s ≤ C • D) (hBD : ∀ s, B s ≤ C • D)
    (hη : traceNorm
      (marginal (crossView X) - ∑ s, p s • (A s ⊗ₖ B s)) ≤ η) :
    RepetitionPolar.hsSq
        (RepetitionContraction.contract (RepetitionCovariance.inverseSqrt D) X) ≤
      C ^ 2 + η * RepetitionPolar.hsSq (RepetitionCovariance.inverseSqrt D) := by
  have hR : 0 ≤ ∑ s, p s • (A s ⊗ₖ B s) := by
    apply Finset.sum_nonneg
    intro s _
    exact (((hA s).posSemidef.kronecker (hB s).posSemidef).smul (hp s)).nonneg
  have hdom := RepetitionCovariance.mixture_domination p hp hsum D A B C
    hD.posSemidef.nonneg hA hC hAD hBD
  exact hsSq_disjoint_contract_inverseSqrt D hD hDt htrace X _
    hR.posSemidef.isHermitian C η hdom hη

/-- The diagonal local contraction obeys the exact Hilbert--Schmidt
Cauchy--Schwarz bound. No symmetry or positivity of either matrix is needed. -/
theorem hsSq_diagonal_contract_le (J : Matrix I I ℂ)
    (X : Matrix (I × I × K) (I × I × K) ℂ) :
    RepetitionPolar.hsSq (RepetitionContraction.diagonalContract J X) ≤
      RepetitionPolar.hsSq J * RepetitionPolar.hsSq X := by
  have htrace : Third.rt (marginal (diagonalView X)) = RepetitionPolar.hsSq X := by
    rw [marginal_trace, RepetitionPolar.hsSq_eq_sum]
    change (∑ z, ‖X (diagonalEquiv z).1 (diagonalEquiv z).2‖ ^ 2) = _
    exact Equiv.sum_comp diagonalEquiv (fun z => ‖X z.1 z.2‖ ^ 2)
  have hsq : RepetitionPolar.hsSq (RepetitionContraction.diagonalContract J X) =
      qform (marginal (diagonalView X)) (weightVector J) := by
    rw [← contract_sq_eq_marginal, RepetitionPolar.hsSq_eq_sum]
    unfold vecSq
    apply Finset.sum_congr rfl
    rintro ⟨p, q⟩ _
    simp only [contract, diagonalView, weightVector, Complex.conj_conj,
      Fintype.sum_prod_type, RepetitionContraction.diagonalContract]
  have h := qform_le_trace (marginal (diagonalView X))
    (marginal_nonneg (diagonalView X)) (weightVector J)
  rw [htrace, weightVector_sq] at h
  rw [hsq]
  simpa only [mul_comm] using h

end SelectedCoordinates

#print axioms marginal_partial_trace
#print axioms contract_sq_eq_marginal
#print axioms contract_sq_eq_rankOne_trace
#print axioms abs_qform_le_traceNorm
#print axioms contract_sq_le_of_marginal_approximation
#print axioms hsSq_disjoint_contract
#print axioms hsSq_disjoint_contract_covariance
#print axioms hsSq_disjoint_contract_inverseSqrt
#print axioms hsSq_disjoint_contract_mixture
#print axioms hsSq_diagonal_contract_le

end Extensions.RepetitionMarginal
