import Extensions.Third

/-!
# Actual disjoint-block contractions for positive-operator repetition

Finite-dimensional matrix identities underlying `tn:cross` in
`notes/repetition.tex`. The block purification and complement purification
are arbitrary complex rectangular matrices. The insertion maps below put
an arbitrary input into the first or second block of the physical and
purifying registers. The remaining matrix is an actual partial contraction
of `X`, with no positivity assumption on that partial contraction.

These identities do not assert the tensor multiplicativity theorem: the
Ramsey selection, covariance, norm bounds and limiting arguments are
separate obligations.
-/

noncomputable section

namespace Extensions.RepetitionContraction

open Matrix Finset
open scoped Kronecker ComplexConjugate

variable {I R K Q : Type*}

/-- Physical indices for two disjoint blocks and their common complement. -/
abbrev Physical (I K : Type*) := I × I × K

/-- Auxiliary indices for purifications of the two blocks and complement. -/
abbrev Auxiliary (R Q : Type*) := R × R × Q

section Contract

variable [Fintype I]

/-- Contract the first-block row and second-block column against `J`.
The remaining row belongs to the second block, and the remaining column
belongs to the first block. This orientation is essential. -/
def contract (J : Matrix I I ℂ) (X : Matrix (Physical I K) (Physical I K) ℂ) :
    Matrix (I × K) (I × K) ℂ :=
  fun p q => ∑ a : I, ∑ b' : I, J b' a * X (a, p.1, p.2) (q.1, b', q.2)

/-- Contract both selected coordinates in the same block against `J`.
This is the actual weighted partial trace used for the diagonal Gram term. -/
def diagonalContract (J : Matrix I I ℂ)
    (X : Matrix (Physical I K) (Physical I K) ℂ) :
    Matrix (I × K) (I × K) ℂ :=
  fun p q => ∑ a : I, ∑ a' : I, J a' a * X (a, p.1, p.2) (a', q.1, q.2)

variable [Fintype K]

/-- The contracted matrix has exactly the trace pairing in the manuscript. -/
theorem trace_contract (J A : Matrix I I ℂ) (B : Matrix K K ℂ)
    (X : Matrix (Physical I K) (Physical I K) ℂ) :
    ((A ⊗ₖ B) * contract J X).trace =
      ∑ a' : I, ∑ u' : K, ∑ b : I, ∑ u : K, ∑ a : I, ∑ b' : I,
        J b' a * A a' b * B u' u * X (a, b, u) (a', b', u') := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kronecker_apply,
    contract, Fintype.sum_prod_type, Finset.mul_sum]
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Trace pairing after the weighted same-block partial trace. -/
theorem trace_diagonalContract (J A : Matrix I I ℂ) (B : Matrix K K ℂ)
    (X : Matrix (Physical I K) (Physical I K) ℂ) :
    ((A ⊗ₖ B) * diagonalContract J X).trace =
      ∑ b' : I, ∑ u' : K, ∑ b : I, ∑ u : K, ∑ a : I, ∑ a' : I,
        J a' a * A b' b * B u' u * X (a, b, u) (a', b', u') := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kronecker_apply,
    diagonalContract, Fintype.sum_prod_type, Finset.mul_sum]
  simp only [mul_assoc, mul_left_comm, mul_comm]

end Contract

section Insertion

variable [DecidableEq I] [DecidableEq R]

/-- Insert an input in the first block and purify the other registers. -/
def insertLeft (T : Matrix I R ℂ) (U : Matrix K Q ℂ) :
    Matrix (Physical I K × Auxiliary R Q) (I × R) ℂ :=
  fun p z => if p.1.1 = z.1 ∧ p.2.1 = z.2 then
    T p.1.2.1 p.2.2.1 * U p.1.2.2 p.2.2.2 else 0

/-- Insert the same type of input in the second block. -/
def insertRight (T : Matrix I R ℂ) (U : Matrix K Q ℂ) :
    Matrix (Physical I K × Auxiliary R Q) (I × R) ℂ :=
  fun p z => if p.1.2.1 = z.1 ∧ p.2.2.1 = z.2 then
    T p.1.1 p.2.1 * U p.1.2.2 p.2.2.2 else 0

variable [Fintype I] [Fintype R] [Fintype K] [Fintype Q]
  [DecidableEq Q]

/-- The physical matrix acts on the inserted second block and complement. -/
theorem physical_mul_insertRight (T : Matrix I R ℂ) (U : Matrix K Q ℂ)
    (X : Matrix (Physical I K) (Physical I K) ℂ)
    (a b c : I) (u : K) (e f g : R) (v : Q) :
    ((X ⊗ₖ (1 : Matrix (Auxiliary R Q) (Auxiliary R Q) ℂ)) * insertRight T U)
      ((a, b, u), (e, f, v)) (c, g) =
      if f = g then ∑ a' : I, ∑ u' : K,
        X (a, b, u) (a', c, u') * T a' e * U u' v else 0 := by
  simp [Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type, insertRight, ite_mul, mul_ite, ite_and,
    Finset.sum_ite_irrel, mul_assoc]

/-- Matrix entries after contracting the two actual insertion maps. -/
theorem insertion_cross_apply (T : Matrix I R ℂ) (U : Matrix K Q ℂ)
    (X : Matrix (Physical I K) (Physical I K) ℂ) (a b : I) (e f : R) :
    ((insertLeft T U)ᴴ * (X ⊗ₖ (1 : Matrix (Auxiliary R Q) (Auxiliary R Q) ℂ)) *
      insertRight T U) (a, e) (b, f) =
      ∑ c : I, ∑ u : K, ∑ v : Q, ∑ c' : I, ∑ u' : K,
        conj (T c f * U u v) * X (a, c, u) (c', b, u') * T c' e * U u' v := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp [Fintype.sum_prod_type, Matrix.conjTranspose_apply, insertLeft,
    physical_mul_insertRight, apply_ite, ite_mul, ite_and,
    Finset.sum_ite_irrel, Finset.mul_sum, mul_assoc]

/-- The complement purifications contract to their actual density matrix. -/
theorem insertion_cross_density (T : Matrix I R ℂ) (U : Matrix K Q ℂ)
    (X : Matrix (Physical I K) (Physical I K) ℂ) (a b : I) (e f : R) :
    ((insertLeft T U)ᴴ * (X ⊗ₖ (1 : Matrix (Auxiliary R Q) (Auxiliary R Q) ℂ)) *
      insertRight T U) (a, e) (b, f) =
      ∑ c : I, ∑ u : K, ∑ c' : I, ∑ u' : K,
        conj (T c f) * T c' e * (U * Uᴴ) u' u * X (a, c, u) (c', b, u') := by
  rw [insertion_cross_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum,
    Finset.sum_mul]
  conv_lhs =>
    enter [2, c, 2, u]
    rw [Finset.sum_comm]
    enter [2, c']
    rw [Finset.sum_comm]
  simp only [map_mul, Complex.star_def, mul_comm, mul_left_comm]

omit [DecidableEq I] in
/-- Trace against `J` on the physical block and identity on its purifier. -/
theorem trace_kronecker_identity (J : Matrix I I ℂ) (W : Matrix (I × R) (I × R) ℂ) :
    ((J ⊗ₖ (1 : Matrix R R ℂ)) * W).trace =
      ∑ b : I, ∑ e : R, ∑ a : I, J b a * W (a, e) (b, e) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul]

omit [DecidableEq I] [DecidableEq R] [Fintype I] in
private lemma sum_purification (T : Matrix I R ℂ) (a b : I) (j z w : ℂ) :
    (∑ e : R, j * (conj (T b e) * T a e * z * w)) =
      j * (T * Tᴴ) a b * z * w := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Finset.mul_sum, mul_comm, mul_left_comm]

/-- Exact disjoint-block contraction, including both purification sums.
`T*Tᴴ` and `U*Uᴴ` are the actual block and complement density matrices. -/
theorem disjoint_gram_trace_sum (T : Matrix I R ℂ) (U : Matrix K Q ℂ)
    (J : Matrix I I ℂ) (X : Matrix (Physical I K) (Physical I K) ℂ) :
    ((J ⊗ₖ (1 : Matrix R R ℂ)) * ((insertLeft T U)ᴴ *
      (X ⊗ₖ (1 : Matrix (Auxiliary R Q) (Auxiliary R Q) ℂ)) *
      insertRight T U)).trace =
      ∑ b' : I, ∑ a : I, ∑ b : I, ∑ u : K, ∑ a' : I, ∑ u' : K,
        J b' a * (T * Tᴴ) a' b * (U * Uᴴ) u' u * X (a, b, u) (a', b', u') := by
  rw [trace_kronecker_identity]
  simp only [insertion_cross_density, Finset.mul_sum]
  conv_lhs =>
    enter [2, b']
    rw [Finset.sum_comm]
    enter [2, a]
    rw [Finset.sum_comm]
    enter [2, b]
    rw [Finset.sum_comm]
    enter [2, u]
    rw [Finset.sum_comm]
    enter [2, a']
    rw [Finset.sum_comm]
  simp only [sum_purification]

set_option maxHeartbeats 800000 in
/-- Actual disjoint-block Gram trace as a trace against the remaining
physical operator. This is the matrix identity `tn:cross`, composed with
the contraction-to-trace relation. It holds for arbitrary complex `X,J`. -/
theorem disjoint_gram_trace (T : Matrix I R ℂ) (U : Matrix K Q ℂ)
    (J : Matrix I I ℂ) (X : Matrix (Physical I K) (Physical I K) ℂ) :
    ((J ⊗ₖ (1 : Matrix R R ℂ)) * ((insertLeft T U)ᴴ *
      (X ⊗ₖ (1 : Matrix (Auxiliary R Q) (Auxiliary R Q) ℂ)) *
      insertRight T U)).trace =
      (((T * Tᴴ) ⊗ₖ (U * Uᴴ)) * contract J X).trace := by
  rw [disjoint_gram_trace_sum, trace_contract]
  let e : (I × I × I × K × I × K) ≃ (I × K × I × K × I × I) :=
    { toFun := fun p =>
        (p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.1, p.2.2.2.1, p.2.1, p.1)
      invFun := fun p =>
        (p.2.2.2.2.2, p.2.2.2.2.1, p.2.2.1, p.2.2.2.1, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.sum_prod_type] using
    Fintype.sum_equiv e
      (fun p => J p.1 p.2.1 * (T * Tᴴ) p.2.2.2.2.1 p.2.2.1 *
        (U * Uᴴ) p.2.2.2.2.2 p.2.2.2.1 *
        X (p.2.1, p.2.2.1, p.2.2.2.1) (p.2.2.2.2.1, p.1, p.2.2.2.2.2))
      (fun p => J p.2.2.2.2.2 p.2.2.2.2.1 * (T * Tᴴ) p.1 p.2.2.1 *
        (U * Uᴴ) p.2.1 p.2.2.2.1 *
        X (p.2.2.2.2.1, p.2.2.1, p.2.2.2.1) (p.1, p.2.2.2.2.2, p.2.1))
      (fun _ => rfl)

/-- The physical matrix applied to the first-block insertion. -/
theorem physical_mul_insertLeft (T : Matrix I R ℂ) (U : Matrix K Q ℂ)
    (X : Matrix (Physical I K) (Physical I K) ℂ)
    (a b c : I) (u : K) (e f g : R) (v : Q) :
    ((X ⊗ₖ (1 : Matrix (Auxiliary R Q) (Auxiliary R Q) ℂ)) * insertLeft T U)
      ((a, b, u), (e, f, v)) (c, g) =
      if e = g then ∑ b' : I, ∑ u' : K,
        X (a, b, u) (c, b', u') * T b' f * U u' v else 0 := by
  simp [Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type, insertLeft, ite_mul, mul_ite, ite_and,
    Finset.sum_ite_irrel, mul_assoc]

/-- Matrix entries of the actual same-block insertion Gram contraction. -/
theorem insertion_diagonal_apply (T : Matrix I R ℂ) (U : Matrix K Q ℂ)
    (X : Matrix (Physical I K) (Physical I K) ℂ) (a a' : I) (e e' : R) :
    ((insertLeft T U)ᴴ * (X ⊗ₖ (1 : Matrix (Auxiliary R Q) (Auxiliary R Q) ℂ)) *
      insertLeft T U) (a, e) (a', e') =
      if e = e' then ∑ b : I, ∑ u : K, ∑ f : R, ∑ v : Q, ∑ b' : I, ∑ u' : K,
        conj (T b f * U u v) * X (a, b, u) (a', b', u') * T b' f * U u' v else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  by_cases h : e = e'
  · subst e'
    simp [Fintype.sum_prod_type, Matrix.conjTranspose_apply, insertLeft,
      physical_mul_insertLeft, apply_ite, ite_mul, ite_and,
      Finset.sum_ite_irrel, Finset.mul_sum, mul_assoc]
  · simp [Fintype.sum_prod_type, Matrix.conjTranspose_apply, insertLeft,
      physical_mul_insertLeft, apply_ite, ite_mul, ite_and,
      Finset.sum_ite_irrel, mul_assoc, h]

/-- Both unselected purifications reduce to their actual density matrices. -/
theorem insertion_diagonal_density (T : Matrix I R ℂ) (U : Matrix K Q ℂ)
    (X : Matrix (Physical I K) (Physical I K) ℂ) (a a' : I) (e e' : R) :
    ((insertLeft T U)ᴴ * (X ⊗ₖ (1 : Matrix (Auxiliary R Q) (Auxiliary R Q) ℂ)) *
      insertLeft T U) (a, e) (a', e') =
      if e = e' then ∑ b : I, ∑ u : K, ∑ b' : I, ∑ u' : K,
        (T * Tᴴ) b' b * (U * Uᴴ) u' u * X (a, b, u) (a', b', u') else 0 := by
  rw [insertion_diagonal_apply]
  split_ifs
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    conv_lhs =>
      enter [2, b, 2, u, 2, f]
      rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, b, 2, u]
      rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, b, 2, u, 2, b', 2, f]
      rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, b, 2, u, 2, b']
      rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
    simp only [map_mul, mul_comm, mul_left_comm]
  · rfl

set_option maxHeartbeats 800000 in
/-- The diagonal insertion trace has exactly the auxiliary-dimension
factor and the remaining physical trace stated in `tn:diagbound`. -/
theorem diagonal_gram_trace (T : Matrix I R ℂ) (U : Matrix K Q ℂ)
    (J : Matrix I I ℂ) (X : Matrix (Physical I K) (Physical I K) ℂ) :
    ((J ⊗ₖ (1 : Matrix R R ℂ)) * ((insertLeft T U)ᴴ *
      (X ⊗ₖ (1 : Matrix (Auxiliary R Q) (Auxiliary R Q) ℂ)) *
      insertLeft T U)).trace = (Fintype.card R : ℂ) *
      (((T * Tᴴ) ⊗ₖ (U * Uᴴ)) * diagonalContract J X).trace := by
  rw [trace_kronecker_identity, trace_diagonalContract]
  simp only [insertion_diagonal_density, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  apply congrArg (fun z : ℂ => (Fintype.card R : ℂ) * z)
  simp only [Finset.mul_sum, mul_assoc]
  let e : (I × I × I × K × I × K) ≃ (I × K × I × K × I × I) :=
    { toFun := fun p =>
        (p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.1, p.2.2.2.1, p.2.1, p.1)
      invFun := fun p =>
        (p.2.2.2.2.2, p.2.2.2.2.1, p.2.2.1, p.2.2.2.1, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.sum_prod_type, mul_assoc] using
    Fintype.sum_equiv e
      (fun p => J p.1 p.2.1 * (T * Tᴴ) p.2.2.2.2.1 p.2.2.1 *
        (U * Uᴴ) p.2.2.2.2.2 p.2.2.2.1 *
        X (p.2.1, p.2.2.1, p.2.2.2.1) (p.1, p.2.2.2.2.1, p.2.2.2.2.2))
      (fun p => J p.2.2.2.2.2 p.2.2.2.2.1 * (T * Tᴴ) p.1 p.2.2.1 *
        (U * Uᴴ) p.2.1 p.2.2.2.1 *
        X (p.2.2.2.2.1, p.2.2.1, p.2.2.2.1) (p.2.2.2.2.2, p.1, p.2.1))
      (fun _ => rfl)

end Insertion

section CommonVector

variable [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]

/-- Inserting the block's own purification reconstructs the full tensor. -/
theorem insertLeft_purification (T : Matrix I R ℂ) (U : Matrix K Q ℂ) :
    insertLeft T U *ᵥ (fun z : I × R => T z.1 z.2) =
      fun p : Physical I K × Auxiliary R Q =>
        T p.1.1 p.2.1 * T p.1.2.1 p.2.2.1 * U p.1.2.2 p.2.2.2 := by
  ext ⟨⟨a, b, u⟩, ⟨e, f, v⟩⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, insertLeft,
    ite_and, mul_comm, mul_left_comm]

/-- The second insertion reconstructs exactly the same purified tensor. -/
theorem insertRight_purification (T : Matrix I R ℂ) (U : Matrix K Q ℂ) :
    insertRight T U *ᵥ (fun z : I × R => T z.1 z.2) =
      fun p : Physical I K × Auxiliary R Q =>
        T p.1.1 p.2.1 * T p.1.2.1 p.2.2.1 * U p.1.2.2 p.2.2.2 := by
  ext ⟨⟨a, b, u⟩, ⟨e, f, v⟩⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, insertRight,
    ite_and, mul_comm, mul_left_comm]

/-- The equality of common vectors required by the averaged Gram bound. -/
theorem insertion_common_vector (T : Matrix I R ℂ) (U : Matrix K Q ℂ) :
    insertLeft T U *ᵥ (fun z : I × R => T z.1 z.2) =
      insertRight T U *ᵥ (fun z : I × R => T z.1 z.2) := by
  rw [insertLeft_purification, insertRight_purification]

end CommonVector

section LaboratoryProduct

variable {I₁ I₂ K₁ K₂ : Type*}

/-- Product of two laboratories, regrouped into common physical blocks. -/
def physicalProduct
    (X : Matrix (Physical I₁ K₁) (Physical I₁ K₁) ℂ)
    (Y : Matrix (Physical I₂ K₂) (Physical I₂ K₂) ℂ) :
    Matrix (Physical (I₁ × I₂) (K₁ × K₂)) (Physical (I₁ × I₂) (K₁ × K₂)) ℂ :=
  fun p q =>
    X (p.1.1, p.2.1.1, p.2.2.1) (q.1.1, q.2.1.1, q.2.2.1) *
    Y (p.1.2, p.2.1.2, p.2.2.2) (q.1.2, q.2.1.2, q.2.2.2)

/-- The corresponding regrouped product after contracting one block. -/
def remainingProduct (Z : Matrix (I₁ × K₁) (I₁ × K₁) ℂ)
    (W : Matrix (I₂ × K₂) (I₂ × K₂) ℂ) :
    Matrix ((I₁ × I₂) × (K₁ × K₂)) ((I₁ × I₂) × (K₁ × K₂)) ℂ :=
  fun p q => Z (p.1.1, p.2.1) (q.1.1, q.2.1) * W (p.1.2, p.2.2) (q.1.2, q.2.2)

variable [Fintype I₁] [Fintype I₂]

/-- An actual product of local matrices contracts to a product of the
local contractions, without any Hermiticity or positivity assumption. -/
theorem contract_factor (J₁ : Matrix I₁ I₁ ℂ) (J₂ : Matrix I₂ I₂ ℂ)
    (X : Matrix (Physical I₁ K₁) (Physical I₁ K₁) ℂ)
    (Y : Matrix (Physical I₂ K₂) (Physical I₂ K₂) ℂ) :
    contract (J₁ ⊗ₖ J₂) (physicalProduct X Y) =
      remainingProduct (contract J₁ X) (contract J₂ Y) := by
  ext ⟨⟨b₁, b₂⟩, ⟨u₁, u₂⟩⟩ ⟨⟨a₁, a₂⟩, ⟨v₁, v₂⟩⟩
  simp only [contract, physicalProduct, remainingProduct, Matrix.kronecker_apply,
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_lhs =>
    enter [2, c₁]
    rw [Finset.sum_comm]
  simp only [mul_assoc, mul_left_comm]

end LaboratoryProduct

section AllLaboratories

variable {L : Type*} [Fintype L] [DecidableEq L]
  {I K : L → Type*} [∀ l, Fintype (I l)]

private lemma double_sum_product (f : ∀ l, I l → I l → ℂ) :
    (∑ a : ∀ l, I l, ∑ b : ∀ l, I l, ∏ l, f l (a l) (b l)) =
      ∏ l, ∑ a, ∑ b, f l a b := by
  calc
    _ = ∑ a : ∀ l, I l, ∏ l, ∑ b, f l (a l) b := by
      apply Finset.sum_congr rfl
      intro a _
      exact (Fintype.prod_sum (fun l b => f l (a l) b)).symm
    _ = _ := (Fintype.prod_sum (fun l a => ∑ b, f l a b)).symm

/-- Factorization of the actual disjoint-block contraction for any finite
family of laboratories with possibly different local dimensions. -/
theorem contract_pi (J : ∀ l, Matrix (I l) (I l) ℂ)
    (X : ∀ l, Matrix (Physical (I l) (K l)) (Physical (I l) (K l)) ℂ)
    (p q : (∀ l, I l) × (∀ l, K l)) :
    contract (fun (a b : ∀ l, I l) => ∏ l, J l (a l) (b l))
      (fun (a b : Physical (∀ l, I l) (∀ l, K l)) =>
        ∏ l, X l (a.1 l, a.2.1 l, a.2.2 l) (b.1 l, b.2.1 l, b.2.2 l)) p q =
      ∏ l, contract (J l) (X l) (p.1 l, p.2 l) (q.1 l, q.2 l) := by
  simp only [contract, ← Finset.prod_mul_distrib]
  exact double_sum_product (fun l a b =>
    J l b a * X l (a, p.1 l, p.2 l) (q.1 l, b, q.2 l))

/-- The analogous local factorization of the weighted diagonal partial trace. -/
theorem diagonalContract_pi (J : ∀ l, Matrix (I l) (I l) ℂ)
    (X : ∀ l, Matrix (Physical (I l) (K l)) (Physical (I l) (K l)) ℂ)
    (p q : (∀ l, I l) × (∀ l, K l)) :
    diagonalContract (fun (a b : ∀ l, I l) => ∏ l, J l (a l) (b l))
      (fun (a b : Physical (∀ l, I l) (∀ l, K l)) =>
        ∏ l, X l (a.1 l, a.2.1 l, a.2.2 l) (b.1 l, b.2.1 l, b.2.2 l)) p q =
      ∏ l, diagonalContract (J l) (X l) (p.1 l, p.2 l) (q.1 l, q.2 l) := by
  simp only [diagonalContract, ← Finset.prod_mul_distrib]
  exact double_sum_product (fun l a b =>
    J l b a * X l (a, p.1 l, p.2 l) (b, q.1 l, q.2 l))

end AllLaboratories

end Extensions.RepetitionContraction
