import Extensions.RepetitionTensorPower
import Extensions.RepetitionSquareRoot

/-!
# Rectangular polar comparison for mixed positive tensor inputs

The matrix forms below avoid a choice of Schmidt bases. A positive block
matrix supplies the rectangular Cauchy--Schwarz inequality, including
singular and unequal-dimensional cases.
-/

noncomputable section
namespace Extensions.RepetitionMixed
open Matrix Finset RepetitionPolar RepetitionGram
open scoped Classical MatrixOrder ComplexOrder Kronecker

private theorem sum_pair_equiv {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (e : A × B ≃ C × D) (f : A → B → ℂ) (g : C → D → ℂ)
    (h : ∀ p : A × B, f p.1 p.2 = g (e p).1 (e p).2) :
    (∑ a, ∑ b, f a b) = ∑ c, ∑ d, g c d := by
  calc
    _ = ∑ p : A × B, f p.1 p.2 := (Fintype.sum_prod_type _).symm
    _ = ∑ p : C × D, g p.1 p.2 := Fintype.sum_equiv e _ _ h
    _ = _ := Fintype.sum_prod_type _

section Rectangular
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def rectangularDilation (Z : Matrix A B ℂ) : Matrix (A ⊕ B) (A ⊕ B) ℂ :=
  Matrix.fromBlocks 0 Z Zᴴ 0

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem rectangularDilation_hermitian (Z : Matrix A B ℂ) :
    (rectangularDilation Z).IsHermitian :=
  Matrix.IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero

theorem rectangular_abs_block (Z : Matrix A B ℂ) :
    0 ≤ Matrix.fromBlocks (CFC.sqrt (Z * Zᴴ)) Z Zᴴ (CFC.sqrt (Zᴴ * Z)) := by
  have hL : 0 ≤ Z * Zᴴ := (Matrix.posSemidef_self_mul_conjTranspose Z).nonneg
  have hR : 0 ≤ Zᴴ * Z := (Matrix.posSemidef_conjTranspose_mul_self Z).nonneg
  have diagonal (P : Matrix A A ℂ) (Q : Matrix B B ℂ)
      (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
      0 ≤ Matrix.fromBlocks P (0 : Matrix A B ℂ) (0 : Matrix B A ℂ) Q := by
    let S := Matrix.fromBlocks (CFC.sqrt P) (0 : Matrix A B ℂ) 0 (CFC.sqrt Q)
    have h := (Matrix.posSemidef_self_mul_conjTranspose S).nonneg
    simpa only [S, Matrix.fromBlocks_conjTranspose,
      (CFC.sqrt_nonneg P).posSemidef.isHermitian.eq,
      (CFC.sqrt_nonneg Q).posSemidef.isHermitian.eq,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
      CFC.sqrt_mul_sqrt_self P hP, CFC.sqrt_mul_sqrt_self Q hQ] using h
  have hdiag := diagonal (CFC.sqrt (Z * Zᴴ)) (CFC.sqrt (Zᴴ * Z))
    (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _)
  have habs : CFC.abs (rectangularDilation Z) =
      Matrix.fromBlocks (CFC.sqrt (Z * Zᴴ)) (0 : Matrix A B ℂ)
        (0 : Matrix B A ℂ) (CFC.sqrt (Zᴴ * Z)) := by
    change CFC.sqrt ((rectangularDilation Z)ᴴ * rectangularDilation Z) = _
    apply CFC.sqrt_unique _ hdiag
    rw [(rectangularDilation_hermitian Z).eq]
    simp only [rectangularDilation, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, zero_add, add_zero, CFC.sqrt_mul_sqrt_self _ hL,
      CFC.sqrt_mul_sqrt_self _ hR]
  have h : 0 ≤ CFC.abs (rectangularDilation Z) + rectangularDilation Z := by
    rw [CFC.abs_add_self _ (rectangularDilation_hermitian Z)]
    exact nsmul_nonneg (CFC.posPart_nonneg _) 2
  rw [habs, rectangularDilation, Matrix.fromBlocks_add] at h
  simpa only [zero_add, add_zero] using h

omit [DecidableEq B] in
/-- Vector Cauchy--Schwarz for actual positive two-block matrices. -/
theorem block_vector_cauchy (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (Z : Matrix A B ℂ)
    (h : 0 ≤ Matrix.fromBlocks P Z Zᴴ Q) (u : A → ℂ) (v : B → ℂ) :
    ‖star u ⬝ᵥ (Z *ᵥ v)‖ ^ 2 ≤ qform P u * qform Q v := by
  let row : Matrix Unit B ℂ := Matrix.replicateRow Unit (star v)
  let col : Matrix B Unit ℂ := Matrix.replicateCol Unit v
  have hr : rowᴴ = col := by ext b i; simp [row, col]
  let K : Matrix (A ⊕ Unit) (A ⊕ B) ℂ :=
    Matrix.fromBlocks 1 0 0 row
  have hK := (h.posSemidef.mul_mul_conjTranspose_same K).nonneg
  have hb : 0 ≤ Matrix.fromBlocks P (Z * col) (Z * col)ᴴ (row * Q * col) := by
    dsimp only [K] at hK
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero, hr, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hK
    simpa only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      zero_add, add_zero, Matrix.conjTranspose_zero, Matrix.conjTranspose_mul, ← hr,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using hK
  have hc := Third.block_cauchy hb (Matrix.replicateCol Unit u)
  have trace_test {N : Type} [Fintype N] (M : Matrix N N ℂ) (w : N → ℂ) :
      Third.rt (M * (Matrix.replicateCol Unit w * Matrix.replicateRow Unit (star w))) =
        qform M w := by
    rw [← Matrix.vecMulVec_eq Unit, Third.rt, Matrix.mul_vecMulVec,
      Matrix.trace_vecMulVec, dotProduct_comm]
    rfl
  have hq : Third.rt (row * Q * col) = qform Q v := by
    unfold Third.rt
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    exact trace_test Q v
  have hp : Third.rt (P * (Matrix.replicateCol Unit u * (Matrix.replicateCol Unit u)ᴴ)) =
      qform P u := by
    rw [Matrix.conjTranspose_replicateCol]
    exact trace_test P u
  have hz : ((Z * col) * (Matrix.replicateCol Unit u)ᴴ).trace = star u ⬝ᵥ (Z *ᵥ v) := by
    rw [Matrix.conjTranspose_replicateCol]
    change ((Z * Matrix.replicateCol Unit v) * Matrix.replicateRow Unit (star u)).trace = _
    rw [← Matrix.replicateCol_mulVec, Matrix.trace_replicateCol_mul_replicateRow,
      dotProduct_comm]
  rwa [hq, hp, hz] at hc

/-- Rectangular polar Schwarz with the actual two Gram square roots. -/
theorem rectangular_polar (Z : Matrix A B ℂ) (u : A → ℂ) (v : B → ℂ) :
    ‖star u ⬝ᵥ (Z *ᵥ v)‖ ^ 2 ≤
      qform (CFC.sqrt (Z * Zᴴ)) u * qform (CFC.sqrt (Zᴴ * Z)) v :=
  block_vector_cauchy _ _ Z (rectangular_abs_block Z) u v

end Rectangular
section LocalReshuffle
variable {H G : Type} [Fintype H] [Fintype G]

/-- Local matrix test reshaped into an actual rectangular Hilbert matrix. -/
def realign (X : Matrix (H × G) (H × G) ℂ) : Matrix (H × H) (G × G) ℂ :=
  fun a b => X (a.2, b.2) (a.1, b.1)

/-- Left doubled test, including the exact Hermitian transpose convention. -/
def doubleLeft (X : Matrix (H × H) (H × H) ℂ) : Matrix (H × H) (H × H) ℂ :=
  fun r c => X (c.1, r.1) (r.2, c.2)

/-- Right doubled test in the corresponding vector-polar comparison. -/
def doubleRight (X : Matrix (G × G) (G × G) ℂ) : Matrix (G × G) (G × G) ℂ :=
  fun r c => X (r.1, c.1) (c.2, r.2)

theorem realign_sq (X : Matrix (H × G) (H × G) ℂ) :
    Third.rt (realign X * (realign X)ᴴ) = hsSq X := by
  rw [Third.rt_sq, hsSq_eq_sum]
  let e : ((H × H) × (G × G)) ≃ ((H × G) × (H × G)) :=
    { toFun := fun p => ((p.1.2, p.2.2), (p.1.1, p.2.1))
      invFun := fun p => ((p.2.1, p.1.1), (p.2.2, p.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

omit [Fintype G] in
theorem doubleLeft_hsSq (X : Matrix (H × H) (H × H) ℂ) : hsSq (doubleLeft X) = hsSq X := by
  rw [hsSq_eq_sum, hsSq_eq_sum]
  let e : ((H × H) × (H × H)) ≃ ((H × H) × (H × H)) :=
    { toFun := fun p => ((p.2.1, p.1.1), (p.1.2, p.2.2))
      invFun := fun p => ((p.1.2, p.2.1), (p.1.1, p.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

omit [Fintype H] in
theorem doubleRight_hsSq (X : Matrix (G × G) (G × G) ℂ) : hsSq (doubleRight X) = hsSq X := by
  rw [hsSq_eq_sum, hsSq_eq_sum]
  let e : ((G × G) × (G × G)) ≃ ((G × G) × (G × G)) :=
    { toFun := fun p => ((p.1.1, p.2.1), (p.2.2, p.1.2))
      invFun := fun p => ((p.1.1, p.2.2), (p.1.2, p.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

variable [DecidableEq H] [DecidableEq G]

omit [DecidableEq G] in
theorem leftRoot_hsSq (X : Matrix (H × G) (H × G) ℂ) :
    hsSq (CFC.sqrt (realign X * (realign X)ᴴ)) = hsSq X := by
  rw [hsSq, (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_self_mul_conjTranspose _).nonneg,
    realign_sq]

omit [DecidableEq H] in
theorem rightRoot_hsSq (X : Matrix (H × G) (H × G) ℂ) :
    hsSq (CFC.sqrt ((realign X)ᴴ * realign X)) = hsSq X := by
  rw [hsSq, (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self _).nonneg,
    Third.rt, Matrix.trace_mul_comm]
  exact realign_sq X

end LocalReshuffle

section Families
variable {L : Type} [Fintype L] [DecidableEq L]
    {H G : L → Type} [∀ l, Fintype (H l)] [∀ l, Fintype (G l)]
    [∀ l, DecidableEq (H l)] [∀ l, DecidableEq (G l)]

/-- Literal tensor product of rectangular local matrices. -/
def rectProduct (Z : ∀ l, Matrix (H l) (G l) ℂ) :
    Matrix (∀ l, H l) (∀ l, G l) ℂ := fun a b => ∏ l, Z l (a l) (b l)

omit [DecidableEq L] [∀ l, Fintype (H l)] [∀ l, Fintype (G l)]
  [∀ l, DecidableEq (H l)] [∀ l, DecidableEq (G l)] in
theorem rectProduct_adjoint (Z : ∀ l, Matrix (H l) (G l) ℂ) :
    (rectProduct Z)ᴴ = rectProduct (fun l => (Z l)ᴴ) := by
  ext a b
  simp only [rectProduct, Matrix.conjTranspose_apply, star_prod]

omit [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)] [∀ l, DecidableEq (G l)] in
theorem rectProduct_leftGram (Z : ∀ l, Matrix (H l) (G l) ℂ) :
    rectProduct Z * (rectProduct Z)ᴴ = productMatrix (fun l => Z l * (Z l)ᴴ) := by
  ext a b
  simp only [rectProduct, productMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun l z => Z l (a l) z * star (Z l (b l) z))).symm

omit [∀ l, Fintype (G l)] [∀ l, DecidableEq (H l)] [∀ l, DecidableEq (G l)] in
theorem rectProduct_rightGram (Z : ∀ l, Matrix (H l) (G l) ℂ) :
    (rectProduct Z)ᴴ * rectProduct Z = productMatrix (fun l => (Z l)ᴴ * Z l) := by
  rw [rectProduct_adjoint]
  simpa only [Matrix.conjTranspose_conjTranspose, ← rectProduct_adjoint] using
    rectProduct_leftGram (fun l => (Z l)ᴴ)

/-- Product-form rectangular polar comparison, with actual square roots. -/
theorem rectangular_product_polar (Z : ∀ l, Matrix (H l) (G l) ℂ)
    (u : (∀ l, H l) → ℂ) (v : (∀ l, G l) → ℂ) :
    ‖star u ⬝ᵥ (rectProduct Z *ᵥ v)‖ ^ 2 ≤
      qform (productMatrix (fun l => CFC.sqrt (Z l * (Z l)ᴴ))) u *
      qform (productMatrix (fun l => CFC.sqrt ((Z l)ᴴ * Z l))) v := by
  have h := rectangular_polar (rectProduct Z) u v
  rw [rectProduct_leftGram, rectProduct_rightGram,
    RepetitionSquareRoot.sqrt_productMatrix _ (fun l => (Matrix.posSemidef_self_mul_conjTranspose _).nonneg),
    RepetitionSquareRoot.sqrt_productMatrix _ (fun l => (Matrix.posSemidef_conjTranspose_mul_self _).nonneg)] at h
  exact h

/-- Ordinary operator entries, with the two indices grouped at each laboratory. -/
def operatorVector (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) : (∀ l, H l × H l) → ℂ :=
  fun a => Ω (fun l => (a l).1) (fun l => (a l).2)

omit [∀ l, DecidableEq (H l)] [∀ l, DecidableEq (G l)] in
/-- The actual mixed operator/test trace is a rectangular vector pairing. -/
theorem mixed_trace_realign
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Ψ : Matrix (∀ l, G l) (∀ l, G l) ℂ)
    (X : ∀ l, Matrix (H l × G l) (H l × G l) ℂ) :
    (RepetitionTensorPower.localTensor Ω Ψ * productMatrix X).trace =
      star (star (operatorVector Ω)) ⬝ᵥ
        (rectProduct (fun l => realign (X l)) *ᵥ operatorVector Ψ) := by
  let e : ((∀ l, H l × H l) × (∀ l, G l × G l)) ≃
      ((∀ l, H l × G l) × (∀ l, H l × G l)) :=
    { toFun := fun p => (fun l => ((p.1 l).1, (p.2 l).1),
                        fun l => ((p.1 l).2, (p.2 l).2))
      invFun := fun p => (fun l => ((p.1 l).1, (p.2 l).1),
                         fun l => ((p.1 l).2, (p.2 l).2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  symm
  simp only [star_star, operatorVector, dotProduct, Matrix.mulVec, rectProduct,
    realign, Finset.mul_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    RepetitionTensorPower.localTensor, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, RepetitionTensorPower.pairEquiv, productMatrix]
  apply sum_pair_equiv e
  intro p
  dsimp [e]
  ring

omit [∀ l, DecidableEq (H l)] in
/-- Hermiticity identifies the left polar quadratic form with a test of the
actual identical doubled operator; the local test preserves Hilbert--Schmidt norm. -/
theorem doubleLeft_pairing (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hΩ : Ω.IsHermitian) (R : ∀ l, Matrix (H l × H l) (H l × H l) ℂ) :
    qform (productMatrix R) (star (operatorVector Ω)) =
      Third.rt (RepetitionTensorPower.localTensor Ω Ω * productMatrix (fun l => doubleLeft (R l))) := by
  have hstar (a b : ∀ l, H l) : star (Ω a b) = Ω b a :=
    congrArg (fun M : Matrix (∀ l, H l) (∀ l, H l) ℂ => M b a) hΩ.eq
  let e : ((∀ l, H l × H l) × (∀ l, H l × H l)) ≃
      ((∀ l, H l × H l) × (∀ l, H l × H l)) :=
    { toFun := fun p => (fun l => ((p.1 l).1, (p.2 l).2),
                        fun l => ((p.1 l).2, (p.2 l).1))
      invFun := fun p => (fun l => ((p.1 l).1, (p.2 l).1),
                         fun l => ((p.2 l).2, (p.1 l).2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold qform Third.rt
  congr 1
  simp only [Pi.star_apply, operatorVector, hstar, dotProduct, Matrix.mulVec,
    productMatrix, Finset.mul_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    RepetitionTensorPower.localTensor, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, RepetitionTensorPower.pairEquiv, doubleLeft]
  apply sum_pair_equiv e
  intro p
  dsimp [e]
  ring

omit [∀ l, DecidableEq (G l)] in
/-- The right polar quadratic form has the same exact doubled-score interpretation. -/
theorem doubleRight_pairing (Ψ : Matrix (∀ l, G l) (∀ l, G l) ℂ)
    (hΨ : Ψ.IsHermitian) (R : ∀ l, Matrix (G l × G l) (G l × G l) ℂ) :
    qform (productMatrix R) (operatorVector Ψ) =
      Third.rt (RepetitionTensorPower.localTensor Ψ Ψ * productMatrix (fun l => doubleRight (R l))) := by
  have hstar (a b : ∀ l, G l) : star (Ψ a b) = Ψ b a :=
    congrArg (fun M : Matrix (∀ l, G l) (∀ l, G l) ℂ => M b a) hΨ.eq
  let e : ((∀ l, G l × G l) × (∀ l, G l × G l)) ≃
      ((∀ l, G l × G l) × (∀ l, G l × G l)) :=
    { toFun := fun p => (fun l => ((p.1 l).2, (p.2 l).1),
                        fun l => ((p.1 l).1, (p.2 l).2))
      invFun := fun p => (fun l => ((p.2 l).1, (p.1 l).1),
                         fun l => ((p.1 l).2, (p.2 l).2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold qform Third.rt
  congr 1
  simp only [Pi.star_apply, operatorVector, hstar, dotProduct, Matrix.mulVec,
    productMatrix, Finset.mul_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    RepetitionTensorPower.localTensor, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, RepetitionTensorPower.pairEquiv, doubleRight]
  apply sum_pair_equiv e
  intro p
  dsimp [e]
  ring

/-- The mixed trace is bounded by the two actual identical doubled norms.
The local tests may be arbitrary complex matrices. -/
theorem mixed_trace_squared
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Ψ : Matrix (∀ l, G l) (∀ l, G l) ℂ) (hΩ : 0 ≤ Ω) (hΨ : 0 ≤ Ψ)
    (X : ∀ l, Matrix (H l × G l) (H l × G l) ℂ)
    (hunit : ∀ l, hsSq (X l) = 1) :
    ‖(RepetitionTensorPower.localTensor Ω Ψ * productMatrix X).trace‖ ^ 2 ≤
      positiveLocalNorm (RepetitionTensorPower.localTensor Ω Ω) *
        positiveLocalNorm (RepetitionTensorPower.localTensor Ψ Ψ) := by
  let R (l : L) := CFC.sqrt (realign (X l) * (realign (X l))ᴴ)
  let S (l : L) := CFC.sqrt ((realign (X l))ᴴ * realign (X l))
  have h := rectangular_product_polar (fun l => realign (X l))
    (star (operatorVector Ω)) (operatorVector Ψ)
  rw [← mixed_trace_realign] at h
  change ‖(RepetitionTensorPower.localTensor Ω Ψ * productMatrix X).trace‖ ^ 2 ≤
    qform (productMatrix R) (star (operatorVector Ω)) * qform (productMatrix S) (operatorVector Ψ) at h
  have hleft := trace_productMatrix_le (RepetitionTensorPower.localTensor Ω Ω)
    (RepetitionTensorPower.localTensor_nonneg Ω Ω hΩ hΩ) (fun l => doubleLeft (R l))
  have hright := trace_productMatrix_le (RepetitionTensorPower.localTensor Ψ Ψ)
    (RepetitionTensorPower.localTensor_nonneg Ψ Ψ hΨ hΨ) (fun l => doubleRight (S l))
  simp only [doubleLeft_hsSq, R, leftRoot_hsSq, hunit, Real.sqrt_one,
    Finset.prod_const_one, mul_one] at hleft
  simp only [doubleRight_hsSq, S, rightRoot_hsSq, hunit, Real.sqrt_one,
    Finset.prod_const_one, mul_one] at hright
  have hl : qform (productMatrix R) (star (operatorVector Ω)) ≤
      positiveLocalNorm (RepetitionTensorPower.localTensor Ω Ω) := by
    rw [doubleLeft_pairing Ω hΩ.posSemidef.isHermitian]
    exact (Complex.re_le_norm _).trans hleft
  have hr : qform (productMatrix S) (operatorVector Ψ) ≤
      positiveLocalNorm (RepetitionTensorPower.localTensor Ψ Ψ) := by
    rw [doubleRight_pairing Ψ hΨ.posSemidef.isHermitian]
    exact (Complex.re_le_norm _).trans hright
  exact h.trans (mul_le_mul hl hr
    (qform_nonneg _ (productMatrix_nonneg S (fun l => CFC.sqrt_nonneg _)) _)
    (positiveLocalNorm_nonneg _))

/-- The genuine variational mixed norm satisfies the squared two-copy bound. -/
theorem mixed_norm_squared
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Ψ : Matrix (∀ l, G l) (∀ l, G l) ℂ) (hΩ : 0 ≤ Ω) (hΨ : 0 ≤ Ψ) :
    positiveLocalNorm (RepetitionTensorPower.localTensor Ω Ψ) ^ 2 ≤
      positiveLocalNorm (RepetitionTensorPower.localTensor Ω Ω) *
        positiveLocalNorm (RepetitionTensorPower.localTensor Ψ Ψ) := by
  have hb : positiveLocalNorm (RepetitionTensorPower.localTensor Ω Ψ) ≤
      Real.sqrt (positiveLocalNorm (RepetitionTensorPower.localTensor Ω Ω) *
        positiveLocalNorm (RepetitionTensorPower.localTensor Ψ Ψ)) := by
    apply csSup_le (Set.insert_nonempty _ _)
    rintro r (rfl | ⟨X, _, hu, rfl⟩)
    · exact Real.sqrt_nonneg _
    · apply (Complex.re_le_norm _).trans
      apply Real.le_sqrt_of_sq_le
      exact mixed_trace_squared Ω Ψ hΩ hΨ X hu
  have hh := pow_le_pow_left₀ (positiveLocalNorm_nonneg _) hb 2
  rwa [Real.sq_sqrt (mul_nonneg (positiveLocalNorm_nonneg _) (positiveLocalNorm_nonneg _))] at hh

omit [∀ l, DecidableEq (H l)] in
/-- The two-copy sequence is exactly the locally regrouped identical tensor product. -/
theorem powerNorm_two (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    RepetitionTensorPower.powerNorm Ω 2 =
      positiveLocalNorm (RepetitionTensorPower.localTensor Ω Ω) := by
  have he : RepetitionPrefactor.copies (K := Fin 2) Ω =
      (RepetitionTensorPower.localTensor Ω Ω).submatrix
        (Equiv.piCongrRight (fun l => finTwoArrowEquiv (H l)))
        (Equiv.piCongrRight (fun l => finTwoArrowEquiv (H l))) := by
    ext x y
    simp only [RepetitionPrefactor.copies, Fin.prod_univ_two,
      RepetitionTensorPower.localTensor, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, RepetitionTensorPower.pairEquiv]
    rfl
  rw [RepetitionTensorPower.powerNorm, he, RepetitionTensorPower.positiveLocalNorm_reindex]

/-- Exact identical squares imply full multiplicativity, allowing different
local dimensions and including zero inputs. All local optimizations remain complex. -/
theorem mixed_of_identical_squares
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Ψ : Matrix (∀ l, G l) (∀ l, G l) ℂ) (hΩ : 0 ≤ Ω) (hΨ : 0 ≤ Ψ)
    (hΩ2 : positiveLocalNorm (RepetitionTensorPower.localTensor Ω Ω) = positiveLocalNorm Ω ^ 2)
    (hΨ2 : positiveLocalNorm (RepetitionTensorPower.localTensor Ψ Ψ) = positiveLocalNorm Ψ ^ 2) :
    positiveLocalNorm (RepetitionTensorPower.localTensor Ω Ψ) =
      positiveLocalNorm Ω * positiveLocalNorm Ψ := by
  apply le_antisymm
  · have h := mixed_norm_squared Ω Ψ hΩ hΨ
    rw [hΩ2, hΨ2, ← mul_pow] at h
    exact (sq_le_sq₀ (positiveLocalNorm_nonneg _)
      (mul_nonneg (positiveLocalNorm_nonneg _) (positiveLocalNorm_nonneg _))).mp h
  · exact RepetitionTensorPower.positiveLocalNorm_localTensor Ω Ψ hΩ

#print axioms rectangular_product_polar
#print axioms mixed_norm_squared
#print axioms mixed_of_identical_squares

end Families
end Extensions.RepetitionMixed
