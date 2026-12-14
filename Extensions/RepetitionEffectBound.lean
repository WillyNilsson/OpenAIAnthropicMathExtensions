import Extensions.RepetitionPurification

/-!
# Physical conjugate-pair and effect bounds

The support optimization remains over actual normalized complex product
vectors. Local mixed states are controlled through the literal finite sum
of the columns of their Gram factors, including zero columns.
-/

noncomputable section
namespace Extensions.RepetitionEffectBound

open Matrix Finset RepetitionGram RepetitionPolar RepetitionMarginal
open RepetitionOperational RepetitionPurification RepetitionTensorPower
open scoped Classical MatrixOrder ComplexOrder Kronecker

section Vectors
variable {A : Type} [Fintype A]

theorem vecSq_zero_iff (v : A → ℂ) : vecSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a (_ : a ∈ (Finset.univ : Finset A)) => sq_nonneg ‖v a‖)).mp h
    ext a
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (he a (Finset.mem_univ _)))
  · rintro rfl
    simp [vecSq]

theorem qform_smul_vector (Y : Matrix A A ℂ) (c : ℂ) (v : A → ℂ) :
    qform Y (c • v) = ‖c‖ ^ 2 * qform Y v := by
  simp only [qform, Matrix.mulVec_smul, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, Complex.star_def, Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

theorem qform_transpose_star (Y : Matrix A A ℂ) (v : A → ℂ) :
    qform Yᵀ (star v) = qform Y v := by
  simp only [qform, Matrix.mulVec, dotProduct, Pi.star_apply, star_star,
    Matrix.transpose_apply, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem gram_sum_rankOne (X : Matrix A A ℂ) :
    X * Xᴴ = ∑ a, rankOne (fun b => X b a) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    rankOne, Matrix.vecMulVec_apply, Pi.star_apply]

theorem sum_vecSq_columns (X : Matrix A A ℂ) :
    ∑ a, vecSq (fun b => X b a) = hsSq X := by
  rw [hsSq_eq_sum, Fintype.sum_prod_type]
  exact Finset.sum_comm

end Vectors

section Laboratories
variable {L : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)]

/-- Loewner order bounds every actual product-vector optimization. -/
theorem support_mono {Y Z : Matrix (∀ l, H l) (∀ l, H l) ℂ} (h : Y ≤ Z) :
    support Y ≤ support Z := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro r (rfl | ⟨x, hx, rfl⟩)
  · exact support_nonneg _
  · exact (qform_mono h _).trans (support_bound Z x hx)

omit [DecidableEq L] [∀ l, Fintype (H l)] in
theorem productVector_smul (c : L → ℂ) (x : ∀ l, H l → ℂ) :
    productVector (fun l => c l • x l) = (∏ l, c l) • productVector x := by
  ext a
  simp only [productVector, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- The support bound extends to arbitrary product vectors by their actual
squared norms. A zero local vector contributes exactly zero. -/
theorem product_score_unnormalized (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (x : ∀ l, H l → ℂ) :
    qform Y (productVector x) ≤ support Y * ∏ l, vecSq (x l) := by
  by_cases hz : ∃ l, vecSq (x l) = 0
  · obtain ⟨l, hl⟩ := hz
    have hx : x l = 0 := (vecSq_zero_iff _).mp hl
    have hp : productVector x = 0 := by
      ext a
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hx])
    rw [hp]
    simp only [qform, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re]
    exact mul_nonneg (support_nonneg _) (Finset.prod_nonneg fun _ _ => vecSq_nonneg _)
  · have hs (l : L) : 0 < vecSq (x l) :=
      lt_of_le_of_ne (vecSq_nonneg _) (fun he => hz ⟨l, he.symm⟩)
    let r : L → ℝ := fun l => Real.sqrt (vecSq (x l))
    have hr (l : L) : 0 < r l := Real.sqrt_pos.mpr (hs l)
    let z : ∀ l, H l → ℂ := fun l => ((r l)⁻¹ : ℂ) • x l
    have hz (l : L) : vecSq (z l) = 1 := by
      dsimp only [z]
      rw [vecSq_smul, norm_inv, Complex.norm_of_nonneg (hr l).le, inv_pow]
      change (Real.sqrt (vecSq (x l)) ^ 2)⁻¹ * vecSq (x l) = 1
      rw [Real.sq_sqrt (vecSq_nonneg _), inv_mul_cancel₀ (ne_of_gt (hs l))]
    have he : productVector x = ((∏ l, r l : ℝ) : ℂ) • productVector z := by
      rw [Complex.ofReal_prod, ← productVector_smul]
      congr 1
      funext l
      dsimp only [z]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hr l))), one_smul]
    have hp : 0 ≤ ∏ l, r l := Finset.prod_nonneg fun l _ => (hr l).le
    rw [he, qform_smul_vector, Complex.norm_of_nonneg hp, ← Finset.prod_pow]
    have hsquare (l : L) : r l ^ 2 = vecSq (x l) := Real.sq_sqrt (vecSq_nonneg _)
    simp only [hsquare]
    exact (mul_le_mul_of_nonneg_left (support_bound Y z hz)
      (Finset.prod_nonneg fun _ _ => vecSq_nonneg _)).trans_eq (mul_comm _ _)

/-- A product of actual local Gram matrices is bounded by the physical
support, with the exact product of its local traces. -/
theorem productGram_score_le_support (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (X : ∀ l, Matrix (H l) (H l) ℂ) :
    Third.rt (Y * productMatrix (fun l => X l * (X l)ᴴ)) ≤
      support Y * ∏ l, hsSq (X l) := by
  rw [← productMatrix_mul, ← productMatrix_adjoint, gram_sum_rankOne]
  simp only [Matrix.mul_sum, Third.rt, Matrix.trace_sum, Complex.re_sum]
  have he (a : ∀ l, H l) :
      Third.rt (Y * rankOne (fun b => productMatrix X b a)) =
        qform Y (productVector (fun l b => X l b (a l))) := by
    rw [Third.rt, Matrix.trace_mul_comm]
    exact trace_rankOne_mul _ _
  change (∑ a, Third.rt (Y * rankOne (fun b => productMatrix X b a))) ≤ _
  simp only [he]
  calc
    _ ≤ ∑ a : ∀ l, H l, support Y * ∏ l, vecSq (fun b => X l b (a l)) :=
      Finset.sum_le_sum fun _ _ => product_score_unnormalized _ _
    _ = support Y * ∏ l, ∑ a, vecSq (fun b => X l b a) := by
      rw [← Finset.mul_sum]
      exact congrArg (fun t : ℝ => support Y * t)
        (Fintype.prod_sum (fun l a => vecSq (fun b => X l b a))).symm
    _ = _ := by simp only [sum_vecSq_columns]

/-- The paired local vector is exactly the conjugate column vectorization
of the product of its local coefficient matrices. -/
theorem paired_product_qform (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (x : ∀ l, H l × H l → ℂ) :
    qform (localTensor Y Yᵀ) (productVector x) =
      Third.rt ((productMatrix (fun l => matrixOfVector (x l)))ᴴ * Y *
        productMatrix (fun l => matrixOfVector (x l)) * Y) := by
  let X := productMatrix (fun l => matrixOfVector (x l))
  have he : productVector x = (star (Matrix.vec X)) ∘ pairEquiv := by
    ext a
    simp only [productVector, Function.comp_apply, Pi.star_apply, Matrix.vec,
      X, productMatrix, matrixOfVector, pairEquiv, star_prod, star_star]
    rfl
  change qform ((Y ⊗ₖ Yᵀ).submatrix pairEquiv pairEquiv) (productVector x) = _
  rw [he]
  refine (RepetitionFiniteAssembly.qform_submatrix_equiv pairEquiv
    (Y ⊗ₖ Yᵀ) (star (Matrix.vec X))).trans ?_
  have ht := qform_transpose_star (Y ⊗ₖ Yᵀ)ᵀ (Matrix.vec X)
  rw [Matrix.transpose_transpose] at ht
  rw [ht, ← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose,
    RepetitionCovariance.qform_kronecker_vec, Matrix.transpose_transpose]

/-- The Hilbert--Schmidt norm after left multiplication by a Hermitian
operator is the actual Gram-state expectation of its square. -/
theorem hsSq_mul_hermitian (Y X : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : Y.IsHermitian) :
    hsSq (Y * X) = Third.rt ((Y * Y) * (X * Xᴴ)) := by
  simp only [hsSq, Matrix.conjTranspose_mul, hY.eq, Third.rt]
  calc
    (Y * X * (Xᴴ * Y)).trace.re = ((Y * (X * Xᴴ)) * Y).trace.re := by
      simp only [Matrix.mul_assoc]
    _ = _ := congrArg Complex.re (Matrix.trace_mul_cycle Y (X * Xᴴ) Y)

/-- A direct Hilbert--Schmidt Cauchy bound for the actual paired product
vector. Both remaining terms are physical product Gram-state scores. -/
theorem paired_product_score_le_square (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : Y.IsHermitian) (x : ∀ l, H l × H l → ℂ)
    (hx : ∀ l, vecSq (x l) = 1) :
    qform (localTensor Y Yᵀ) (productVector x) ≤ support (Y * Y) := by
  let Xl : ∀ l, Matrix (H l) (H l) ℂ := fun l => matrixOfVector (x l)
  let X := productMatrix Xl
  have hnorm (l : L) : hsSq (Xl l) = 1 := (matrixOfVector_hsSq (x l)).trans (hx l)
  have hleft : hsSq (Y * X) ≤ support (Y * Y) := by
    rw [hsSq_mul_hermitian Y X hY]
    change Third.rt ((Y * Y) * (productMatrix Xl * (productMatrix Xl)ᴴ)) ≤ _
    rw [productMatrix_adjoint, productMatrix_mul]
    have hb := productGram_score_le_support (Y * Y) Xl
    simpa only [hnorm, Finset.prod_const_one, mul_one] using hb
  have hright : hsSq (X * Y) ≤ support (Y * Y) := by
    rw [← hsSq_adjoint (X * Y), Matrix.conjTranspose_mul, hY.eq,
      hsSq_mul_hermitian Y Xᴴ hY]
    change Third.rt ((Y * Y) * ((productMatrix Xl)ᴴ * (productMatrix Xl)ᴴᴴ)) ≤ _
    rw [productMatrix_adjoint, productMatrix_adjoint, productMatrix_mul]
    have hb := productGram_score_le_support (Y * Y) (fun l => (Xl l)ᴴ)
    simpa only [hsSq_adjoint, hnorm, Finset.prod_const_one, mul_one] using hb
  have hc := Third.trace_cauchy (Y * X) (X * Y)
  change ‖((Y * X) * (X * Y)ᴴ).trace‖ ^ 2 ≤ hsSq (Y * X) * hsSq (X * Y) at hc
  have hh : ‖((Y * X) * (X * Y)ᴴ).trace‖ ≤ support (Y * Y) := by
    have hb := hc.trans (mul_le_mul hleft hright (hsSq_nonneg _) (support_nonneg _))
    nlinarith [norm_nonneg (((Y * X) * (X * Y)ᴴ).trace), support_nonneg (Y * Y)]
  have he : Third.rt (Xᴴ * Y * X * Y) = Third.rt ((Y * X) * (X * Y)ᴴ) := by
    simp only [Third.rt, Matrix.conjTranspose_mul, hY.eq]
    calc
      (Xᴴ * Y * X * Y).trace.re = (Xᴴ * ((Y * X) * Y)).trace.re := by
        simp only [Matrix.mul_assoc]
      _ = (((Y * X) * Y) * Xᴴ).trace.re :=
        congrArg Complex.re (Matrix.trace_mul_comm _ _)
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [paired_product_qform]
  change Third.rt (Xᴴ * Y * X * Y) ≤ _
  rw [he]
  exact (Complex.re_le_norm _).trans hh

/-- The conjugate-pair support is controlled by the original operator's
square, for every positive operator and complex local laboratory space. -/
theorem support_pair_le_square (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) : support (localTensor Y Yᵀ) ≤ support (Y * Y) := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro r (rfl | ⟨x, hx, rfl⟩)
  · exact support_nonneg _
  · exact paired_product_score_le_square Y hY.posSemidef.isHermitian x hx

variable [∀ l, DecidableEq (H l)]

/-- The actual square of an effect lies below that effect. -/
theorem effect_square_le (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) : M * M ≤ M := by
  have hc : Commute M (1 - M) := by
    change M * (1 - M) = (1 - M) * M
    simp only [mul_sub, sub_mul, mul_one, one_mul]
  have hp := Commute.mul_nonneg hM0 (sub_nonneg.mpr hM1) hc
  exact sub_nonneg.mp (by simpa only [mul_sub, mul_one] using hp)

/-- The physical two-copy conjugate score of an effect is at most its
single-copy separable support. -/
theorem support_pair_le_effect (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    support (localTensor M Mᵀ) ≤ support M :=
  (support_pair_le_square M hM0).trans (support_mono (effect_square_le M hM0 hM1))

private theorem qform_one (v : (∀ l, H l) → ℂ) :
    qform (1 : Matrix (∀ l, H l) (∀ l, H l) ℂ) v = vecSq v := by
  rw [qform, Matrix.one_mulVec, vecSq_eq_dot]

omit [∀ l, DecidableEq (H l)] in
private theorem qform_real_smul (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (c : ℝ) (v : (∀ l, H l) → ℂ) : qform (c • Y) v = c * qform Y v := by
  simp [qform, Matrix.smul_mulVec, dotProduct_smul]

/-- The identity support never exceeds one, including empty local spaces. -/
theorem support_one_le :
    support (1 : Matrix (∀ l, H l) (∀ l, H l) ℂ) ≤ 1 := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro r (rfl | ⟨x, hx, rfl⟩)
  · norm_num
  · simp only [qform_one, vecSq_productVector, hx, Finset.prod_const_one, le_refl]

/-- Every operator bounded above by the identity has support at most one. -/
theorem support_effect_le_one (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM1 : M ≤ 1) : support M ≤ 1 :=
  (support_mono hM1).trans support_one_le

/-- The actual moment-generating observable has the expected affine support
upper bound for every nonnegative real coefficient. -/
theorem support_affine_le (M : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (c : ℝ) (hc : 0 ≤ c) : support (1 + c • M) ≤ 1 + c * support M := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro r (rfl | ⟨x, hx, rfl⟩)
  · exact add_nonneg zero_le_one (mul_nonneg hc (support_nonneg _))
  · rw [qform_add, qform_one, vecSq_productVector, qform_real_smul]
    simp only [hx, Finset.prod_const_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (support_bound M x hx) hc)

/-- Products of arbitrary actual local density matrices obey the same
physical support bound. Their Gram factors are constructed positive roots. -/
theorem product_density_score_le_support (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (D : ∀ l, Matrix (H l) (H l) ℂ) (hD : ∀ l, 0 ≤ D l)
    (htrace : ∀ l, (D l).trace = 1) :
    Third.rt (Y * productMatrix D) ≤ support Y := by
  have he (l : L) : CFC.sqrt (D l) * (CFC.sqrt (D l))ᴴ = D l := by
    rw [(CFC.sqrt_nonneg (D l)).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ (hD l)
  have hs (l : L) : hsSq (CFC.sqrt (D l)) = 1 := by
    rw [hsSq, he, Third.rt, htrace]
    rfl
  have hb := productGram_score_le_support Y (fun l => CFC.sqrt (D l))
  simpa only [he, hs, Finset.prod_const_one, mul_one] using hb

end Laboratories
#print axioms productGram_score_le_support
#print axioms support_pair_le_square
#print axioms effect_square_le
#print axioms support_pair_le_effect
#print axioms support_affine_le
#print axioms product_density_score_le_support

end Extensions.RepetitionEffectBound
