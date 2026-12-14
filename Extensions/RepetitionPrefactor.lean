import Extensions.RepetitionSquareRoot

/-!
# The covariance prefactor for actual regrouped tensor powers

The proof uses literal copies of the input operator, regrouped by laboratory,
and actual local finite ensembles. It derives the prefactor from the covariance
square-root comparison and the genuine local Hilbert--Schmidt variational norm.
-/

noncomputable section

namespace Extensions.RepetitionPrefactor

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {L K : Type} [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K]
    {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- Exchange the copy and laboratory indices without changing any local basis. -/
def regroupEquiv : (∀ l, K → H l) ≃ (K → ∀ l, H l) where
  toFun x i l := x l i
  invFun x l i := x i l
  left_inv _ := rfl
  right_inv _ := rfl

/-- The literal matrix of the copies of `Ω`, with all copies at each laboratory
grouped together. -/
def copies (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ :=
  fun x y => ∏ i, Ω (fun l => x l i) (fun l => y l i)

omit [Fintype L] [DecidableEq L] [DecidableEq K]
  [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)] in
theorem copies_eq_submatrix (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    copies (K := K) Ω =
      (RepetitionPolar.productMatrix (fun _ : K => Ω)).submatrix
        (regroupEquiv (K := K) (H := H)) (regroupEquiv (K := K) (H := H)) := rfl

/-- Regrouping preserves the positivity of the actual tensor-power operator. -/
theorem copies_nonneg (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω) :
    0 ≤ copies (K := K) Ω := by
  rw [copies_eq_submatrix]
  have h := (RepetitionPolar.productMatrix_nonneg (fun _ : K => Ω) (fun _ => hΩ)).posSemidef
  exact (h.submatrix _).nonneg

omit [DecidableEq L] [DecidableEq K]
  [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)] in
theorem local_powers_eq_submatrix (X : ∀ l, Matrix (H l) (H l) ℂ) :
    RepetitionPolar.productMatrix (fun l =>
      RepetitionPolar.productMatrix (fun _ : K => X l)) =
      (RepetitionPolar.productMatrix (fun _ : K => RepetitionPolar.productMatrix X)).submatrix
        (regroupEquiv (K := K) (H := H)) (regroupEquiv (K := K) (H := H)) := by
  ext x y
  change (∏ l, ∏ i, X l (x l i) (y l i)) = ∏ i, ∏ l, X l (x l i) (y l i)
  exact Finset.prod_comm

omit [∀ l, DecidableEq (H l)] in
/-- The trace against local tensor powers is the exact power of the one-copy
trace. This checks the actual copy/laboratory regrouping. -/
theorem trace_copies_local_powers
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (X : ∀ l, Matrix (H l) (H l) ℂ) :
    (copies (K := K) Ω * RepetitionPolar.productMatrix (fun l =>
      RepetitionPolar.productMatrix (fun _ : K => X l))).trace =
      (Ω * RepetitionPolar.productMatrix X).trace ^ Fintype.card K := by
  rw [copies_eq_submatrix, local_powers_eq_submatrix, Matrix.submatrix_mul_equiv,
    RepetitionPolar.productMatrix_mul]
  have ht (M : Matrix (K → ∀ l, H l) (K → ∀ l, H l) ℂ) :
      (M.submatrix (regroupEquiv (K := K) (H := H))
        (regroupEquiv (K := K) (H := H))).trace = M.trace := by
    exact (regroupEquiv (K := K) (H := H)).sum_comp (fun x => M x x)
  rw [ht, RepetitionPolar.productMatrix_trace]
  simp

section Purification

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Literal copies of an arbitrary rectangular purification matrix. -/
def copiesPurification (T : Matrix (∀ l, H l) R ℂ) :
    Matrix (∀ l, K → H l) (K → R) ℂ :=
  fun x r => ∏ i, T (fun l => x l i) (r i)

omit [Fintype L] [DecidableEq L] [∀ l, Fintype (H l)]
  [∀ l, DecidableEq (H l)] [DecidableEq R] in
/-- The copied rectangular matrix purifies the copied operator exactly. -/
theorem copiesPurification_gram (T : Matrix (∀ l, H l) R ℂ) :
    copiesPurification (K := K) T * (copiesPurification (K := K) T)ᴴ =
      copies (K := K) (T * Tᴴ) := by
  ext x y
  simp only [copiesPurification, copies, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i r =>
    T (fun l => x l i) r * starRingEnd ℂ (T (fun l => y l i) r))).symm

omit [∀ l, DecidableEq (H l)] in
/-- The quadratic-form expression in `tn:prefactor` is the actual copied trace.
Column vectorization explicitly places the auxiliary index first. -/
theorem copiesPurification_qform (T : Matrix (∀ l, H l) R ℂ)
    (W : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ) :
    RepetitionGram.qform ((1 : Matrix (K → R) (K → R) ℂ) ⊗ₖ W)
      (Matrix.vec (copiesPurification (K := K) T)) =
      Third.rt (copies (K := K) (T * Tᴴ) * W) := by
  rw [RepetitionCovariance.qform_kronecker_vec, Matrix.transpose_one, mul_one,
    Third.rt, Matrix.trace_mul_cycle, copiesPurification_gram]
  rfl

end Purification

/-- A normalized density has a Hilbert--Schmidt unit positive square root. -/
theorem sqrt_density_hs {J : Type} [Fintype J] [DecidableEq J]
    (σ : Matrix J J ℂ) (hσ : 0 ≤ σ) (htr : σ.trace = 1) :
    RepetitionPolar.hsSq (CFC.sqrt σ) = 1 := by
  rw [RepetitionPolar.hsSq, (CFC.sqrt_nonneg σ).posSemidef.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self σ hσ, Third.rt, htr]
  rfl

/-- Every actual tuple of one-site densities gives the required copy-score
bound, using the paper's genuine variational norm. -/
theorem density_power_score_bound
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω)
    (σ : ∀ l, Matrix (H l) (H l) ℂ) (hσ : ∀ l, 0 ≤ σ l)
    (htr : ∀ l, (σ l).trace = 1) :
    Third.rt (copies (K := K) Ω * RepetitionPolar.productMatrix (fun l =>
      RepetitionPolar.productMatrix (fun _ : K => CFC.sqrt (σ l)))) ≤
      RepetitionPolar.positiveLocalNorm Ω ^ Fintype.card K := by
  have hnorm := RepetitionPolar.trace_productMatrix_le Ω hΩ (fun l => CFC.sqrt (σ l))
  simp only [sqrt_density_hs _ (hσ _) (htr _), Real.sqrt_one, Finset.prod_const_one,
    mul_one] at hnorm
  rw [Third.rt, trace_copies_local_powers]
  exact (Complex.re_le_norm _).trans (by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm _)

section ProductAlgebra

variable {M : Type} [Fintype M] [DecidableEq M] {V : M → Type}

private theorem productMatrix_update_apply
    (X : ∀ l, Matrix (V l) (V l) ℂ) (l : M) (A : Matrix (V l) (V l) ℂ)
    (x y : ∀ l, V l) :
    RepetitionPolar.productMatrix (Function.update X l A) x y =
      A (x l) (y l) * ∏ j ∈ Finset.univ.erase l, X j (x j) (y j) := by
  rw [RepetitionPolar.productMatrix, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem productMatrix_update_sub
    (X : ∀ l, Matrix (V l) (V l) ℂ) (l : M) (A : Matrix (V l) (V l) ℂ) :
    RepetitionPolar.productMatrix (Function.update X l A) - RepetitionPolar.productMatrix X =
      RepetitionPolar.productMatrix (Function.update X l (A - X l)) := by
  ext x y
  rw [Matrix.sub_apply, productMatrix_update_apply, productMatrix_update_apply]
  have he : RepetitionPolar.productMatrix X x y =
      X l (x l) (y l) * ∏ j ∈ Finset.univ.erase l, X j (x j) (y j) := by
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ l)).symm
  rw [he, Matrix.sub_apply, sub_mul]

omit [DecidableEq M] in
/-- Positive real scalar factors pull out of an arbitrary local matrix tensor. -/
theorem productMatrix_smul_real (c : M → ℝ) (X : ∀ l, Matrix (V l) (V l) ℂ) :
    RepetitionPolar.productMatrix (fun l => c l • X l) =
      (∏ l, c l) • RepetitionPolar.productMatrix X := by
  ext x y
  simp only [RepetitionPolar.productMatrix, Matrix.smul_apply, Complex.real_smul,
    Finset.prod_mul_distrib, Complex.ofReal_prod]

/-- The literal tensor product distributes over a different finite ensemble
alphabet at each laboratory. -/
theorem productMatrix_mixture {E : M → Type} [∀ l, Fintype (E l)]
    (p : ∀ l, E l → ℝ) (X : ∀ l, E l → Matrix (V l) (V l) ℂ) :
    RepetitionPolar.productMatrix (fun l => ∑ s, p l s • X l s) =
      ∑ s : ∀ l, E l, (∏ l, p l (s l)) •
        RepetitionPolar.productMatrix (fun l => X l (s l)) := by
  ext x y
  simp only [RepetitionPolar.productMatrix, Matrix.sum_apply, Matrix.smul_apply,
    Complex.real_smul, Complex.ofReal_prod]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact Finset.prod_mul_distrib

variable [∀ l, Fintype (V l)] [∀ l, DecidableEq (V l)]

private theorem productMatrix_update_mono
    (X : ∀ l, Matrix (V l) (V l) ℂ) (hX : ∀ l, 0 ≤ X l)
    (l : M) (A : Matrix (V l) (V l) ℂ) (h : X l ≤ A) :
    RepetitionPolar.productMatrix X ≤ RepetitionPolar.productMatrix (Function.update X l A) := by
  apply Matrix.le_iff.mpr
  rw [productMatrix_update_sub]
  apply (RepetitionPolar.productMatrix_nonneg _ ?_).posSemidef
  intro j
  by_cases hj : j = l
  · subst j
    simpa only [Function.update_self] using (Matrix.le_iff.mp h).nonneg
  · rw [Function.update_of_ne hj]
    exact hX j

/-- Componentwise Loewner bounds between positive local matrices imply the
Loewner bound for their actual tensor products. -/
theorem productMatrix_mono (X Y : ∀ l, Matrix (V l) (V l) ℂ)
    (hX : ∀ l, 0 ≤ X l) (hXY : ∀ l, X l ≤ Y l) :
    RepetitionPolar.productMatrix X ≤ RepetitionPolar.productMatrix Y := by
  classical
  let mix (s : Finset M) (l : M) := if l ∈ s then Y l else X l
  have hmix (s : Finset M) (l : M) : 0 ≤ mix s l := by
    dsimp only [mix]
    split_ifs
    · exact (hX l).trans (hXY l)
    · exact hX l
  have h (s : Finset M) :
      RepetitionPolar.productMatrix X ≤ RepetitionPolar.productMatrix (mix s) := by
    induction s using Finset.induction_on with
    | empty => simp only [mix, Finset.notMem_empty, if_false, le_refl]
    | @insert l s hls ih =>
      have he : mix (insert l s) = Function.update (mix s) l (Y l) := by
        funext j
        by_cases hj : j = l
        · subst j
          simp only [mix, Finset.mem_insert_self, if_true, Function.update_self]
        · simp only [mix, Finset.mem_insert, hj, false_or, Function.update_of_ne hj]
      rw [he]
      apply ih.trans (productMatrix_update_mono (mix s) (hmix s) l (Y l) ?_)
      simpa only [mix, hls, if_false] using hXY l
  simpa only [mix, Finset.mem_univ, if_true] using h Finset.univ

end ProductAlgebra

section FiniteEnsembles

variable {E : L → Type} [∀ l, Fintype (E l)]

/-- Averaging any actual finite local density ensembles preserves the
one-copy-norm-to-copy-score bound. The ensemble alphabets may differ. -/
theorem mixture_density_power_score_bound
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω)
    (p : ∀ l, E l → ℝ) (hp : ∀ l s, 0 ≤ p l s) (hsum : ∀ l, ∑ s, p l s = 1)
    (σ : ∀ l, E l → Matrix (H l) (H l) ℂ)
    (hσ : ∀ l s, 0 ≤ σ l s) (htr : ∀ l s, (σ l s).trace = 1) :
    Third.rt (copies (K := K) Ω * RepetitionPolar.productMatrix (fun l =>
      ∑ s, p l s • RepetitionPolar.productMatrix (fun _ : K => CFC.sqrt (σ l s)))) ≤
      RepetitionPolar.positiveLocalNorm Ω ^ Fintype.card K := by
  classical
  have hw : (∑ s : ∀ l, E l, ∏ l, p l (s l)) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [hsum, Finset.prod_const_one]
  have he :
      Third.rt (copies (K := K) Ω * RepetitionPolar.productMatrix (fun l =>
        ∑ s, p l s • RepetitionPolar.productMatrix (fun _ : K => CFC.sqrt (σ l s)))) =
      ∑ s : ∀ l, E l, (∏ l, p l (s l)) *
        Third.rt (copies (K := K) Ω * RepetitionPolar.productMatrix (fun l =>
          RepetitionPolar.productMatrix (fun _ : K => CFC.sqrt (σ l (s l))))) := by
    rw [productMatrix_mixture]
    simp only [Matrix.mul_sum, Third.rt, Matrix.trace_sum, Complex.re_sum,
      mul_smul_comm, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [he]
  calc
    _ ≤ ∑ s : ∀ l, E l, (∏ l, p l (s l)) *
        (RepetitionPolar.positiveLocalNorm Ω ^ Fintype.card K) := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left
        (density_power_score_bound Ω hΩ (fun l => σ l (s l))
          (fun l => hσ l (s l)) (fun l => htr l (s l)))
        (Finset.prod_nonneg fun l _ => hp l (s l))
    _ = _ := by rw [← Finset.sum_mul, hw, one_mul]

/-- The complete finite-ensemble covariance prefactor (`tn:prefactor`): all
local covariance square-root bounds, tensor-order bounds, mixture expansion,
and the one-copy variational bound are derived from the displayed actual
matrix hypotheses. No final scalar prefactor is assumed. -/
theorem covariance_prefactor
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω)
    (p : ∀ l, E l → ℝ) (hp : ∀ l s, 0 ≤ p l s) (hsum : ∀ l, ∑ s, p l s = 1)
    (σ : ∀ l, E l → Matrix (H l) (H l) ℂ)
    (hσ : ∀ l s, 0 ≤ σ l s) (htr : ∀ l s, (σ l s).trace = 1)
    (D : ∀ l, Matrix (K → H l) (K → H l) ℂ) (hD : ∀ l, (D l).PosDef)
    (C : L → ℝ) (hC : ∀ l, 0 ≤ C l)
    (hcomm : ∀ l s, Commute (D l)
      (RepetitionPolar.productMatrix (fun _ : K => σ l s)))
    (hdom : ∀ l s, RepetitionPolar.productMatrix (fun _ : K => σ l s) ≤ C l • D l)
    (hbary : ∀ l, ∑ s, p l s • RepetitionPolar.productMatrix (fun _ : K => σ l s) = D l) :
    Third.rt (copies (K := K) Ω * RepetitionPolar.productMatrix (fun l => CFC.sqrt (D l))) ≤
      RepetitionPolar.positiveLocalNorm Ω ^ Fintype.card K * ∏ l, Real.sqrt (C l) := by
  classical
  let B (l : L) := ∑ s, p l s •
    RepetitionPolar.productMatrix (fun _ : K => CFC.sqrt (σ l s))
  have hl (l : L) : CFC.sqrt (D l) ≤ Real.sqrt (C l) • B l :=
    RepetitionSquareRoot.mixture_tensorPower_sqrt_comparison
      (p l) (hp l) (D l) (σ l) (C l) (hD l) (hσ l) (hC l)
      (hcomm l) (hdom l) (hbary l)
  have ht := productMatrix_mono (fun l => CFC.sqrt (D l))
    (fun l => Real.sqrt (C l) • B l) (fun l => CFC.sqrt_nonneg (D l)) hl
  rw [productMatrix_smul_real] at ht
  have htrace := Third.tr_mono (copies_nonneg Ω hΩ) ht
  have he :
      Third.rt (copies (K := K) Ω * ((∏ l, Real.sqrt (C l)) •
        RepetitionPolar.productMatrix B)) =
      (∏ l, Real.sqrt (C l)) * Third.rt (copies (K := K) Ω *
        RepetitionPolar.productMatrix B) := by
    simp only [Third.rt, mul_smul_comm, Matrix.trace_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [he] at htrace
  have hm := mixture_density_power_score_bound (K := K) Ω hΩ p hp hsum σ hσ htr
  have hc : 0 ≤ ∏ l, Real.sqrt (C l) := Finset.prod_nonneg fun l _ => Real.sqrt_nonneg _
  exact htrace.trans ((mul_le_mul_of_nonneg_left hm hc).trans_eq (mul_comm _ _))

/-- The same prefactor with an actual unnormalized rectangular purification,
including the quadratic-form identity and the copied purification internally. -/
theorem purification_covariance_prefactor {R : Type} [Fintype R] [DecidableEq R]
    (T : Matrix (∀ l, H l) R ℂ)
    (p : ∀ l, E l → ℝ) (hp : ∀ l s, 0 ≤ p l s) (hsum : ∀ l, ∑ s, p l s = 1)
    (σ : ∀ l, E l → Matrix (H l) (H l) ℂ)
    (hσ : ∀ l s, 0 ≤ σ l s) (htr : ∀ l s, (σ l s).trace = 1)
    (D : ∀ l, Matrix (K → H l) (K → H l) ℂ) (hD : ∀ l, (D l).PosDef)
    (C : L → ℝ) (hC : ∀ l, 0 ≤ C l)
    (hcomm : ∀ l s, Commute (D l)
      (RepetitionPolar.productMatrix (fun _ : K => σ l s)))
    (hdom : ∀ l s, RepetitionPolar.productMatrix (fun _ : K => σ l s) ≤ C l • D l)
    (hbary : ∀ l, ∑ s, p l s • RepetitionPolar.productMatrix (fun _ : K => σ l s) = D l) :
    RepetitionGram.qform ((1 : Matrix (K → R) (K → R) ℂ) ⊗ₖ
      RepetitionPolar.productMatrix (fun l => CFC.sqrt (D l)))
      (Matrix.vec (copiesPurification (K := K) T)) ≤
      RepetitionPolar.positiveLocalNorm (T * Tᴴ) ^ Fintype.card K *
        ∏ l, Real.sqrt (C l) := by
  rw [copiesPurification_qform]
  exact covariance_prefactor (T * Tᴴ) (Matrix.posSemidef_self_mul_conjTranspose T).nonneg
    p hp hsum σ hσ htr D hD C hC hcomm hdom hbary

end FiniteEnsembles

#print axioms trace_copies_local_powers
#print axioms productMatrix_mono
#print axioms mixture_density_power_score_bound
#print axioms covariance_prefactor
#print axioms copiesPurification_qform
#print axioms purification_covariance_prefactor

end Extensions.RepetitionPrefactor
