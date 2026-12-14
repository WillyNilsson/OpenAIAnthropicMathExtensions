import Extensions.RepetitionCovariance
import Extensions.ObservationTensorInvariant
import Extensions.ObservationPermutation
import Extensions.RepetitionSymmetric
import Extensions.RepetitionHaarMoment
import Extensions.RepetitionSquareRoot
import Extensions.RepetitionPrefactor

/-!
# Actual partial traces for the universal repetition covariance

The paired physical/purifying coordinates are literal finite functions.
The identities below supply the matrix map used in the covariance construction.
-/

noncomputable section
namespace Extensions.RepetitionUniversal

open Matrix Finset ObservationTensorInvariant
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {I A B : Type} [Fintype I] [Fintype B]

/-- Separate physical and purifying words, without a hidden tensor convention. -/
def pairWords : ((I → A) × (I → B)) ≃ (I → A × B) where
  toFun x i := (x.1 i, x.2 i)
  invFun x := (fun i => (x i).1, fun i => (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Trace every purifying coordinate, retaining all physical coordinates. -/
def reduceCopies (M : Matrix (I → A × B) (I → A × B) ℂ) :
    Matrix (I → A) (I → A) ℂ :=
  fun x y => ∑ z : I → B, M (fun i => (x i, z i)) (fun i => (y i, z i))

theorem reduceCopies_eq_sum (M : Matrix (I → A × B) (I → A × B) ℂ) :
    reduceCopies M = ∑ z : I → B,
      M.submatrix (fun x i => (x i, z i)) (fun x i => (x i, z i)) := by
  ext x y
  simp only [reduceCopies, Matrix.sum_apply, Matrix.submatrix_apply]

theorem reduceCopies_add (M N : Matrix (I → A × B) (I → A × B) ℂ) :
    reduceCopies (M + N) = reduceCopies M + reduceCopies N := by
  ext x y
  simp [reduceCopies, Finset.sum_add_distrib]

theorem reduceCopies_sub (M N : Matrix (I → A × B) (I → A × B) ℂ) :
    reduceCopies (M - N) = reduceCopies M - reduceCopies N := by
  ext x y
  simp [reduceCopies, Finset.sum_sub_distrib]

theorem reduceCopies_smul (c : ℂ) (M : Matrix (I → A × B) (I → A × B) ℂ) :
    reduceCopies (c • M) = c • reduceCopies M := by
  ext x y
  simp [reduceCopies, Finset.mul_sum]

theorem reduceCopies_real_smul (c : ℝ)
    (M : Matrix (I → A × B) (I → A × B) ℂ) :
    reduceCopies (c • M) = c • reduceCopies M := by
  ext x y
  simp [reduceCopies, Finset.smul_sum]

theorem reduceCopies_sum {F : Type} [Fintype F]
    (M : F → Matrix (I → A × B) (I → A × B) ℂ) :
    reduceCopies (∑ f, M f) = ∑ f, reduceCopies (M f) := by
  ext x y
  simp only [reduceCopies, Matrix.sum_apply]
  exact Finset.sum_comm

theorem reduceCopies_nonneg (M : Matrix (I → A × B) (I → A × B) ℂ)
    (hM : 0 ≤ M) : 0 ≤ reduceCopies M := by
  rw [reduceCopies_eq_sum]
  exact Finset.sum_nonneg fun z _ =>
    (hM.posSemidef.submatrix (fun (x : I → A) i => (x i, z i))).nonneg

theorem reduceCopies_mono {M N : Matrix (I → A × B) (I → A × B) ℂ}
    (h : M ≤ N) : reduceCopies M ≤ reduceCopies N := by
  have hh := reduceCopies_nonneg (N - M) (sub_nonneg.mpr h)
  rw [reduceCopies_sub] at hh
  exact sub_nonneg.mp hh

theorem reduceCopies_transpose (M : Matrix (I → A × B) (I → A × B) ℂ) :
    reduceCopies Mᵀ = (reduceCopies M)ᵀ := by
  rfl

theorem reduceCopies_trace [Fintype A] (M : Matrix (I → A × B) (I → A × B) ℂ) :
    (reduceCopies M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, reduceCopies]
  calc
    _ = ∑ p : (I → A) × (I → B), M (pairWords p) (pairWords p) :=
      (Fintype.sum_prod_type (fun p : (I → A) × (I → B) =>
        M (pairWords p) (pairWords p))).symm
    _ = _ := Fintype.sum_equiv pairWords (fun x => M (pairWords x) (pairWords x))
      (fun x => M x x) (fun _ => rfl)

/-- Reduction of a literal tensor power equals the tensor power of its reduction. -/
theorem reduceCopies_tensorPower (M : Matrix (A × B) (A × B) ℂ) :
    reduceCopies (tensorPower (I := I) M) =
      tensorPower (ObservationPermutation.partialTrace M) := by
  ext x y
  simp only [reduceCopies, tensorPower, ObservationPermutation.partialTrace]
  exact (Fintype.prod_sum (fun i b => M (x i, b) (y i, b))).symm

/-- The coefficient after tracing a permutation is its literal purifying trace. -/
theorem reduceCopies_copyPerm (π : Equiv.Perm I) :
    reduceCopies (copyPerm (H := A × B) π) =
      (copyPerm (H := B) π).trace • copyPerm (H := A) π := by
  classical
  ext x y
  have he (z : I → B) :
      (fun i => (x i, z i)) = (fun i => (y (π i), z (π i))) ↔
        (x = fun i => y (π i)) ∧ (z = fun i => z (π i)) := by
    simp only [funext_iff, Prod.mk.injEq, forall_and]
  simp only [reduceCopies, copyPerm, he, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag]
  by_cases hx : x = fun i => y (π i)
  · simp only [hx, true_and, if_true, mul_one]
  · simp only [hx, false_and, if_false, Finset.sum_const_zero, mul_zero]

theorem partialTrace_nonneg (M : Matrix (A × B) (A × B) ℂ)
    (hM : 0 ≤ M) : 0 ≤ ObservationPermutation.partialTrace M := by
  have he : ObservationPermutation.partialTrace M =
      ∑ b : B, M.submatrix (fun a => (a, b)) (fun a => (a, b)) := by
    ext a a'
    simp only [ObservationPermutation.partialTrace, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [he]
  exact Finset.sum_nonneg fun b _ =>
    (hM.posSemidef.submatrix (fun a : A => (a, b))).nonneg

theorem partialTrace_trace [Fintype A] (M : Matrix (A × B) (A × B) ℂ) :
    (ObservationPermutation.partialTrace M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, ObservationPermutation.partialTrace]
  exact (Fintype.sum_prod_type (fun p : A × B => M p p)).symm

/-- A reduced pure vector is an actual positive local matrix. -/
def reducedVector (u : A × B → ℂ) : Matrix A A ℂ :=
  ObservationPermutation.partialTrace (Matrix.vecMulVec u (star u))

theorem reducedVector_nonneg [Fintype A] (u : A × B → ℂ) : 0 ≤ reducedVector u :=
  partialTrace_nonneg _ (Matrix.posSemidef_vecMulVec_self_star u).nonneg

theorem reducedVector_trace [Fintype A] (u : A × B → ℂ) :
    (reducedVector u).trace = star u ⬝ᵥ u := by
  rw [reducedVector, partialTrace_trace, Matrix.trace_vecMulVec, dotProduct_comm]

theorem reducedVector_density [Fintype A] (u : A × B → ℂ)
    (hu : star u ⬝ᵥ u = 1) :
    0 ≤ reducedVector u ∧ (reducedVector u).trace = 1 :=
  ⟨reducedVector_nonneg u, (reducedVector_trace u).trans hu⟩

/-- Literal tensor powers of pure-vector projectors. -/
theorem tensorPower_rankOne (u : A → ℂ) :
    tensorPower (I := I) (Matrix.vecMulVec u (star u)) =
      Matrix.vecMulVec (fun x : I → A => ∏ i, u (x i))
        (star (fun x : I → A => ∏ i, u (x i))) := by
  ext x y
  simp only [tensorPower, Matrix.vecMulVec_apply, Pi.star_apply,
    Finset.prod_mul_distrib, star_prod]

/-- A concrete purification supplied by the actual positive matrix square root. -/
def sqrtPurification [Fintype A] (σ : Matrix A A ℂ) : A × A → ℂ :=
  fun p => CFC.sqrt σ p.1 p.2

theorem reduced_sqrtPurification [Fintype A] (σ : Matrix A A ℂ) (hσ : 0 ≤ σ) :
    reducedVector (sqrtPurification σ) = σ := by
  have hs : (CFC.sqrt σ).IsHermitian := (CFC.sqrt_nonneg σ).posSemidef.isHermitian
  have he : CFC.sqrt σ * (CFC.sqrt σ)ᴴ = σ := by
    rw [hs.eq]
    exact CFC.sqrt_mul_sqrt_self σ hσ
  ext a b
  have hh := congrArg (fun M : Matrix A A ℂ => M a b) he
  simpa only [reducedVector, sqrtPurification, ObservationPermutation.partialTrace,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply] using hh

theorem sqrtPurification_normalized [Fintype A] (σ : Matrix A A ℂ)
    (hσ : 0 ≤ σ) (htrace : σ.trace = 1) :
    star (sqrtPurification σ) ⬝ᵥ sqrtPurification σ = 1 := by
  rw [← reducedVector_trace, reduced_sqrtPurification σ hσ, htrace]

theorem tensorPower_real_smul (c : ℝ) (M : Matrix A A ℂ) :
    tensorPower (I := I) (c • M) = (c ^ Fintype.card I) • tensorPower (I := I) M := by
  ext x y
  change (∏ i, (c : ℂ) * M (x i) (y i)) =
    ((c ^ Fintype.card I : ℝ) : ℂ) * ∏ i, M (x i) (y i)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Complex.ofReal_pow]

section Covariance

variable (I A : Type) [Fintype I] [Fintype A]

/-- The actual symmetric-subspace dimension, expressed by its projector trace. -/
def covarianceCost : ℝ :=
  (RepetitionSymmetric.symmetricProjector I (A × A)).trace.re

/-- Universal covariance: normalized symmetric projection with all purifiers traced out. -/
def covariance : Matrix (I → A) (I → A) ℂ :=
  (covarianceCost I A)⁻¹ • reduceCopies (RepetitionSymmetric.symmetricProjector I (A × A))

theorem covarianceCost_pos [Nonempty A] : 0 < covarianceCost I A :=
  RepetitionSymmetric.projector_trace_pos

private theorem projector_trace_eq_cost :
    (RepetitionSymmetric.symmetricProjector I (A × A)).trace = (covarianceCost I A : ℂ) := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp
      (RepetitionSymmetric.projector_posSemidef (I := I) (H := A × A)).trace_nonneg).2.symm

theorem covariance_eq_complex_normalization :
    covariance I A = (RepetitionSymmetric.symmetricProjector I (A × A)).trace⁻¹ •
      reduceCopies (RepetitionSymmetric.symmetricProjector I (A × A)) := by
  rw [projector_trace_eq_cost]
  ext x y
  change (((covarianceCost I A)⁻¹ : ℝ) : ℂ) * _ = (covarianceCost I A : ℂ)⁻¹ * _
  rw [Complex.ofReal_inv]

theorem covariance_nonneg : 0 ≤ covariance I A := by
  have hc : 0 ≤ covarianceCost I A := (Complex.nonneg_iff.mp
    (RepetitionSymmetric.projector_posSemidef (I := I) (H := A × A)).trace_nonneg).1
  exact ((reduceCopies_nonneg _ RepetitionSymmetric.projector_nonneg).posSemidef.smul
    (inv_nonneg.mpr hc)).nonneg

theorem covariance_transpose : (covariance I A)ᵀ = covariance I A := by
  rw [covariance, Matrix.transpose_smul, ← reduceCopies_transpose,
    RepetitionSymmetric.projector_transpose]

theorem covariance_trace [Nonempty A] : (covariance I A).trace = 1 := by
  have htr : (RepetitionSymmetric.symmetricProjector I (A × A)).trace =
      (covarianceCost I A : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp
        RepetitionSymmetric.projector_posSemidef.trace_nonneg).2.symm
  rw [covariance, Matrix.trace_smul, reduceCopies_trace, htr]
  change (((covarianceCost I A)⁻¹ : ℝ) : ℂ) * (covarianceCost I A : ℂ) = 1
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (covarianceCost_pos I A))]
  rfl

theorem covariance_rescale [Nonempty A] :
    covarianceCost I A • covariance I A =
      reduceCopies (RepetitionSymmetric.symmetricProjector I (A × A)) := by
  rw [covariance, smul_smul, mul_inv_cancel₀ (ne_of_gt (covarianceCost_pos I A)), one_smul]

/-- Every one-site density's tensor power is dominated, from its actual purification. -/
theorem covariance_domination [Nonempty A] (σ : Matrix A A ℂ)
    (hσ : 0 ≤ σ) (htrace : σ.trace = 1) :
    tensorPower (I := I) σ ≤ covarianceCost I A • covariance I A := by
  have hp := RepetitionSymmetric.tensorVector_rankOne_le_projector (I := I)
    (sqrtPurification σ) (sqrtPurification_normalized σ hσ htrace)
  have hh := reduceCopies_mono hp
  change reduceCopies
      (Matrix.vecMulVec (fun x : I → A × A => ∏ i, sqrtPurification σ (x i))
        (star (fun x : I → A × A => ∏ i, sqrtPurification σ (x i)))) ≤ _ at hh
  rw [← tensorPower_rankOne, reduceCopies_tensorPower] at hh
  change tensorPower (I := I) (reducedVector (sqrtPurification σ)) ≤ _ at hh
  rw [reduced_sqrtPurification σ hσ] at hh
  rw [covariance_rescale]
  exact hh

/-- The constructed covariance commutes with every tensor power, even non-Hermitian ones. -/
theorem covariance_commute (σ : Matrix A A ℂ) :
    Commute (covariance I A) (tensorPower (I := I) σ) := by
  have h : Commute (reduceCopies (RepetitionSymmetric.symmetricProjector I (A × A)))
      (tensorPower (I := I) σ) := by
    rw [RepetitionSymmetric.symmetricProjector, reduceCopies_smul, reduceCopies_sum]
    apply Commute.smul_left
    apply Commute.sum_left
    intro π _
    rw [reduceCopies_copyPerm]
    exact (copyPerm_commute_tensorPower π σ).smul_left _
  exact h.smul_left _

/-- The actual normalization cost grows only polynomially at fixed local dimension. -/
theorem covarianceCost_le_polynomial :
    covarianceCost I A ≤ (Fintype.card I + 1 : ℝ) ^ (Fintype.card A * Fintype.card A) := by
  simpa only [covarianceCost, Fintype.card_prod] using
    RepetitionSymmetric.projector_trace_le_polynomial (I := I) (H := A × A)

/-- The normalization agrees with the exact binomial coefficient in the manuscript. -/
theorem covarianceCost_eq_choose [Nonempty A] :
    covarianceCost I A =
      ((Fintype.card I + Fintype.card A * Fintype.card A - 1).choose
        (Fintype.card A * Fintype.card A - 1) : ℝ) := by
  have h := congrArg Complex.re
    (RepetitionSymmetric.projector_trace_eq_choose_dim (I := I) (H := A × A))
  simpa only [covarianceCost, Fintype.card_prod, Complex.natCast_re] using h

/-- Full rank is derived by applying universal domination to the maximally mixed density. -/
theorem covariance_posDef [Nonempty A] : (covariance I A).PosDef := by
  have hd : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  let σ : Matrix A A ℂ := ((Fintype.card A : ℝ)⁻¹) • (1 : Matrix A A ℂ)
  have hσ : σ.PosDef := (Matrix.PosDef.one (n := A) (R := ℂ)).smul (inv_pos.mpr hd)
  have htrace : σ.trace = 1 := by
    simp only [σ, Matrix.trace_smul, Matrix.trace_one]
    change (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) * (Fintype.card A : ℂ) = 1
    rw [Complex.ofReal_inv]
    exact inv_mul_cancel₀ (by exact_mod_cast (ne_of_gt (Fintype.card_pos (α := A))))
  have hp : (tensorPower (I := I) σ).PosDef := by
    rw [show σ = ((Fintype.card A : ℝ)⁻¹) • (1 : Matrix A A ℂ) from rfl,
      tensorPower_real_smul, tensorPower_one]
    exact (Matrix.PosDef.one (n := I → A) (R := ℂ)).smul
      (pow_pos (inv_pos.mpr hd) _)
  have hdom := covariance_domination I A σ hσ.posSemidef.nonneg htrace
  have hbig : (covarianceCost I A • covariance I A).PosDef := by
    convert hp.add_posSemidef (Matrix.le_iff.mp hdom) using 1
    abel
  have hscaled := hbig.smul (inv_pos.mpr (covarianceCost_pos I A))
  simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt (covarianceCost_pos I A)), one_smul]
    using hscaled

theorem covariance_entry_real (x y : I → A) : (covariance I A x y).im = 0 := by
  have hh := congrArg (fun M : Matrix (I → A) (I → A) ℂ => M y x)
    (covariance_nonneg I A).posSemidef.isHermitian.eq
  have ht := congrArg (fun M : Matrix (I → A) (I → A) ℂ => M x y)
    (covariance_transpose I A)
  change star (covariance I A x y) = covariance I A y x at hh
  change covariance I A y x = covariance I A x y at ht
  rw [ht] at hh
  have hi := congrArg Complex.im hh
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

/-- The constructed covariance is an exact finite mixture of actual density powers. -/
theorem covariance_finite_ensemble [Nonempty A] :
    ∃ (F : Type) (_ : Fintype F) (p : F → ℝ) (σ : F → Matrix A A ℂ),
      (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧
      (∀ s, 0 ≤ σ s) ∧ (∀ s, (σ s).trace = 1) ∧
      (∑ s, p s • tensorPower (I := I) (σ s)) = covariance I A := by
  obtain ⟨F, hF, p, v, hp, hsum, hv, hb⟩ :=
    RepetitionHaarMoment.exists_finite_pureTensor_ensemble (I := I)
      (Classical.choice (inferInstance : Nonempty (A × A)))
  let : Fintype F := hF
  refine ⟨F, hF, p, fun s => reducedVector (v s), hp, hsum,
    fun s => reducedVector_nonneg (v s), fun s => (reducedVector_density (v s) (hv s)).2, ?_⟩
  have h := congrArg (fun M : Matrix (I → A × A) (I → A × A) ℂ => reduceCopies M) hb
  rw [reduceCopies_sum, reduceCopies_smul, ← covariance_eq_complex_normalization] at h
  simpa only [reduceCopies_real_smul, reduceCopies_tensorPower, reducedVector] using h

/-- The same actual density ensemble has the required square-root comparison. -/
theorem covariance_ensemble_with_sqrt [Nonempty A] :
    ∃ (F : Type) (_ : Fintype F) (p : F → ℝ) (σ : F → Matrix A A ℂ),
      (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧
      (∀ s, 0 ≤ σ s) ∧ (∀ s, (σ s).trace = 1) ∧
      (∑ s, p s • tensorPower (I := I) (σ s)) = covariance I A ∧
      CFC.sqrt (covariance I A) ≤ Real.sqrt (covarianceCost I A) •
        ∑ s, p s • tensorPower (I := I) (CFC.sqrt (σ s)) := by
  obtain ⟨F, hF, p, σ, hp, hsum, hσ, ht, hb⟩ := covariance_finite_ensemble I A
  let : Fintype F := hF
  refine ⟨F, hF, p, σ, hp, hsum, hσ, ht, hb, ?_⟩
  exact RepetitionSquareRoot.mixture_tensorPower_sqrt_comparison p hp (covariance I A) σ
    (covarianceCost I A) (covariance_posDef I A) hσ (le_of_lt (covarianceCost_pos I A))
    (fun s => covariance_commute I A (σ s))
    (fun s => covariance_domination I A (σ s) (hσ s) (ht s)) hb

/-- Complete universal-covariance witness with the manuscript's exact cost,
actual density ensemble, and the square-root inequality for that same ensemble. -/
theorem universal_covariance_exact [Nonempty A] :
    let C : ℝ := ((Fintype.card I + Fintype.card A * Fintype.card A - 1).choose
      (Fintype.card A * Fintype.card A - 1) : ℝ)
    ∃ (D : Matrix (I → A) (I → A) ℂ),
      D.PosDef ∧ Dᵀ = D ∧ D.trace = 1 ∧ (∀ x y, (D x y).im = 0) ∧
      (∀ σ : Matrix A A ℂ, Commute D (tensorPower (I := I) σ)) ∧
      (∀ σ : Matrix A A ℂ, 0 ≤ σ → σ.trace = 1 → tensorPower (I := I) σ ≤ C • D) ∧
      ∃ (F : Type) (_ : Fintype F) (p : F → ℝ) (σ : F → Matrix A A ℂ),
        (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧
        (∀ s, 0 ≤ σ s) ∧ (∀ s, (σ s).trace = 1) ∧
        (∑ s, p s • tensorPower (I := I) (σ s)) = D ∧
        CFC.sqrt D ≤ Real.sqrt C • ∑ s, p s • tensorPower (I := I) (CFC.sqrt (σ s)) := by
  dsimp only
  rw [← covarianceCost_eq_choose I A]
  exact ⟨covariance I A, covariance_posDef I A, covariance_transpose I A,
    covariance_trace I A, covariance_entry_real I A, covariance_commute I A,
    covariance_domination I A, covariance_ensemble_with_sqrt I A⟩

end Covariance

section ConstructedPrefactor

variable {L : Type} [Fintype L] {H : L → Type}
  [∀ l, Fintype (H l)] [∀ l, Nonempty (H l)]

/-- The manuscript prefactor with the actual constructed covariances;
no covariance, mixture, domination, or square-root premise is supplied. -/
theorem constructed_covariance_prefactor
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω) :
    Third.rt (RepetitionPrefactor.copies (K := I) Ω *
      RepetitionPolar.productMatrix (fun l => CFC.sqrt (covariance I (H l)))) ≤
      RepetitionPolar.positiveLocalNorm Ω ^ Fintype.card I *
        ∏ l, Real.sqrt (covarianceCost I (H l)) := by
  choose E hE p σ hp hsum hσ ht hb using
    (fun l : L => covariance_finite_ensemble I (H l))
  let _ : ∀ l, Fintype (E l) := hE
  exact RepetitionPrefactor.covariance_prefactor (K := I) (E := E)
    Ω hΩ p hp hsum σ hσ ht
    (fun l => covariance I (H l)) (fun l => covariance_posDef I (H l))
    (fun l => covarianceCost I (H l)) (fun l => (covarianceCost_pos I (H l)).le)
    (fun l s => covariance_commute I (H l) (σ l s))
    (fun l s => covariance_domination I (H l) (σ l s) (hσ l s) (ht l s)) hb

/-- The fully constructed prefactor for the literal copied purification. -/
theorem constructed_purification_prefactor {R : Type} [Fintype R]
    (T : Matrix (∀ l, H l) R ℂ) :
    RepetitionGram.qform ((1 : Matrix (I → R) (I → R) ℂ) ⊗ₖ
      RepetitionPolar.productMatrix (fun l => CFC.sqrt (covariance I (H l))))
      (Matrix.vec (RepetitionPrefactor.copiesPurification (K := I) T)) ≤
      RepetitionPolar.positiveLocalNorm (T * Tᴴ) ^ Fintype.card I *
        ∏ l, Real.sqrt (covarianceCost I (H l)) := by
  rw [RepetitionPrefactor.copiesPurification_qform]
  exact constructed_covariance_prefactor (T * Tᴴ)
    (Matrix.posSemidef_self_mul_conjTranspose T).nonneg

end ConstructedPrefactor

#print axioms covariance_domination
#print axioms covariance_posDef
#print axioms covariance_finite_ensemble
#print axioms universal_covariance_exact
#print axioms constructed_covariance_prefactor
#print axioms constructed_purification_prefactor

end Extensions.RepetitionUniversal
