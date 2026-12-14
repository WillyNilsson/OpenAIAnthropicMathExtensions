import Extensions.RepetitionSelection
import Extensions.RepetitionConditioning

/-!
# Trace-norm geometry for actual Hermitian matrix errors

The literal trace norm `Tr(sqrt(E†E))` is controlled by a positive Loewner
majorant using finite spectral diagonalization. This yields the triangle
inequality, convex-mixture estimates, and sharp partial-trace contraction.
-/

noncomputable section

namespace Extensions.RepetitionTraceNorm

open Matrix Finset RepetitionMarginal RepetitionSelection
open scoped Classical MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {H : Type} [Fintype H] [DecidableEq H]

/-- The literal trace norm of a Hermitian matrix is the sum of the absolute
values of its actual spectral eigenvalues. -/
theorem traceNorm_eq_sum_abs_eigenvalues (A : Matrix H H ℂ) (hA : A.IsHermitian) :
    traceNorm A = ∑ i, |hA.eigenvalues i| := by
  rw [traceNorm, Third.rt, CFC.abs_eq_cfc_norm A hA, hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp only [Complex.re_sum, Function.comp_apply, Real.norm_eq_abs]
  apply Finset.sum_congr rfl
  intro i _
  exact RCLike.ofReal_re (K := ℂ) _

/-- A Hermitian error bounded above and below by the same matrix has trace
norm at most the real trace of that matrix. The proof uses spectral diagonal
entries and does not assert the generally false operator inequality `|A| ≤ B`. -/
theorem traceNorm_le_trace_of_bounds (A B : Matrix H H ℂ) (hA : A.IsHermitian)
    (hplus : A ≤ B) (hminus : -A ≤ B) : traceNorm A ≤ Third.rt B := by
  let U := hA.eigenvectorUnitary
  have hdiag : (U : Matrix H H ℂ)ᴴ * A * (U : Matrix H H ℂ) =
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    change (U : Matrix H H ℂ)ᴴ * A * (U : Matrix H H ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
    simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  have hupper (i : H) : hA.eigenvalues i ≤
      (((U : Matrix H H ℂ)ᴴ * B * (U : Matrix H H ℂ)) i i).re := by
    have h := ((Matrix.le_iff.mp hplus).conjTranspose_mul_mul_same
      (U : Matrix H H ℂ)).diag_nonneg (i := i)
    have hr := Complex.re_le_re h
    simp only [Matrix.mul_sub, Matrix.sub_mul, hdiag, Matrix.sub_apply,
      Matrix.diagonal_apply_eq, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hr
    linarith
  have hlower (i : H) : -hA.eigenvalues i ≤
      (((U : Matrix H H ℂ)ᴴ * B * (U : Matrix H H ℂ)) i i).re := by
    have h := ((Matrix.le_iff.mp hminus).conjTranspose_mul_mul_same
      (U : Matrix H H ℂ)).diag_nonneg (i := i)
    have hr := Complex.re_le_re h
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, hdiag,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq, Complex.sub_re,
      Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at hr
    linarith
  rw [traceNorm_eq_sum_abs_eigenvalues A hA]
  calc
    ∑ i, |hA.eigenvalues i| ≤
        ∑ i, (((U : Matrix H H ℂ)ᴴ * B * (U : Matrix H H ℂ)) i i).re := by
      apply Finset.sum_le_sum
      intro i _
      exact abs_le.mpr ⟨neg_le.mp (hlower i), hupper i⟩
    _ = Third.rt ((U : Matrix H H ℂ)ᴴ * B * (U : Matrix H H ℂ)) := by
      simp only [Third.rt, Matrix.trace, Matrix.diag, Complex.re_sum]
    _ = Third.rt B := by
      unfold Third.rt
      rw [Matrix.trace_mul_cycle]
      have hU : (U : Matrix H H ℂ) * (U : Matrix H H ℂ)ᴴ = 1 :=
        Unitary.mul_star_self_of_mem U.2
      rw [hU, Matrix.one_mul]

theorem self_le_abs (A : Matrix H H ℂ) (hA : A.IsHermitian) : A ≤ CFC.abs A := by
  apply sub_nonneg.mp
  rw [CFC.abs_sub_self A hA]
  exact nsmul_nonneg (CFC.negPart_nonneg A) 2

theorem neg_le_abs (A : Matrix H H ℂ) (hA : A.IsHermitian) : -A ≤ CFC.abs A := by
  apply sub_nonneg.mp
  rw [sub_neg_eq_add, CFC.abs_add_self A hA]
  exact nsmul_nonneg (CFC.posPart_nonneg A) 2

/-- Sharp triangle inequality for literal trace norms of Hermitian errors. -/
theorem traceNorm_add_le (A B : Matrix H H ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  have h := traceNorm_le_trace_of_bounds (A + B) (CFC.abs A + CFC.abs B) (hA.add hB)
    (add_le_add (self_le_abs A hA) (self_le_abs B hB))
    (by simpa only [neg_add] using add_le_add (neg_le_abs A hA) (neg_le_abs B hB))
  simpa only [traceNorm, Third.rt, Matrix.trace_add, Complex.add_re] using h

@[simp]
theorem traceNorm_zero : traceNorm (0 : Matrix H H ℂ) = 0 := by
  simp only [traceNorm, CFC.abs_zero, Third.rt, Matrix.trace_zero, Complex.zero_re]

@[simp]
theorem traceNorm_neg (A : Matrix H H ℂ) : traceNorm (-A) = traceNorm A := by
  simp only [traceNorm, CFC.abs_neg]

theorem traceNorm_real_smul (c : ℝ) (A : Matrix H H ℂ) :
    traceNorm (c • A) = |c| * traceNorm A := by
  rw [traceNorm, CFC.abs_smul, Third.rt, Matrix.trace_smul]
  simp only [Real.norm_eq_abs, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, traceNorm, Third.rt]

theorem traceNorm_sum_le {F : Type} (s : Finset F) (A : F → Matrix H H ℂ)
    (hA : ∀ i ∈ s, (A i).IsHermitian) :
    traceNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, traceNorm (A i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, traceNorm_zero, le_refl]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    apply (traceNorm_add_le _ _ (hA i (Finset.mem_insert_self _ _))
      (isSelfAdjoint_sum s (fun j hj => hA j (Finset.mem_insert_of_mem hj)))).trans
    exact add_le_add le_rfl (ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)))

/-- Nonnegative weighted sums preserve the usual sharp trace-norm bound. -/
theorem traceNorm_mixture_le {F : Type} [Fintype F]
    (p : F → ℝ) (hp : ∀ i, 0 ≤ p i) (A : F → Matrix H H ℂ)
    (hA : ∀ i, (A i).IsHermitian) :
    traceNorm (∑ i, p i • A i) ≤ ∑ i, p i * traceNorm (A i) := by
  have h := traceNorm_sum_le Finset.univ (fun i => p i • A i)
    (fun i _ => (hA i).smul (isSelfAdjoint_iff.mpr (star_trivial _)))
  simpa only [traceNorm_real_smul, abs_of_nonneg (hp _)] using h

theorem traceNorm_sub_le_trans (A B C : Matrix H H ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    traceNorm (A - C) ≤ traceNorm (A - B) + traceNorm (B - C) := by
  have h := traceNorm_add_le (A - B) (B - C) (hA.sub hB) (hB.sub hC)
  simpa only [sub_add_sub_cancel] using h

/-- Error between two equally weighted finite mixtures. -/
theorem traceNorm_mixture_sub_le {F : Type} [Fintype F]
    (p : F → ℝ) (hp : ∀ i, 0 ≤ p i) (A B : F → Matrix H H ℂ)
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian) :
    traceNorm ((∑ i, p i • A i) - ∑ i, p i • B i) ≤
      ∑ i, p i * traceNorm (A i - B i) := by
  simpa only [smul_sub, Finset.sum_sub_distrib] using
    traceNorm_mixture_le p hp (fun i => A i - B i) (fun i => (hA i).sub (hB i))

/-- Distance from a fixed state to an actual probability-weighted average. -/
theorem traceNorm_sub_mixture_le {F : Type} [Fintype F]
    (p : F → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (A : Matrix H H ℂ) (B : F → Matrix H H ℂ)
    (hA : A.IsHermitian) (hB : ∀ i, (B i).IsHermitian) :
    traceNorm (A - ∑ i, p i • B i) ≤ ∑ i, p i * traceNorm (A - B i) := by
  have h := traceNorm_mixture_sub_le p hp (fun _ => A) B (fun _ => hA) hB
  simpa only [← Finset.sum_smul, hsum, one_smul] using h

theorem traceNorm_sub_mixture_le_of_uniform {F : Type} [Fintype F]
    (p : F → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (A : Matrix H H ℂ) (B : F → Matrix H H ℂ)
    (hA : A.IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    (ε : ℝ) (hε : ∀ i, traceNorm (A - B i) ≤ ε) :
    traceNorm (A - ∑ i, p i • B i) ≤ ε := by
  apply (traceNorm_sub_mixture_le p hp hsum A B hA hB).trans
  calc
    ∑ i, p i * traceNorm (A - B i) ≤ ∑ i, p i * ε :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hε i) (hp i))
    _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]

section Reindex

variable {P : Type} [Fintype P] [DecidableEq P]

/-- Absolute values commute with actual simultaneous permutation of rows
and columns; this statement also covers non-Hermitian matrices. -/
theorem abs_submatrix_equiv (e : P ≃ H) (A : Matrix H H ℂ) :
    CFC.abs (A.submatrix e e) = (CFC.abs A).submatrix e e := by
  unfold CFC.abs
  apply CFC.sqrt_unique
  · rw [Matrix.submatrix_mul_equiv, CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg _)]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv]
  · exact ((CFC.sqrt_nonneg (star A * A)).posSemidef.submatrix e).nonneg

/-- Exact trace-norm invariance under any coordinate equivalence. -/
theorem traceNorm_submatrix_equiv (e : P ≃ H) (A : Matrix H H ℂ) :
    traceNorm (A.submatrix e e) = traceNorm A := by
  rw [traceNorm, abs_submatrix_equiv]
  apply congrArg Complex.re
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end Reindex

section PositiveMaps

variable {P : Type} [Fintype P] [DecidableEq P]

omit [Fintype P] [DecidableEq P] in
/-- Positive real-linear matrix maps preserve Hermitian matrices. -/
theorem positive_map_isHermitian (Φ : Matrix H H ℂ →ₗ[ℝ] Matrix P P ℂ)
    (hΦ : ∀ A, 0 ≤ A → 0 ≤ Φ A) (A : Matrix H H ℂ) (hA : A.IsHermitian) :
    (Φ A).IsHermitian := by
  rw [← CFC.posPart_sub_negPart A hA, map_sub]
  exact (hΦ _ (CFC.posPart_nonneg A)).posSemidef.isHermitian.sub
    (hΦ _ (CFC.negPart_nonneg A)).posSemidef.isHermitian

omit [Fintype H] [DecidableEq H] [Fintype P] [DecidableEq P] in
theorem positive_map_mono (Φ : Matrix H H ℂ →ₗ[ℝ] Matrix P P ℂ)
    (hΦ : ∀ A, 0 ≤ A → 0 ≤ Φ A) : Monotone Φ := by
  intro A B hAB
  have h := hΦ (B - A) (sub_nonneg.mpr hAB)
  rw [map_sub] at h
  exact sub_nonneg.mp h

/-- Every actual positive trace-preserving real-linear map contracts the
literal trace norm of Hermitian inputs. Complete positivity is unnecessary. -/
theorem traceNorm_positive_tracePreserving (Φ : Matrix H H ℂ →ₗ[ℝ] Matrix P P ℂ)
    (hΦ : ∀ A, 0 ≤ A → 0 ≤ Φ A)
    (htrace : ∀ A, Third.rt (Φ A) = Third.rt A)
    (A : Matrix H H ℂ) (hA : A.IsHermitian) : traceNorm (Φ A) ≤ traceNorm A := by
  have hmono := positive_map_mono Φ hΦ
  have h := traceNorm_le_trace_of_bounds (Φ A) (Φ (CFC.abs A))
    (positive_map_isHermitian Φ hΦ A hA)
    (hmono (self_le_abs A hA))
    (by simpa only [map_neg] using hmono (neg_le_abs A hA))
  simpa only [htrace, traceNorm] using h

end PositiveMaps

section PartialTrace

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The literal bipartite partial trace as a real-linear map. -/
def partialTraceMap : Matrix (A × B) (A × B) ℂ →ₗ[ℝ] Matrix A A ℂ where
  toFun := ObservationPermutation.partialTrace
  map_add' X Y := by
    ext a b
    simp only [ObservationPermutation.partialTrace, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b
    simp only [ObservationPermutation.partialTrace, Matrix.smul_apply, Finset.smul_sum,
      RingHom.id_apply]

/-- Sharp trace-norm contraction under the actual bipartite partial trace. -/
theorem traceNorm_partialTrace_le (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.IsHermitian) :
    traceNorm (ObservationPermutation.partialTrace X) ≤ traceNorm X := by
  apply traceNorm_positive_tracePreserving partialTraceMap
    (fun X hX => RepetitionUniversal.partialTrace_nonneg X hX) _ X hX
  intro X
  exact congrArg Complex.re (RepetitionUniversal.partialTrace_trace X)

theorem partialTrace_isHermitian (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.IsHermitian) : (ObservationPermutation.partialTrace X).IsHermitian :=
  positive_map_isHermitian partialTraceMap
    (fun X hX => RepetitionUniversal.partialTrace_nonneg X hX) X hX

theorem traceNorm_partialTrace_sub_le (X Y : Matrix (A × B) (A × B) ℂ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    traceNorm (ObservationPermutation.partialTrace X - ObservationPermutation.partialTrace Y) ≤
      traceNorm (X - Y) := by
  change traceNorm (partialTraceMap X - partialTraceMap Y) ≤ traceNorm (X - Y)
  rw [← map_sub]
  exact traceNorm_partialTrace_le (X - Y) (hX.sub hY)

end PartialTrace

section Coordinates

variable {I K V : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype V] [DecidableEq V]

/-- The literal coordinate marginal as a real-linear map. -/
def coordinateMarginalMap (e : K ↪ I) :
    Matrix (I → V) (I → V) ℂ →ₗ[ℝ] Matrix (K → V) (K → V) ℂ where
  toFun := coordinateMarginal e
  map_add' X Y := by
    ext x y
    simp only [coordinateMarginal_entry, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c X := coordinateMarginal_real_smul e c X

theorem coordinateMarginal_isHermitian (e : K ↪ I)
    (X : Matrix (I → V) (I → V) ℂ) (hX : X.IsHermitian) :
    (coordinateMarginal e X).IsHermitian :=
  positive_map_isHermitian (coordinateMarginalMap e)
    (fun X hX => coordinateMarginal_nonneg e X hX) X hX

/-- Sharp contraction for any injective list of retained coordinates. -/
theorem traceNorm_coordinateMarginal_le (e : K ↪ I)
    (X : Matrix (I → V) (I → V) ℂ) (hX : X.IsHermitian) :
    traceNorm (coordinateMarginal e X) ≤ traceNorm X := by
  apply traceNorm_positive_tracePreserving (coordinateMarginalMap e)
    (fun X hX => coordinateMarginal_nonneg e X hX) _ X hX
  intro X
  exact congrArg Complex.re (coordinateMarginal_trace e X)

theorem traceNorm_coordinateMarginal_sub_le (e : K ↪ I)
    (X Y : Matrix (I → V) (I → V) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    traceNorm (coordinateMarginal e X - coordinateMarginal e Y) ≤ traceNorm (X - Y) := by
  rw [← coordinateMarginal_sub]
  exact traceNorm_coordinateMarginal_le e _ (hX.sub hY)

end Coordinates

section EqualOutcome

open RepetitionTomography

/-- The actual POVM effect for equality of the two measured outcomes. -/
def equalOutcomeEffect : Matrix (Fin 2 → H) (Fin 2 → H) ℂ :=
  ∑ o : Fin 2 → Outcome H, if o 0 = o 1 then tensorEffect o else 0

theorem equalOutcomeEffect_nonneg : 0 ≤ (equalOutcomeEffect : Matrix (Fin 2 → H) _ ℂ) := by
  apply Finset.sum_nonneg
  intro o _
  split_ifs
  · exact tensorEffect_nonneg o
  · exact le_rfl

theorem equalOutcomeEffect_le_one [Nonempty H] :
    (equalOutcomeEffect : Matrix (Fin 2 → H) _ ℂ) ≤ 1 := by
  calc
    equalOutcomeEffect ≤ ∑ o : Fin 2 → Outcome H, tensorEffect o := by
      apply Finset.sum_le_sum
      intro o _
      split_ifs
      · exact le_rfl
      · exact tensorEffect_nonneg o
    _ = 1 := sum_tensorEffect

/-- The equal-outcome effect has exactly the literal Born event probability. -/
theorem equalOutcomeEffect_expectation (A : Matrix (Fin 2 → H) (Fin 2 → H) ℂ) :
    Third.rt (equalOutcomeEffect * A) =
      ∑ o : Fin 2 → Outcome H, if o 0 = o 1 then tensorProbabilities A o else 0 := by
  simp only [equalOutcomeEffect, Matrix.sum_mul, Third.rt, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro o _
  split_ifs <;> simp only [tensorProbabilities, tensorMeasure, Matrix.zero_mul,
    Matrix.trace_zero, Complex.zero_re]

/-- Trace-norm closeness controls the same-outcome event with constant one. -/
theorem equalOutcomeEffect_error [Nonempty H]
    (A B : Matrix (Fin 2 → H) (Fin 2 → H) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |Third.rt (equalOutcomeEffect * A) - Third.rt (equalOutcomeEffect * B)| ≤
      traceNorm (A - B) := by
  have h : |Third.rt (equalOutcomeEffect * (A - B))| ≤ traceNorm (A - B) := by
    apply RepetitionConditioning.effect_error_le_traceNorm (A - B) equalOutcomeEffect
      (hA.sub hB) equalOutcomeEffect_nonneg
    convert equalOutcomeEffect_le_one (H := H) using 1
    ext x y
    by_cases hxy : x = y <;> simp only [Matrix.one_apply, hxy, if_true, if_false]
  simpa only [Matrix.mul_sub, Third.rt, Matrix.trace_sub, Complex.sub_re] using h

end EqualOutcome

#print axioms traceNorm_le_trace_of_bounds
#print axioms traceNorm_add_le
#print axioms traceNorm_mixture_le
#print axioms traceNorm_sub_mixture_le_of_uniform
#print axioms traceNorm_submatrix_equiv
#print axioms traceNorm_partialTrace_le
#print axioms traceNorm_coordinateMarginal_sub_le
#print axioms equalOutcomeEffect_error

end Extensions.RepetitionTraceNorm
