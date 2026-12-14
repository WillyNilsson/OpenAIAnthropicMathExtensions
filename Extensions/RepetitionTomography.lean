import Extensions.RepetitionMarginal
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Explicit finite tomography and tensor reconstruction

The measurement uses the four phases `1, -1, i, -i` on every ordered pair
of local basis vectors.  All effects, reconstruction matrices and constants
are finite expressions.  Reconstruction applies to arbitrary complex matrices.
-/

noncomputable section

namespace Extensions.RepetitionTomography

open Matrix
open scoped MatrixOrder ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

/-- The four phases used in the explicit measurement. -/
def phase (p : Fin 4) : ℂ := ![1, -1, Complex.I, -Complex.I] p

/-- Ordered pairs are retained, including pairs with equal entries. -/
abbrev Outcome (H : Type) := H × H × Fin 4

variable {H : Type} [Fintype H] [DecidableEq H]

/-- Unnormalized vector defining one rank-one measurement effect. -/
def measurementVector (a b : H) (p : Fin 4) : H → ℂ :=
  Pi.single a 1 + phase p • Pi.single b 1

/-- The actual POVM effect. -/
def effect (o : Outcome H) : Matrix H H ℂ :=
  (8 * (Fintype.card H : ℂ))⁻¹ •
    vecMulVec (measurementVector o.1 o.2.1 o.2.2)
      (star (measurementVector o.1 o.2.1 o.2.2))

theorem effect_expanded (a b : H) (p : Fin 4) :
    effect (a, b, p) = (8 * (Fintype.card H : ℂ))⁻¹ •
      (single a a 1 + phase p • single b a 1 +
        conj (phase p) • single a b 1 + single b b 1) := by
  apply congrArg ((8 * (Fintype.card H : ℂ))⁻¹ • ·)
  ext x y
  fin_cases p <;>
    by_cases hxa : x = a <;> by_cases hxb : x = b <;>
    by_cases hya : y = a <;> by_cases hyb : y = b <;>
    simp_all [measurementVector, phase, Matrix.vecMulVec_apply,
      Pi.single_apply, Matrix.single, eq_comm] <;> ring_nf <;> norm_num

theorem effect_nonneg (o : Outcome H) : 0 ≤ effect o := by
  apply Matrix.PosSemidef.nonneg
  apply Matrix.PosSemidef.smul
  · exact Matrix.posSemidef_vecMulVec_self_star _
  · exact inv_nonneg.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

/-- Complex linear measurement of an arbitrary matrix. -/
def measure (A : Matrix H H ℂ) (o : Outcome H) : ℂ := (effect o * A).trace

theorem measure_expanded (A : Matrix H H ℂ) (a b : H) (p : Fin 4) :
    measure A (a, b, p) = (8 * (Fintype.card H : ℂ))⁻¹ *
      (A a a + phase p * A a b + conj (phase p) * A b a + A b b) := by
  rw [measure, effect_expanded]
  simp only [smul_mul_assoc, add_mul, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_single_mul, smul_eq_mul, one_mul]

variable [Nonempty H]

omit [DecidableEq H] in
theorem dimension_ne_zero : (Fintype.card H : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

/-- The four phase outcomes recover every ordered matrix entry. -/
theorem recover_entry (A : Matrix H H ℂ) (a b : H) :
    (2 * (Fintype.card H : ℂ)) *
      ∑ p : Fin 4, conj (phase p) * measure A (a, b, p) = A a b := by
  simp only [measure_expanded]
  simp [Fin.sum_univ_succ, phase]
  field_simp [dimension_ne_zero (H := H)]
  ring_nf
  simp
  ring

omit [Nonempty H] in
theorem sum_measure_phase (A : Matrix H H ℂ) (a b : H) :
    ∑ p : Fin 4, measure A (a, b, p) =
      (4 * (8 * (Fintype.card H : ℂ))⁻¹) * (A a a + A b b) := by
  simp [measure_expanded, Fin.sum_univ_succ, phase]
  ring

/-- The outcomes sum to the trace for every complex matrix. -/
theorem sum_measure (A : Matrix H H ℂ) : ∑ o : Outcome H, measure A o = A.trace := by
  simp only [Fintype.sum_prod_type, sum_measure_phase, mul_add,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Matrix.trace, Matrix.diag]
  field_simp [dimension_ne_zero (H := H)]
  ring

/-- The explicit positive effects form a POVM. -/
theorem sum_effect : ∑ o : Outcome H, effect o = 1 := by
  apply (Matrix.ext_iff_trace_mul_right).mpr
  intro A
  simpa only [Matrix.sum_mul, Matrix.trace_sum, Matrix.one_mul, measure] using sum_measure A

/-- One matrix coefficient of the explicit linear left inverse. -/
def reconstructionMatrix (o : Outcome H) : Matrix H H ℂ :=
  ((2 * (Fintype.card H : ℂ)) * conj (phase o.2.2)) • single o.1 o.2.1 1

/-- Linear reconstruction from the finite complex outcome vector. -/
def reconstruct (q : Outcome H → ℂ) : Matrix H H ℂ :=
  ∑ o, q o • reconstructionMatrix o

omit [Nonempty H] in
theorem reconstruct_apply (q : Outcome H → ℂ) (a b : H) :
    reconstruct q a b = (2 * (Fintype.card H : ℂ)) *
      ∑ p : Fin 4, conj (phase p) * q (a, b, p) := by
  simp [reconstruct, reconstructionMatrix, Matrix.sum_apply, Matrix.single,
    Fintype.sum_prod_type, ← Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc, ite_and]

/-- Exact informational completeness, without positivity or Hermitian assumptions. -/
theorem reconstruct_measure (A : Matrix H H ℂ) : reconstruct (measure A) = A := by
  ext a b
  rw [reconstruct_apply, recover_entry]

omit [Nonempty H] in
theorem measure_real (A : Matrix H H ℂ) (hA : A.IsHermitian) (o : Outcome H) :
    ((measure A o).re : ℂ) = measure A o := by
  apply Complex.conj_eq_iff_re.mp
  change star ((effect o * A).trace) = (effect o * A).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq,
    (effect_nonneg o).posSemidef.isHermitian.eq, Matrix.trace_mul_comm]

omit [Nonempty H] in
theorem measure_re_nonneg (A : Matrix H H ℂ) (hA : 0 ≤ A) (o : Outcome H) :
    0 ≤ (measure A o).re := by
  simpa only [Third.rt, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, measure] using
    Third.tr_mono (effect_nonneg o) hA

/-- Real Born probabilities of the explicit measurement. -/
def probabilities (A : Matrix H H ℂ) (o : Outcome H) : ℝ := (measure A o).re

theorem sum_probabilities (A : Matrix H H ℂ) (htrace : A.trace = 1) :
    ∑ o : Outcome H, probabilities A o = 1 := by
  change ∑ o, Complex.reAddGroupHom (measure A o) = 1
  rw [← map_sum, sum_measure, htrace]
  rfl

theorem reconstruct_probabilities (A : Matrix H H ℂ) (hA : A.IsHermitian) :
    reconstruct (fun o => (probabilities A o : ℂ)) = A := by
  simpa only [probabilities, measure_real A hA] using reconstruct_measure A

theorem reconstruction_kernel (a b x y : H) :
    ∑ o : Outcome H, effect o y x * reconstructionMatrix o a b = single x y 1 a b := by
  have h := congrArg (fun M : Matrix H H ℂ => M a b) (reconstruct_measure (single x y 1))
  simpa only [reconstruct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, measure,
    Matrix.trace_mul_single, MulOpposite.op_one, one_smul] using h

section NormBound

variable {N O : Type} [Fintype N] [DecidableEq N] [Fintype O]

/-- The actual matrix trace, viewed as a continuous linear map. -/
def traceFunctional (N : Type) [Fintype N] [DecidableEq N] :
    Matrix N N ℂ →L[ℂ] ℂ :=
  (Matrix.traceLinearMap N ℂ ℂ).toContinuousLinearMap

theorem traceNorm_le_operatorNorm (A : Matrix N N ℂ) :
    RepetitionMarginal.traceNorm A ≤ ‖traceFunctional N‖ * ‖A‖ := by
  calc
    RepetitionMarginal.traceNorm A = ((CFC.abs A).trace).re := rfl
    _ ≤ ‖(CFC.abs A).trace‖ := Complex.re_le_norm _
    _ ≤ ‖traceFunctional N‖ * ‖CFC.abs A‖ :=
      (traceFunctional N).le_opNorm _
    _ = ‖traceFunctional N‖ * ‖A‖ := by rw [CFC.norm_abs]

/-- A concrete finite reconstruction constant. The added one makes it positive
even in degenerate zero-dimensional cases. -/
def reconstructionBound (F : O → Matrix N N ℂ) : ℝ :=
  1 + ‖traceFunctional N‖ * ∑ o, ‖F o‖

theorem reconstructionBound_pos (F : O → Matrix N N ℂ) : 0 < reconstructionBound F := by
  unfold reconstructionBound
  positivity

theorem traceNorm_sum_smul_le (F : O → Matrix N N ℂ) (q : O → ℂ) :
    RepetitionMarginal.traceNorm (∑ o, q o • F o) ≤
      reconstructionBound F * ∑ o, ‖q o‖ := by
  have hsum : ∑ o, ‖q o • F o‖ ≤ (∑ o, ‖F o‖) * ∑ o, ‖q o‖ := by
    simp only [norm_smul]
    calc
      ∑ o, ‖q o‖ * ‖F o‖ ≤ ∑ o, ‖q o‖ * ∑ p, ‖F p‖ := by
        apply Finset.sum_le_sum
        intro o _
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun p _ => norm_nonneg (F p)) (Finset.mem_univ o))
          (norm_nonneg (q o))
      _ = (∑ o, ‖F o‖) * ∑ o, ‖q o‖ := by rw [← Finset.sum_mul, mul_comm]
  calc
    RepetitionMarginal.traceNorm (∑ o, q o • F o) ≤
        ‖traceFunctional N‖ * ‖∑ o, q o • F o‖ := traceNorm_le_operatorNorm _
    _ ≤ ‖traceFunctional N‖ * ∑ o, ‖q o • F o‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖traceFunctional N‖ * ((∑ o, ‖F o‖) * ∑ o, ‖q o‖) :=
      mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ ≤ reconstructionBound F * ∑ o, ‖q o‖ := by
      unfold reconstructionBound
      have hq : 0 ≤ ∑ o, ‖q o‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      nlinarith

end NormBound

section Tensor

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Product measurement on the literal space of words. -/
def tensorEffect (o : I → Outcome H) : Matrix (I → H) (I → H) ℂ :=
  RepetitionPolar.productMatrix (fun i => effect (o i))

/-- Joint outcome values for an arbitrary matrix, including entangled inputs. -/
def tensorMeasure (A : Matrix (I → H) (I → H) ℂ) (o : I → Outcome H) : ℂ :=
  (tensorEffect o * A).trace

/-- Tensor of the explicitly given local reconstruction matrices. -/
def tensorReconstructionMatrix (o : I → Outcome H) : Matrix (I → H) (I → H) ℂ :=
  RepetitionPolar.productMatrix (fun i => reconstructionMatrix (o i))

def tensorReconstruct (q : (I → Outcome H) → ℂ) : Matrix (I → H) (I → H) ℂ :=
  ∑ o, q o • tensorReconstructionMatrix o

omit [Nonempty H] in
theorem tensorEffect_nonneg (o : I → Outcome H) : 0 ≤ tensorEffect o :=
  RepetitionPolar.productMatrix_nonneg _ (fun i => effect_nonneg (o i))

omit [Nonempty H] [Fintype H] [DecidableEq I] in
theorem productMatrix_single (x y : I → H) :
    RepetitionPolar.productMatrix (fun i => single (x i) (y i) (1 : ℂ)) = single x y 1 := by
  ext a b
  simp only [RepetitionPolar.productMatrix, Matrix.single_apply]
  by_cases h : x = a ∧ y = b
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h]
    have hne : ∃ i, ¬(x i = a i ∧ y i = b i) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext (fun i => (hc i).1), funext (fun i => (hc i).2)⟩
    obtain ⟨i, hi⟩ := hne
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg hi

theorem tensor_reconstruction_kernel (a b x y : I → H) :
    ∑ o : I → Outcome H, tensorEffect o y x * tensorReconstructionMatrix o a b =
      single x y 1 a b := by
  simp only [tensorEffect, tensorReconstructionMatrix, RepetitionPolar.productMatrix,
    ← Finset.prod_mul_distrib]
  calc
    ∑ o : I → Outcome H, ∏ i, effect (o i) (y i) (x i) *
        reconstructionMatrix (o i) (a i) (b i) =
      ∏ i, ∑ o : Outcome H, effect o (y i) (x i) * reconstructionMatrix o (a i) (b i) :=
        (Fintype.prod_sum (fun i o => effect o (y i) (x i) *
          reconstructionMatrix o (a i) (b i))).symm
    _ = single x y 1 a b := by
      simp only [reconstruction_kernel]
      exact congrArg (fun M : Matrix (I → H) (I → H) ℂ => M a b) (productMatrix_single x y)

/-- Tensor informational completeness for every finite copy count and every joint matrix. -/
theorem tensorReconstruct_measure (A : Matrix (I → H) (I → H) ℂ) :
    tensorReconstruct (tensorMeasure A) = A := by
  ext a b
  simp only [tensorReconstruct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    tensorMeasure, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  calc
    ∑ o, ∑ x, ∑ y, tensorEffect o x y * A y x * tensorReconstructionMatrix o a b =
        ∑ x, ∑ y, ∑ o, tensorEffect o x y * A y x * tensorReconstructionMatrix o a b := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = ∑ x, ∑ y, A y x * (∑ o, tensorEffect o x y * tensorReconstructionMatrix o a b) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      ring
    _ = A a b := by
      simp [tensor_reconstruction_kernel, Matrix.single, ite_and]

/-- A fixed finite constant for reconstruction at the given local dimension and copy count. -/
def tensorTomographyConstant (I H : Type) [Fintype I] [DecidableEq I]
    [Fintype H] [DecidableEq H] : ℝ :=
  reconstructionBound (tensorReconstructionMatrix (I := I) (H := H))

omit [Nonempty H] in
theorem tensorTomographyConstant_pos : 0 < tensorTomographyConstant I H :=
  reconstructionBound_pos _

/-- Trace-norm control by the l1 distance of the actual finite outcome vectors. -/
theorem tensor_traceNorm_le (A : Matrix (I → H) (I → H) ℂ) :
    RepetitionMarginal.traceNorm A ≤
      tensorTomographyConstant I H * ∑ o, ‖tensorMeasure A o‖ := by
  have h := traceNorm_sum_smul_le (tensorReconstructionMatrix (I := I) (H := H))
    (tensorMeasure A)
  change RepetitionMarginal.traceNorm (tensorReconstruct (tensorMeasure A)) ≤
    tensorTomographyConstant I H * ∑ o, ‖tensorMeasure A o‖ at h
  rwa [tensorReconstruct_measure] at h

theorem sum_tensorEffect : ∑ o : I → Outcome H, tensorEffect o = 1 := by
  ext a b
  simp only [Matrix.sum_apply, tensorEffect, RepetitionPolar.productMatrix]
  calc
    ∑ o : I → Outcome H, ∏ i, effect (o i) (a i) (b i) =
        ∏ i, ∑ o : Outcome H, effect o (a i) (b i) :=
      (Fintype.prod_sum (fun i o => effect o (a i) (b i))).symm
    _ = ∏ i, (1 : Matrix H H ℂ) (a i) (b i) := by
      apply Finset.prod_congr rfl
      intro i _
      simpa only [Matrix.sum_apply] using
        congrArg (fun M : Matrix H H ℂ => M (a i) (b i)) sum_effect
    _ = (1 : Matrix (I → H) (I → H) ℂ) a b := by
      simp only [Matrix.one_apply]
      by_cases h : a = b
      · subst b
        simp
      · rw [if_neg h]
        have hne : ∃ i, a i ≠ b i := by
          simpa only [not_forall, funext_iff] using h
        obtain ⟨i, hi⟩ := hne
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem sum_tensorMeasure (A : Matrix (I → H) (I → H) ℂ) :
    ∑ o : I → Outcome H, tensorMeasure A o = A.trace := by
  simp only [tensorMeasure, ← Matrix.trace_sum, ← Matrix.sum_mul, sum_tensorEffect,
    Matrix.one_mul]

omit [Nonempty H] in
theorem tensorMeasure_productMatrix (A : I → Matrix H H ℂ) (o : I → Outcome H) :
    tensorMeasure (RepetitionPolar.productMatrix A) o = ∏ i, measure (A i) (o i) := by
  rw [tensorMeasure, tensorEffect, RepetitionPolar.productMatrix_mul,
    RepetitionPolar.productMatrix_trace]
  rfl

omit [Nonempty H] in
theorem tensorMeasure_real (A : Matrix (I → H) (I → H) ℂ) (hA : A.IsHermitian)
    (o : I → Outcome H) : ((tensorMeasure A o).re : ℂ) = tensorMeasure A o := by
  apply Complex.conj_eq_iff_re.mp
  change star ((tensorEffect o * A).trace) = (tensorEffect o * A).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq,
    (tensorEffect_nonneg o).posSemidef.isHermitian.eq, Matrix.trace_mul_comm]

omit [Nonempty H] in
theorem tensorMeasure_re_nonneg (A : Matrix (I → H) (I → H) ℂ) (hA : 0 ≤ A)
    (o : I → Outcome H) : 0 ≤ (tensorMeasure A o).re := by
  simpa only [Third.rt, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, tensorMeasure] using
    Third.tr_mono (tensorEffect_nonneg o) hA

/-- Classical joint Born distribution used by the finite selection argument. -/
def tensorProbabilities (A : Matrix (I → H) (I → H) ℂ) (o : I → Outcome H) : ℝ :=
  (tensorMeasure A o).re

theorem sum_tensorProbabilities (A : Matrix (I → H) (I → H) ℂ) (htrace : A.trace = 1) :
    ∑ o : I → Outcome H, tensorProbabilities A o = 1 := by
  change ∑ o, Complex.reAddGroupHom (tensorMeasure A o) = 1
  rw [← map_sum, sum_tensorMeasure, htrace]
  rfl

theorem tensor_traceNorm_sub_le (A B : Matrix (I → H) (I → H) ℂ) :
    RepetitionMarginal.traceNorm (A - B) ≤ tensorTomographyConstant I H *
      ∑ o, ‖tensorMeasure A o - tensorMeasure B o‖ := by
  simpa only [tensorMeasure, Matrix.mul_sub, Matrix.trace_sub] using tensor_traceNorm_le (A - B)

/-- l1 control of real outcome probabilities gives actual trace-norm control. -/
theorem tensor_traceNorm_sub_le_probabilities (A B : Matrix (I → H) (I → H) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RepetitionMarginal.traceNorm (A - B) ≤ tensorTomographyConstant I H *
      ∑ o, |tensorProbabilities A o - tensorProbabilities B o| := by
  have h (o : I → Outcome H) :
      ‖tensorMeasure A o - tensorMeasure B o‖ =
        |tensorProbabilities A o - tensorProbabilities B o| := by
    rw [← tensorMeasure_real A hA o, ← tensorMeasure_real B hB o, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    rfl
  simpa only [h] using tensor_traceNorm_sub_le A B

end Tensor

end Extensions.RepetitionTomography
