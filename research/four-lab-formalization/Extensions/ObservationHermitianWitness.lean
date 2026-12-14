import Extensions.ObservationLocalFrames
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Hermitian witnesses for the actual four-laboratory Haar averages

The matrix-valued integral preserves Hermiticity.  The real and imaginary
Hermitian parts of the actual local permutation observable both commute
with every collective frame.  A nonzero permutation-trace contrast must
therefore survive in the real expectation of one of these two Hermitian
observables.  No measurement-normalization or sample-complexity claim is
made here.
-/

open Finset Matrix MeasureTheory
open scoped Classical Kronecker Matrix.Norms.Elementwise
noncomputable section

namespace Extensions.ObservationHermitianWitness

open ObservationFourContraction ObservationLocalFrames
open ObservationTensorInvariant ObservationTensorBlocks

variable {N M A B C D : Type*}

local instance matrixContinuousENorm {P Q : Type*} [Fintype P] [Fintype Q] :
    ContinuousENorm (Matrix P Q ℂ) := SeminormedAddGroup.toContinuousENorm

/-- Conjugate transpose is linear over the real scalars used by integration. -/
def adjointRealLinear : Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ where
  toFun X := Xᴴ
  map_add' X Y := Matrix.conjTranspose_add X Y
  map_smul' c X := by simp

/-- An integrable family of actual Hermitian matrices has a Hermitian integral. -/
theorem integral_isHermitian [Fintype N] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → Matrix N N ℂ)
    (hf : Integrable f μ) (hherm : ∀ ω, (f ω).IsHermitian) :
    (∫ ω, f ω ∂μ).IsHermitian := by
  let L := (adjointRealLinear (N := N)).toContinuousLinearMap
  change L (∫ ω, f ω ∂μ) = ∫ ω, f ω ∂μ
  calc
    _ = ∫ ω, L (f ω) ∂μ := (L.integral_comp_comm hf).symm
    _ = ∫ ω, f ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      exact hherm ω

/-- All copies are retained, and tensoring preserves the exact adjoint identity. -/
theorem fourCopies_isHermitian [Fintype M]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (hW : W.IsHermitian) : (fourCopies (M := M) W).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  simp only [fourCopies, star_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact hW.apply _ _

theorem frameConjugate_isHermitian
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (U : Frames A B C D)
    (X : Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ)
    (hX : X.IsHermitian) : (frameConjugate U X).IsHermitian := by
  change (frameMatrix U * X * (frameMatrix U)ᴴ)ᴴ = _
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, frameConjugate, Matrix.mul_assoc]

theorem fourAverage_isHermitian
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (X : Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ)
    (hX : X.IsHermitian) : (fourAverage X).IsHermitian :=
  integral_isHermitian _ _ (integrable_frameConjugate X)
    (fun U => frameConjugate_isHermitian U X hX)

/-- Hermiticity of the actual four-independent, persistent-frame Haar average. -/
theorem fourTwirl_isHermitian
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (hW : W.IsHermitian) : (fourTwirl (M := M) W).IsHermitian :=
  fourAverage_isHermitian _ (fourCopies_isHermitian W hW)

/-- The two standard Hermitian parts of an arbitrary complex matrix. -/
def hermitianReal (P : Matrix N N ℂ) : Matrix N N ℂ := realPart P

def hermitianImag (P : Matrix N N ℂ) : Matrix N N ℂ := imaginaryPart P

theorem hermitianReal_isHermitian (P : Matrix N N ℂ) :
    (hermitianReal P).IsHermitian := (realPart P).property

theorem hermitianImag_isHermitian (P : Matrix N N ℂ) :
    (hermitianImag P).IsHermitian := (imaginaryPart P).property

theorem hermitian_decomposition (P : Matrix N N ℂ) :
    hermitianReal P + Complex.I • hermitianImag P = P :=
  realPart_add_I_smul_imaginaryPart P

theorem trace_decomposition [Fintype N] (P X : Matrix N N ℂ) :
    Matrix.trace (P * X) = Matrix.trace (hermitianReal P * X) +
      Complex.I * Matrix.trace (hermitianImag P * X) := by
  calc
    _ = Matrix.trace ((hermitianReal P + Complex.I • hermitianImag P) * X) :=
      congrArg (fun Q => Matrix.trace (Q * X)) (hermitian_decomposition P).symm
    _ = _ := by simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul]

/-- A nonzero complex contrast cannot vanish in both Hermitian parts. -/
theorem trace_ne_real_or_imag [Fintype N] (P X Y : Matrix N N ℂ)
    (h : Matrix.trace (P * X) ≠ Matrix.trace (P * Y)) :
    Matrix.trace (hermitianReal P * X) ≠ Matrix.trace (hermitianReal P * Y) ∨
      Matrix.trace (hermitianImag P * X) ≠ Matrix.trace (hermitianImag P * Y) := by
  by_contra hn
  push Not at hn
  apply h
  rw [trace_decomposition P X, trace_decomposition P Y, hn.1, hn.2]

/-- Trace expectation of two Hermitian matrices is a real scalar. -/
theorem trace_mul_isSelfAdjoint [Fintype N] (O X : Matrix N N ℂ)
    (hO : O.IsHermitian) (hX : X.IsHermitian) :
    IsSelfAdjoint (Matrix.trace (O * X)) := by
  change star (Matrix.trace (O * X)) = Matrix.trace (O * X)
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hO.eq,
    Matrix.trace_mul_comm]

theorem trace_real_ne [Fintype N] (O X Y : Matrix N N ℂ)
    (hO : O.IsHermitian) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : Matrix.trace (O * X) ≠ Matrix.trace (O * Y)) :
    (Matrix.trace (O * X)).re ≠ (Matrix.trace (O * Y)).re := by
  have hx : ((Matrix.trace (O * X)).re : ℂ) = Matrix.trace (O * X) :=
    Complex.conj_eq_iff_re.mp (trace_mul_isSelfAdjoint O X hO hX).star_eq
  have hy : ((Matrix.trace (O * Y)).re : ℂ) = Matrix.trace (O * Y) :=
    Complex.conj_eq_iff_re.mp (trace_mul_isSelfAdjoint O Y hO hY).star_eq
  intro he
  exact h (hx.symm.trans ((congrArg (fun r : ℝ => (r : ℂ)) he).trans hy))

theorem copyObservable_conjTranspose
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (πA πB πC πD : Equiv.Perm M) :
    (copyObservable (A := A) (B := B) (C := C) (D := D) πA πB πC πD)ᴴ =
      copyObservable πA.symm πB.symm πC.symm πD.symm := by
  simp only [copyObservable, Matrix.conjTranspose_kronecker, copyPerm_conjTranspose]

theorem hermitianReal_copyObservable_commute
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (πA πB πC πD : Equiv.Perm M) (U : Frames A B C D) :
    Commute (hermitianReal (copyObservable πA πB πC πD)) (frameMatrix U) := by
  rw [hermitianReal, realPart_apply_coe]
  apply Commute.smul_left
  apply Commute.add_left (copyObservable_commute_frameMatrix πA πB πC πD U)
  change Commute (copyObservable πA πB πC πD)ᴴ (frameMatrix U)
  rw [copyObservable_conjTranspose]
  exact copyObservable_commute_frameMatrix _ _ _ _ U

theorem hermitianImag_copyObservable_commute
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (πA πB πC πD : Equiv.Perm M) (U : Frames A B C D) :
    Commute (hermitianImag (copyObservable πA πB πC πD)) (frameMatrix U) := by
  rw [hermitianImag, imaginaryPart_apply_coe]
  apply Commute.smul_left
  apply Commute.smul_left
  apply Commute.sub_left (copyObservable_commute_frameMatrix πA πB πC πD U)
  change Commute (copyObservable πA πB πC πD)ᴴ (frameMatrix U)
  rw [copyObservable_conjTranspose]
  exact copyObservable_commute_frameMatrix _ _ _ _ U

/-- A proved literal contraction gap gives a Hermitian, frame-independent
observable with distinct real expectations on the actual Haar-averaged states. -/
theorem hermitian_witness_of_contraction_ne
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W V : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (hW : W.IsHermitian) (hV : V.IsHermitian)
    (πA πB πC πD : Equiv.Perm M)
    (hgap : fourContraction W πA πB πC πD ≠ fourContraction V πA πB πC πD) :
    ∃ O : Matrix (Grouped M A B C D) (Grouped M A B C D) ℂ,
      O.IsHermitian ∧ (∀ U : Frames A B C D, Commute O (frameMatrix U)) ∧
        (Matrix.trace (O * fourTwirl W)).re ≠ (Matrix.trace (O * fourTwirl V)).re := by
  let P := copyObservable (A := A) (B := B) (C := C) (D := D) πA πB πC πD
  have hp : Matrix.trace (P * fourTwirl W) ≠ Matrix.trace (P * fourTwirl V) := by
    simpa only [P, trace_copyObservable_fourTwirl] using hgap
  have hX := fourTwirl_isHermitian (M := M) W hW
  have hY := fourTwirl_isHermitian (M := M) V hV
  rcases trace_ne_real_or_imag P (fourTwirl W) (fourTwirl V) hp with hr | hi
  · refine ⟨hermitianReal P, hermitianReal_isHermitian P, ?_, ?_⟩
    · exact fun U => hermitianReal_copyObservable_commute πA πB πC πD U
    · exact trace_real_ne _ _ _ (hermitianReal_isHermitian P) hX hY hr
  · refine ⟨hermitianImag P, hermitianImag_isHermitian P, ?_, ?_⟩
    · exact fun U => hermitianImag_copyObservable_commute πA πB πC πD U
    · exact trace_real_ne _ _ _ (hermitianImag_isHermitian P) hX hY hi

#print axioms Extensions.ObservationHermitianWitness.fourTwirl_isHermitian
#print axioms Extensions.ObservationHermitianWitness.hermitian_witness_of_contraction_ne

end Extensions.ObservationHermitianWitness
