import Extensions.BellDilution

/-!
# Finite channels from positive Choi matrices

The completely positive conclusion here is proved for every finite ancilla
by an explicit square-root Kraus factorization. It is not assumed as a Choi
criterion. The output partial trace gives trace preservation directly.
-/

noncomputable section

namespace Extensions
namespace BellChannelCore

open Matrix Finset BellCompletion
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker

variable {In Out R : Type} [Fintype In] [Fintype Out] [Fintype R]
  [DecidableEq In] [DecidableEq Out]

/-- Matrix action associated with the unnormalized Choi matrix. -/
def fromChoi (J : Mat (In × Out)) (rho : Mat In) : Mat Out :=
  Matrix.of fun a b => ∑ i, ∑ j, J (i,a) (j,b) * rho i j

/-- Partial trace over the output of the Choi matrix. -/
def outputTrace (J : Mat (In × Out)) : Mat In :=
  Matrix.of fun i j => ∑ a, J (i,a) (j,a)

/-- Kraus operator read from one column of a Choi square root. -/
def kraus (V : Matrix (In × Out) R ℂ) (r : R) : Matrix Out In ℂ :=
  Matrix.of fun a i => V (i,a) r

omit [Fintype Out] [DecidableEq In] [DecidableEq Out] in
lemma factor_action (V : Matrix (In × Out) R ℂ) (rho : Mat In) :
    fromChoi (V * Vᴴ) rho = ∑ r, kraus V r * rho * (kraus V r)ᴴ := by
  ext a b
  simp only [fromChoi, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.sum_apply, kraus, Finset.sum_mul]
  calc
    _ = ∑ j : In, ∑ i : In, ∑ r : R,
        (V (i,a) r * star (V (j,b) r)) * rho i j := Finset.sum_comm
    _ = ∑ j : In, ∑ r : R, ∑ i : In,
        (V (i,a) r * star (V (j,b) r)) * rho i j := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ r : R, ∑ j : In, ∑ i : In,
        (V (i,a) r * star (V (j,b) r)) * rho i j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring

variable {Anc : Type} [Fintype Anc] [DecidableEq Anc]

/-- Identity amplification on an arbitrary finite ancillary system. -/
def amplify (J : Mat (In × Out)) (rho : Mat (Anc × In)) : Mat (Anc × Out) :=
  Matrix.of fun p q => fromChoi J (rho.submatrix (Prod.mk p.1) (Prod.mk q.1)) p.2 q.2

omit [Fintype Out] [DecidableEq In] [DecidableEq Out] in
lemma tensor_sandwich_entry (K : Matrix Out In ℂ) (rho : Mat (Anc × In))
    (a b : Anc) (x y : Out) :
    (((1 : Mat Anc) ⊗ₖ K) * rho * ((1 : Mat Anc) ⊗ₖ K)ᴴ) (a,x) (b,y) =
      (K * rho.submatrix (Prod.mk a) (Prod.mk b) * Kᴴ) x y := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    ite_mul, apply_ite]

omit [Fintype Out] [DecidableEq In] [DecidableEq Out] in
lemma factor_amplify (V : Matrix (In × Out) R ℂ) (rho : Mat (Anc × In)) :
    amplify (V * Vᴴ) rho =
      ∑ r, ((1 : Mat Anc) ⊗ₖ kraus V r) * rho * ((1 : Mat Anc) ⊗ₖ kraus V r)ᴴ := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [amplify, Matrix.of_apply, factor_action, Matrix.sum_apply,
    tensor_sandwich_entry]

/-- Complete positivity at every finite ancillary dimension, derived from
an explicit Kraus factorization of the positive Choi matrix. -/
theorem completely_positive (J : Mat (In × Out)) (hJ : 0 ≤ J)
    (rho : Mat (Anc × In)) (hrho : 0 ≤ rho) : 0 ≤ amplify J rho := by
  let V := CFC.sqrt J
  have hV : V.IsHermitian := (CFC.sqrt_nonneg J).posSemidef.isHermitian
  have hVV : V * Vᴴ = J := by
    rw [hV.eq]
    exact CFC.sqrt_mul_sqrt_self J hJ
  rw [← hVV, factor_amplify]
  exact Finset.sum_nonneg fun r _ =>
    (hrho.posSemidef.mul_mul_conjTranspose_same ((1 : Mat Anc) ⊗ₖ kraus V r)).nonneg

omit [Fintype R] [DecidableEq Out] in
/-- The output partial trace identity proves trace preservation of the map
on every input matrix, not only on density matrices. -/
theorem trace_preserving (J : Mat (In × Out)) (hJ : outputTrace J = 1)
    (rho : Mat In) : (fromChoi J rho).trace = rho.trace := by
  simp only [Matrix.trace, Matrix.diag, fromChoi, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have hentry (j : In) : ∑ a, J (i,a) (j,a) = if i = j then 1 else 0 := by
    have hh := congrArg (fun A : Mat In => A i j) hJ
    simpa [outputTrace, Matrix.one_apply] using hh
  simp only [← Finset.sum_mul, hentry, ite_mul, one_mul, zero_mul]
  simp

omit [Fintype R] [DecidableEq Out] in
lemma trace_eq_one_of_nonneg (Y : Mat Out) (hY : 0 ≤ Y) (hn : Third.rt Y = 1) :
    Y.trace = 1 := by
  apply Complex.ext
  · exact hn
  · exact (Complex.nonneg_iff.mp hY.posSemidef.trace_nonneg).2.symm

end BellChannelCore

end Extensions
