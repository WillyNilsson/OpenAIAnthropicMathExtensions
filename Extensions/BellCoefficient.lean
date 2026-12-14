import Extensions.BellCompletion
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Coefficient-side hypotheses for Bell completion

This file derives the needed scalar operator bound from entrywise row
budgets, rather than assuming a matrix domination conclusion.  The uniform
absolute row sum is the property used by Bell-sign Fourier matrices.
-/

noncomputable section

namespace Extensions
namespace BellCoefficient

open Matrix Finset BellCompletion
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A Hermitian positive matrix is bounded by its maximal absolute row sum.
The proof uses the matrix Gershgorin theorem with real eigenvalues. -/
theorem le_scalar_of_abs_rows (C : Matrix I I ℝ)
    (hC : 0 ≤ C.map Complex.ofReal) {b : ℝ}
    (hrow : ∀ i, ∑ j, |C i j| ≤ b) :
    C.map Complex.ofReal ≤ b • (1 : Mat I) := by
  let A : Mat I := b • (1 : Mat I) - C.map Complex.ofReal
  have hA : A.IsHermitian :=
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all b)).sub hC.posSemidef.isHermitian
  apply Matrix.le_iff.mpr
  change A.PosSemidef
  rw [hA.posSemidef_iff_eigenvalues_nonneg]
  intro t
  change (0 : ℝ) ≤ hA.eigenvalues t
  have heig : Module.End.HasEigenvalue A.toLin' (hA.eigenvalues t : ℂ) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
      hA.spectrum_eq_image_range]
    exact ⟨_, ⟨t, rfl⟩, rfl⟩
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball heig
  rw [mem_closedBall_iff_norm'] at hk
  have hdiag : 0 ≤ C k k := by
    have hh := hC.posSemidef.diag_nonneg (i := k)
    change (0 : ℂ) ≤ (C k k : ℂ) at hh
    exact_mod_cast hh
  have hrad : (∑ j ∈ Finset.univ.erase k, ‖A k j‖) ≤ b - C k k := by
    calc
      _ = ∑ j ∈ Finset.univ.erase k, |C k j| := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        simp [A, Ne.symm hjk]
      _ = (∑ j, |C k j|) - |C k k| := Finset.sum_erase_eq_sub (Finset.mem_univ k)
      _ ≤ b - C k k := by rw [abs_of_nonneg hdiag]; exact sub_le_sub_right (hrow k) _
  have hdiagA : A k k = ((b - C k k : ℝ) : ℂ) := by
    simp [A]
  rw [hdiagA, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hk
  have hab := hk.trans hrad
  have hleft := (abs_le.mp hab).2
  linarith

omit [DecidableEq I] in
/-- Equal absolute row sums force their common value to be the average
entrywise budget, including the exact cardinality factor. -/
lemma abs_rows_average [Nonempty I] (C : Matrix I I ℝ) {b : ℝ}
    (hrow : ∀ i, ∑ j, |C i j| = b) :
    b = budget C / (Fintype.card I : ℝ) := by
  have hd : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : budget C = (Fintype.card I : ℝ) * b := by
    simp [budget, hrow]
  rw [hb]
  field_simp

/-- A complete physical completion from entrywise, rather than spectral,
uniform-row hypotheses. -/
theorem completion_of_uniform_rows [Nontrivial I] (C : Matrix I I ℝ)
    (hC : 0 ≤ C.map Complex.ofReal) (hs : ∀ i j, C j i = C i j)
    {a b M : ℝ} (hd : ∀ i, C i i = a) (ha : 0 ≤ a)
    (hrow : ∀ i, ∑ j, |C i j| = b)
    (hmass : (Fintype.card I : ℝ) * a ≤ 1) (hM : 1 ≤ M)
    (hBM : budget C ≤ M) :
    Nonempty (CompletionCertificate C M) := by
  apply exists_completion C hC hs hd ha hmass hM hBM
  rw [← abs_rows_average C hrow]
  exact le_scalar_of_abs_rows C hC (fun i => (hrow i).le)

end BellCoefficient

end Extensions
