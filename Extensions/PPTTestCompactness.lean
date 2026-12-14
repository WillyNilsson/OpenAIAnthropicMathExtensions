import Extensions.PPTDistillationChannel
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Compactness and attainment of the actual finite Rains test program

The test set consists of the literal matrix inequalities on `T` and its
partial transpose. Its operator-norm bound follows from `0 ≤ T ≤ I`.
Closedness, finite-dimensional compactness and trace-objective continuity
then supply an attained maximum.
-/

noncomputable section

namespace Extensions.PPTTestCompactness

open Matrix Finset BellCompletion PPTDistillationChannel
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem continuous_partialTranspose :
    Continuous (Third.pt : Mat (A × B) → Mat (A × B)) := by
  apply continuous_matrix
  intro p q
  exact continuous_id.matrix_elem (q.1,p.2) (p.1,q.2)

theorem testFeasible_closed (M : ℝ) :
    IsClosed {T : Mat (A × B) | testFeasible M T} := by
  have hpt := continuous_partialTranspose (A := A) (B := B)
  exact (isClosed_le continuous_const continuous_id).inter
    ((isClosed_le continuous_id continuous_const).inter
      ((isClosed_le continuous_const hpt).inter
        (isClosed_le hpt continuous_const)))

theorem testFeasible_norm_le {M : ℝ} {T : Mat (A × B)} (hT : testFeasible M T) :
    ‖T‖ ≤ ‖(1 : Mat (A × B))‖ :=
  CStarAlgebra.norm_le_norm_of_nonneg_of_le hT.1 hT.2.1

theorem testFeasible_compact (M : ℝ) :
    IsCompact {T : Mat (A × B) | testFeasible M T} := by
  apply (isCompact_closedBall (0 : Mat (A × B)) ‖(1 : Mat (A × B))‖).of_isClosed_subset
    (testFeasible_closed M)
  intro T hT
  simpa only [Metric.mem_closedBall, dist_zero_right] using testFeasible_norm_le hT

omit [Fintype A] [Fintype B] in
theorem zero_testFeasible {M : ℝ} (hM : 0 ≤ M) :
    testFeasible M (0 : Mat (A × B)) := by
  have hI : (0 : Mat (A × B)) ≤ 1 := Matrix.PosSemidef.one.nonneg
  have hb : (0 : Mat (A × B)) ≤ M⁻¹ • (1 : Mat (A × B)) :=
    (Matrix.PosSemidef.one.smul (inv_nonneg.mpr hM)).nonneg
  refine ⟨le_rfl, hI, ?_, ?_⟩
  · change -(M⁻¹ • (1 : Mat (A × B))) ≤ (0 : Mat (A × B))
    exact neg_nonpos.mpr hb
  · change (0 : Mat (A × B)) ≤ M⁻¹ • (1 : Mat (A × B))
    exact hb

omit [DecidableEq A] [DecidableEq B] in
theorem continuous_testObjective (rho : Mat (A × B)) :
    Continuous (fun T : Mat (A × B) => Third.rt (T * rho)) := by
  exact Complex.continuous_re.comp ((continuous_id.matrix_mul continuous_const).matrix_trace)

/-- The literal finite semidefinite test objective attains a maximum for
every nonnegative real budget parameter and every complex input matrix. -/
theorem exists_maximizer (M : ℝ) (hM : 0 ≤ M) (rho : Mat (A × B)) :
    ∃ T : Mat (A × B), testFeasible M T ∧
      ∀ S, testFeasible M S → Third.rt (S * rho) ≤ Third.rt (T * rho) := by
  obtain ⟨T,hT,hmax⟩ := (testFeasible_compact (A := A) (B := B) M).exists_isMaxOn
    ⟨0, zero_testFeasible hM⟩ (continuous_testObjective rho).continuousOn
  exact ⟨T,hT,hmax⟩

end Extensions.PPTTestCompactness
