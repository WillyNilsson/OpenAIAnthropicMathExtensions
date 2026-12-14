import Extensions.RepetitionTomography
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Compact density spaces and finite trace-norm color cells

Density matrices are literal positive complex matrices of trace one. Their
compactness and the finite color cells below are proved in the actual finite
matrix space; the cell diameter is bounded in `Tr(sqrt(E†E))`.
-/

noncomputable section

namespace Extensions.RepetitionStateSpace

open Matrix RepetitionGram RepetitionMarginal RepetitionTomography
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {H : Type} [Fintype H] [DecidableEq H]

/-- The actual finite-dimensional quantum state space. -/
def densitySet (H : Type) [Fintype H] : Set (Matrix H H ℂ) :=
  {A | 0 ≤ A ∧ A.trace = 1}

/-- Every density matrix lies below the identity in Loewner order. -/
theorem density_le_one (A : Matrix H H ℂ) (hA : A ∈ densitySet H) : A ≤ 1 := by
  apply sub_nonneg.mp
  apply Matrix.PosSemidef.nonneg
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_one.sub hA.1.posSemidef.isHermitian
  · intro v
    have hq : qform A v ≤ vecSq v := by
      simpa only [Third.rt, hA.2, Complex.one_re, one_mul] using qform_le_trace A hA.1 v
    have haim := (Complex.nonneg_iff.mp (hA.1.posSemidef.dotProduct_mulVec_nonneg v)).2
    have hiim := (Complex.nonneg_iff.mp
      ((show 0 ≤ (1 : Matrix H H ℂ) from zero_le_one).posSemidef.dotProduct_mulVec_nonneg v)).2
    apply Complex.nonneg_iff.mpr
    constructor
    · simpa only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
        ← vecSq_eq_dot, qform] using sub_nonneg.mpr hq
    · simpa only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_im,
        Matrix.one_mulVec] using (sub_eq_zero.mpr (hiim.symm.trans haim)).symm

theorem density_norm_le_one (A : Matrix H H ℂ) (hA : A ∈ densitySet H) : ‖A‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg A hA.1).mpr (density_le_one A hA)

/-- Positivity and unit trace define a closed set in the ordinary matrix topology. -/
theorem isClosed_densitySet : IsClosed (densitySet H) := by
  exact CStarAlgebra.isClosed_nonneg.inter
    (isClosed_eq (traceFunctional H).continuous continuous_const)

/-- The state space is compact, including when it is empty in dimension zero. -/
theorem isCompact_densitySet : IsCompact (densitySet H) := by
  apply Metric.isCompact_of_isClosed_isBounded isClosed_densitySet
  exact isBounded_iff_forall_norm_le.mpr ⟨1, fun A hA => density_norm_le_one A hA⟩

/-- A fixed finite coloring of all matrices whose intersections with the
state space have arbitrarily small diameter in the literal trace norm.
The extra color makes the map total even when the state space is empty. -/
theorem finite_density_coloring (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, ∃ color : Matrix H H ℂ → Fin (q + 1),
      ∀ A ∈ densitySet H, ∀ B ∈ densitySet H,
        color A = color B → traceNorm (A - B) < ε := by
  classical
  let K := ‖traceFunctional H‖
  have hK : 0 < K + 1 := by dsimp [K]; positivity
  let δ := ε / (2 * (K + 1))
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hK)
  obtain ⟨t, _, htfin, htcover⟩ :=
    (isCompact_densitySet (H := H)).finite_cover_balls hδ
  let : Fintype t := htfin.fintype
  have hcover (A : Matrix H H ℂ) (hA : A ∈ densitySet H) :
      ∃ i : Fin (Fintype.card t),
        dist A ((Fintype.equivFin t).symm i).1 < δ := by
    obtain ⟨B, hB⟩ := Set.mem_iUnion.mp (htcover hA)
    obtain ⟨hBt, hAB⟩ := Set.mem_iUnion.mp hB
    refine ⟨Fintype.equivFin t ⟨B, hBt⟩, ?_⟩
    simpa only [Equiv.symm_apply_apply, Metric.mem_ball] using hAB
  choose nearest hnearest using hcover
  let color (A : Matrix H H ℂ) : Fin (Fintype.card t + 1) :=
    if hA : A ∈ densitySet H then (nearest A hA).castSucc else Fin.last _
  refine ⟨Fintype.card t, color, ?_⟩
  intro A hA B hB hc
  have he : nearest A hA = nearest B hB := by
    apply Fin.castSucc_injective
    simpa only [color, dif_pos hA, dif_pos hB] using hc
  let Z := ((Fintype.equivFin t).symm (nearest A hA)).1
  have hAZ : dist A Z < δ := hnearest A hA
  have hBZ : dist B Z < δ := by
    simpa only [Z, he] using hnearest B hB
  have hnorm : ‖A - B‖ < 2 * δ := by
    calc
      ‖A - B‖ = dist A B := (dist_eq_norm A B).symm
      _ ≤ dist A Z + dist B Z := dist_triangle_right A B Z
      _ < δ + δ := add_lt_add hAZ hBZ
      _ = 2 * δ := (two_mul δ).symm
  calc
    traceNorm (A - B) ≤ K * ‖A - B‖ := traceNorm_le_operatorNorm _
    _ ≤ (K + 1) * ‖A - B‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (K + 1) * (2 * δ) := mul_lt_mul_of_pos_left hnorm hK
    _ = ε := by dsimp [δ]; field_simp

#print axioms isCompact_densitySet
#print axioms finite_density_coloring

end Extensions.RepetitionStateSpace
