import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-!
# Probability Haar measure on the actual finite matrix unitary group

This module supplies the measure used for a single unknown helper frame.
Compactness is proved from the actual matrix equations and the entrywise
unitary norm bound.  Haar measure is normalized on the whole group, so its
total mass is exactly one.  The finite matrix index type may be empty; its
unitary group is still nonempty because it contains the identity matrix.

The topology is the usual finite product topology on matrix entries.  The
entrywise sup norm is used only to establish compactness and integrability.
-/

open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Classical Matrix.Norms.Elementwise

noncomputable section

namespace Extensions.ObservationUnitaryHaar

variable (H : Type*) [Fintype H]

/-- The actual matrix unitary group is a closed bounded subset of a finite
dimensional matrix space, including in dimension zero. -/
theorem isCompact_unitaryGroup :
    IsCompact (Matrix.unitaryGroup H ℂ : Set (Matrix H H ℂ)) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_unitary (R := Matrix H H ℂ)
  · exact isBounded_iff_forall_norm_le.mpr
      ⟨1, fun _ hU => entrywise_sup_norm_bound_of_unitary hU⟩

instance instCompactSpaceUnitaryGroup : CompactSpace (Matrix.unitaryGroup H ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup H)

/-- Use the Borel measurable structure of the usual matrix topology. -/
instance instMeasurableSpaceUnitaryGroup : MeasurableSpace (Matrix.unitaryGroup H ℂ) :=
  borel (Matrix.unitaryGroup H ℂ)

instance instBorelSpaceUnitaryGroup : BorelSpace (Matrix.unitaryGroup H ℂ) :=
  ⟨rfl⟩

/-- Haar measure normalized on the entire matrix unitary group. -/
def unitaryHaar : Measure (Matrix.unitaryGroup H ℂ) :=
  haarMeasure (⊤ : PositiveCompacts (Matrix.unitaryGroup H ℂ))

@[simp]
theorem unitaryHaar_univ : unitaryHaar H Set.univ = 1 :=
  haarMeasure_self

instance instIsProbabilityMeasureUnitaryHaar : IsProbabilityMeasure (unitaryHaar H) where
  measure_univ := unitaryHaar_univ H

instance instIsHaarMeasureUnitaryHaar : IsHaarMeasure (unitaryHaar H) := by
  unfold unitaryHaar
  infer_instance

instance instIsMulLeftInvariantUnitaryHaar : IsMulLeftInvariant (unitaryHaar H) := by
  infer_instance

variable {H}

/-- Every continuous finite-matrix observable is integrable against the
normalized unitary Haar law.  This interface also applies to scalar and
other normed-vector-valued observables. -/
theorem integrable_of_continuous {V : Type*} [NormedAddCommGroup V]
    {f : Matrix.unitaryGroup H ℂ → V} (hf : Continuous f) :
    Integrable f (unitaryHaar H) := by
  simpa only [integrableOn_univ] using
    hf.continuousOn.integrableOn_compact (μ := unitaryHaar H) isCompact_univ

/-- Left multiplication by a fixed actual unitary preserves this normalized
measure. -/
theorem map_mul_left (U : Matrix.unitaryGroup H ℂ) :
    Measure.map (fun V => U * V) (unitaryHaar H) = unitaryHaar H :=
  map_mul_left_eq_self (unitaryHaar H) U

/-- The change of variable used to prove collective-unitary invariance of
the single-frame Haar twirl. -/
theorem integral_mul_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Matrix.unitaryGroup H ℂ → V) (U : Matrix.unitaryGroup H ℂ) :
    (∫ W, f (U * W) ∂unitaryHaar H) = ∫ W, f W ∂unitaryHaar H :=
  integral_mul_left_eq_self f U

/-- Matrix-entry evaluation is continuous on the actual unitary group. -/
theorem continuous_entry (i j : H) :
    Continuous (fun U : Matrix.unitaryGroup H ℂ => U i j) := by
  exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

/-- The actual matrix-valued embedding of the unitary group is continuous. -/
theorem continuous_matrix :
    Continuous (fun U : Matrix.unitaryGroup H ℂ => (U : Matrix H H ℂ)) :=
  continuous_subtype_val

end Extensions.ObservationUnitaryHaar
