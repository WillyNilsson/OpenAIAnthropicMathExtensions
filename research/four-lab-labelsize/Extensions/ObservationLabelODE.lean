import Mathlib.Analysis.ODE.ExistUnique

/-!
# Bounded Picard solutions for moving label nodes

The public differential-form Picard endpoint omits the range bound retained by
its construction. This wrapper exports the same fixed-point solution together
with continuity and its closed-ball range. The extension outside the specified
time interval is constant at the endpoints; no ODE is claimed there.
-/

noncomputable section

open Set Metric ODE
open scoped NNReal

namespace Extensions.ObservationLabelODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax}
  {x₀ x : E} {a r L K : ℝ≥0}

/-- Picard existence with the actual closed-ball range of the constructed curve. -/
theorem exists_bounded_solution
    (hf : IsPicardLindelof f t₀ x₀ a r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → E, Continuous α ∧ α t₀ = x ∧
      (∀ t, α t ∈ closedBall x₀ a) ∧
      ∀ t ∈ Icc tmin tmax,
        HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t := by
  obtain ⟨α, hα⟩ := FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, α.continuous_compProj, ?_, ?_, ?_⟩
  · rw [FunSpace.compProj_val, ← hα, FunSpace.next_apply₀]
  · exact fun _ ↦ α.compProj_mem_closedBall hf.mul_max_le
  · intro t ht
    apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun _ _ ↦ α.compProj_mem_closedBall hf.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]

/-- The centered initial-value form used by the scaled label box. -/
theorem exists_bounded_solution_zero
    (hf : IsPicardLindelof f t₀ x₀ a 0 L K) :
    ∃ α : ℝ → E, Continuous α ∧ α t₀ = x₀ ∧
      (∀ t, α t ∈ closedBall x₀ a) ∧
      ∀ t ∈ Icc tmin tmax,
        HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t :=
  exists_bounded_solution hf (mem_closedBall_self le_rfl)

/-- A compact convex time-box supplies a uniform spatial Lipschitz constant from
joint `C¹` regularity. Only the speed-times-time bound limits the interval. -/
theorem exists_bounded_solution_of_contDiffOn [ProperSpace E]
    {T : ℝ} (hT : 0 ≤ T) {x₀ : E} {a L : ℝ≥0}
    (hregular : ContDiffOn ℝ 1 (Function.uncurry f)
      (Icc 0 T ×ˢ closedBall x₀ a))
    (hspeed : ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall x₀ a, ‖f t z‖ ≤ L)
    (htime : (L : ℝ) * T ≤ a) :
    ∃ α : ℝ → E, Continuous α ∧ α 0 = x₀ ∧
      (∀ t, α t ∈ closedBall x₀ a) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt α (f t (α t)) (Icc 0 T) t := by
  obtain ⟨K, hK⟩ := hregular.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc 0 T).prod (convex_closedBall x₀ (a : ℝ)))
    (isCompact_Icc.prod (isCompact_closedBall x₀ (a : ℝ)))
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  have hf : IsPicardLindelof f t₀ x₀ a 0 L K := by
    constructor
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      simpa using hK.dist_le_mul (t, z) ⟨ht, hz⟩ (t, w) ⟨ht, hw⟩
    · intro z hz
      have hpair : ContinuousOn (fun t : ℝ ↦ (t, z)) (Icc 0 T) := by fun_prop
      exact hregular.continuousOn.comp hpair (fun _ ht ↦ ⟨ht, hz⟩)
    · exact hspeed
    · simpa [t₀, max_eq_left hT] using htime
  exact exists_bounded_solution_zero hf

end Extensions.ObservationLabelODE
