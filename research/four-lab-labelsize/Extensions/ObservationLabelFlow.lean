import Extensions.ObservationLabelGrid
import Extensions.ObservationLabelODE
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The actual scaled moving-node field

The coordinates use the ordinary finite-function supremum norm. The field is
the literal moving-label equation divided by its positive coordinate scales.
Its compact-box regularity and speed bound feed the bounded Picard theorem;
no quantitative bound on the Lipschitz constant is needed.
-/

noncomputable section

open Set Metric Finset
open scoped BigOperators NNReal

namespace Extensions.ObservationLabelFlow

open ObservationLabelGrid ObservationLabelODE

abbrev NodeSpace (k : ℕ) := Fin (k - 1) → ℝ

/-- The literal vector field for the rescaled displacements. -/
def scaledField (k : ℕ) (δ t : ℝ) (z : NodeSpace k) (i : Fin (k - 1)) : ℝ :=
  -(addedMultiplicity k δ : ℝ) * t * coefficient t (affineNode (scale k δ) z) i /
    ((nodeMultiplicity k i : ℝ) * affineNode (scale k δ) z i *
      (scale k δ * Real.sqrt (nodeNumber i)))

def speedBound (k : ℕ) (δ : ℝ) : ℝ := 64 / (scale k δ ^ 2 * (k : ℝ) ^ 3)

private theorem cast_pos {k : ℕ} (hk : 0 < k) : 0 < (k : ℝ) := by exact_mod_cast hk

theorem scale_pos {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) : 0 < scale k δ := by
  have hk' := cast_pos hk
  unfold scale
  positivity

theorem nodeMultiplicity_lower {m : ℕ} (k : ℕ) (i : Fin m) :
    (k : ℝ) ^ 3 / (nodeNumber i ^ 3 * Real.sqrt (nodeNumber i)) ≤
      (nodeMultiplicity k i : ℝ) := Nat.le_ceil _

theorem nodeMultiplicity_pos {m k : ℕ} (hk : 0 < k) (i : Fin m) :
    0 < nodeMultiplicity k i := by
  have hk' := cast_pos hk
  have hi := nodeNumber_pos i
  have hs := sqrt_nodeNumber_pos i
  apply Nat.ceil_pos.mpr
  positivity

theorem addedMultiplicity_lower (k : ℕ) (δ : ℝ) :
    65536 * (k : ℝ) ^ 3 / δ ^ 2 ≤ (addedMultiplicity k δ : ℝ) := Nat.le_ceil _

theorem addedMultiplicity_pos {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) :
    0 < addedMultiplicity k δ := by
  have hk' := cast_pos hk
  apply Nat.ceil_pos.mpr
  positivity

theorem endTime_pos {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) :
    0 < endTime k δ := by
  have hN : 0 < (addedMultiplicity k δ : ℝ) := by exact_mod_cast addedMultiplicity_pos hk hδ
  exact one_div_pos.mpr hN

theorem addedMultiplicity_mul_endTime {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) :
    (addedMultiplicity k δ : ℝ) * endTime k δ = 1 := by
  have hN : (addedMultiplicity k δ : ℝ) ≠ 0 := by
    exact_mod_cast (addedMultiplicity_pos hk hδ).ne'
  simp [endTime, hN]

theorem speedBound_pos {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) :
    0 < speedBound k δ := by
  have hk' := cast_pos hk
  have hh := scale_pos hk hδ
  unfold speedBound
  positivity

theorem speedBound_eq {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) :
    speedBound k δ = 1024 * (k : ℝ) ^ 3 / δ ^ 2 := by
  have hk' := (cast_pos hk).ne'
  have hδ' := hδ.ne'
  unfold speedBound scale
  field_simp
  ring

theorem speedBound_mul_endTime {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) :
    speedBound k δ * endTime k δ ≤ rho := by
  have hN : 0 < (addedMultiplicity k δ : ℝ) := by exact_mod_cast addedMultiplicity_pos hk hδ
  have hbound := addedMultiplicity_lower k δ
  rw [endTime, mul_one_div, div_le_iff₀ hN, speedBound_eq hk hδ]
  dsimp [rho]
  rw [mul_div_assoc] at hbound ⊢
  linarith

theorem endTime_le_scale {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ : 0 < δ)
    (hδmax : δ ≤ 1 / 4) : endTime k δ ≤ scale k δ / 128 := by
  have hk' := cast_pos hk
  have hh := scale_pos hk hδ
  have hN : 0 < 65536 * (k : ℝ) ^ 3 / δ ^ 2 := by positivity
  have hbound : endTime k δ ≤ 1 / (65536 * (k : ℝ) ^ 3 / δ ^ 2) :=
    one_div_le_one_div_of_le hN (addedMultiplicity_lower k δ)
  have heq : 1 / (65536 * (k : ℝ) ^ 3 / δ ^ 2) = scale k δ * δ / 16384 := by
    unfold scale
    field_simp
    ring
  rw [heq] at hbound
  have hmul := mul_le_mul_of_nonneg_left hδmax hh.le
  nlinarith

/-- The affine coordinates are smooth jointly in time and displacement. -/
theorem affineNode_contDiff (h : ℝ) {m : ℕ} (i : Fin m) :
    ContDiff ℝ 1 (fun q : ℝ × (Fin m → ℝ) ↦ affineNode h q.2 i) := by
  unfold affineNode
  fun_prop

/-- Noncollision on the closed box gives joint `C¹` regularity of the actual field. -/
theorem scaledField_contDiffOn {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) :
    ContDiffOn ℝ 1 (Function.uncurry (scaledField k δ))
      (Icc 0 (endTime k δ) ×ˢ closedBall (0 : NodeSpace k) rho) := by
  let S := Icc 0 (endTime k δ) ×ˢ closedBall (0 : NodeSpace k) rho
  have hh := scale_pos hk hδ
  have hbox (q : ℝ × NodeSpace k) (hq : q ∈ S) :
      NodeBox (scale k δ) (affineNode (scale k δ) q.2) := by
    apply affineNode_mem_box hh.le
    simpa only [mem_closedBall, dist_zero_right] using hq.2
  have ha (i : Fin (k - 1)) :
      ContDiffOn ℝ 1 (fun q : ℝ × NodeSpace k ↦ affineNode (scale k δ) q.2 i) S :=
    (affineNode_contDiff (scale k δ) i).contDiffOn
  apply contDiffOn_pi.mpr
  intro i
  have hc : ContDiffOn ℝ 1
      (fun q : ℝ × NodeSpace k ↦ coefficient q.1 (affineNode (scale k δ) q.2) i) S := by
    unfold coefficient
    apply contDiffOn_prod
    intro j hj
    apply (contDiff_fst.contDiffOn.sub (ha j)).div ((ha i).sub (ha j))
    intro q hq
    apply sub_ne_zero.mpr
    intro hij
    exact (mem_erase.mp hj).1 ((box_distinct hh (hbox q hq) hij).symm)
  change ContDiffOn ℝ 1
    (fun q : ℝ × NodeSpace k ↦
      -(addedMultiplicity k δ : ℝ) * q.1 * coefficient q.1 (affineNode (scale k δ) q.2) i /
        ((nodeMultiplicity k i : ℝ) * affineNode (scale k δ) q.2 i *
          (scale k δ * Real.sqrt (nodeNumber i)))) S
  apply ((contDiffOn_const.mul contDiff_fst.contDiffOn).mul hc).div
    ((contDiffOn_const.mul (ha i)).mul contDiffOn_const)
  intro q hq
  have hL : 0 < (nodeMultiplicity k i : ℝ) := by exact_mod_cast nodeMultiplicity_pos hk i
  have hy := box_pos hh (hbox q hq) i
  have hs := sqrt_nodeNumber_pos i
  positivity

/-- The multiplicity lower bound and the coefficient bound control each actual
scaled velocity. The latter premise is discharged by the node-estimate module. -/
theorem scaledField_component_bound_of_coefficient {k : ℕ} {δ t : ℝ}
    (hk : 0 < k) (hδ : 0 < δ) (ht : 0 ≤ t) (z : NodeSpace k) (hz : ‖z‖ ≤ rho)
    (i : Fin (k - 1))
    (hc : |coefficient t (affineNode (scale k δ) z) i| ≤ 8 / nodeNumber i) :
    |scaledField k δ t z i| ≤
      64 * (addedMultiplicity k δ : ℝ) * t / (scale k δ ^ 2 * (k : ℝ) ^ 3) := by
  have hk' := cast_pos hk
  have hh := scale_pos hk hδ
  have hi := nodeNumber_pos i
  have hs := sqrt_nodeNumber_pos i
  have hbox := affineNode_mem_box hh.le z hz
  have hy := box_pos hh hbox i
  have hyLower := box_lower hh hbox i
  have hL : 0 < (nodeMultiplicity k i : ℝ) := by exact_mod_cast nodeMultiplicity_pos hk i
  have hN : 0 ≤ (addedMultiplicity k δ : ℝ) := Nat.cast_nonneg _
  have hden : 0 < (nodeMultiplicity k i : ℝ) * affineNode (scale k δ) z i *
      (scale k δ * Real.sqrt (nodeNumber i)) := by positivity
  have hdenLower :
      scale k δ ^ 2 * (k : ℝ) ^ 3 / (8 * nodeNumber i) ≤
        (nodeMultiplicity k i : ℝ) * affineNode (scale k δ) z i *
          (scale k δ * Real.sqrt (nodeNumber i)) := by
    calc
      scale k δ ^ 2 * (k : ℝ) ^ 3 / (8 * nodeNumber i) =
          ((k : ℝ) ^ 3 / (nodeNumber i ^ 3 * Real.sqrt (nodeNumber i))) *
            (scale k δ * nodeNumber i ^ 2 / 8) *
              (scale k δ * Real.sqrt (nodeNumber i)) := by
        field_simp [hi.ne', hs.ne']
      _ ≤ (nodeMultiplicity k i : ℝ) * affineNode (scale k δ) z i *
          (scale k δ * Real.sqrt (nodeNumber i)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (nodeMultiplicity_lower k i) hyLower (by positivity) hL.le)
          (by positivity)
  calc
    |scaledField k δ t z i| =
        ((addedMultiplicity k δ : ℝ) * t *
          |coefficient t (affineNode (scale k δ) z) i|) /
          ((nodeMultiplicity k i : ℝ) * affineNode (scale k δ) z i *
            (scale k δ * Real.sqrt (nodeNumber i))) := by
      rw [scaledField, abs_div, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg hN, abs_of_nonneg ht, abs_of_pos hden]
    _ ≤ ((addedMultiplicity k δ : ℝ) * t * (8 / nodeNumber i)) /
          ((nodeMultiplicity k i : ℝ) * affineNode (scale k δ) z i *
            (scale k δ * Real.sqrt (nodeNumber i))) :=
      (div_le_div_iff_of_pos_right hden).2
        (mul_le_mul_of_nonneg_left hc (mul_nonneg hN ht))
    _ ≤ ((addedMultiplicity k δ : ℝ) * t * (8 / nodeNumber i)) /
          (scale k δ ^ 2 * (k : ℝ) ^ 3 / (8 * nodeNumber i)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hdenLower
    _ = 64 * (addedMultiplicity k δ : ℝ) * t / (scale k δ ^ 2 * (k : ℝ) ^ 3) := by
      field_simp [hi.ne', hh.ne', hk'.ne']
      ring

/-- The finite-function supremum norm incurs no factor from the number of nodes. -/
theorem scaledField_norm_le_of_coefficient {k : ℕ} {δ t : ℝ}
    (hk : 0 < k) (hδ : 0 < δ) (ht : t ∈ Icc 0 (endTime k δ))
    (z : NodeSpace k) (hz : ‖z‖ ≤ rho)
    (hc : ∀ i, |coefficient t (affineNode (scale k δ) z) i| ≤ 8 / nodeNumber i) :
    ‖scaledField k δ t z‖ ≤ speedBound k δ := by
  have hM := speedBound_pos hk hδ
  have hNt : (addedMultiplicity k δ : ℝ) * t ≤ 1 := by
    calc
      (addedMultiplicity k δ : ℝ) * t ≤
          (addedMultiplicity k δ : ℝ) * endTime k δ :=
        mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg _)
      _ = 1 := addedMultiplicity_mul_endTime hk hδ
  apply (pi_norm_le_iff_of_nonneg hM.le).mpr
  intro i
  rw [Real.norm_eq_abs]
  refine (scaledField_component_bound_of_coefficient hk hδ ht.1 z hz i (hc i)).trans ?_
  calc
    64 * (addedMultiplicity k δ : ℝ) * t / (scale k δ ^ 2 * (k : ℝ) ^ 3) =
        speedBound k δ * ((addedMultiplicity k δ : ℝ) * t) := by unfold speedBound; ring
    _ ≤ speedBound k δ * 1 := mul_le_mul_of_nonneg_left hNt hM.le
    _ = speedBound k δ := mul_one _

/-- Bounded Picard existence for the literal unscaled nodes, with the coefficient
estimate kept visible until the quantitative product theorem is applied. -/
theorem exists_node_curve_of_coefficient {k : ℕ} {δ : ℝ}
    (hk : 0 < k) (hδ : 0 < δ)
    (hc : ∀ t ∈ Icc 0 (endTime k δ), ∀ z : NodeSpace k, ‖z‖ ≤ rho →
      ∀ i, |coefficient t (affineNode (scale k δ) z) i| ≤ 8 / nodeNumber i) :
    ∃ y : ℝ → NodeSpace k, Continuous y ∧ y 0 = baseNode (scale k δ) ∧
      (∀ t, NodeBox (scale k δ) (y t)) ∧
      ∀ t ∈ Icc 0 (endTime k δ), ∀ i,
        HasDerivWithinAt (fun u ↦ y u i)
          (-(addedMultiplicity k δ : ℝ) * t * coefficient t (y t) i /
            ((nodeMultiplicity k i : ℝ) * y t i))
          (Icc 0 (endTime k δ)) t := by
  have hh := scale_pos hk hδ
  let a : ℝ≥0 := .mk rho rho_pos.le
  let L : ℝ≥0 := .mk (speedBound k δ) (speedBound_pos hk hδ).le
  have hs : ∀ t ∈ Icc 0 (endTime k δ), ∀ z ∈ closedBall (0 : NodeSpace k) a,
      ‖scaledField k δ t z‖ ≤ L := by
    intro t ht z hz
    have hz' : ‖z‖ ≤ rho := by simpa [a] using hz
    exact scaledField_norm_le_of_coefficient hk hδ ht z hz' (hc t ht z hz')
  obtain ⟨z, hzc, hz₀, hzb, hzd⟩ :=
    exists_bounded_solution_of_contDiffOn (f := scaledField k δ)
      (endTime_pos hk hδ).le (scaledField_contDiffOn hk hδ) hs
      (speedBound_mul_endTime hk hδ)
  have hzNorm (t : ℝ) : ‖z t‖ ≤ rho := by
    simpa [a] using hzb t
  refine ⟨fun t ↦ affineNode (scale k δ) (z t), ?_, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    unfold affineNode
    fun_prop
  · ext i
    simp [affineNode, hz₀]
  · exact fun t ↦ affineNode_mem_box hh.le (z t) (hzNorm t)
  · intro t ht i
    have hzi := (hasDerivWithinAt_pi.mp (hzd t ht)) i
    have hyi := (hzi.const_mul (scale k δ * Real.sqrt (nodeNumber i))).const_add
      (baseNode (scale k δ) i)
    have hL : 0 < (nodeMultiplicity k i : ℝ) := by exact_mod_cast nodeMultiplicity_pos hk i
    have hy := box_pos hh (affineNode_mem_box hh.le (z t) (hzNorm t)) i
    have hsqrt := sqrt_nodeNumber_pos i
    have heq : (scale k δ * Real.sqrt (nodeNumber i)) * scaledField k δ t (z t) i =
        -(addedMultiplicity k δ : ℝ) * t *
          coefficient t (affineNode (scale k δ) (z t)) i /
            ((nodeMultiplicity k i : ℝ) * affineNode (scale k δ) (z t) i) := by
      unfold scaledField
      field_simp [hL.ne', hy.ne', hh.ne', hsqrt.ne']
    rw [heq] at hyi
    exact hyi

end Extensions.ObservationLabelFlow
