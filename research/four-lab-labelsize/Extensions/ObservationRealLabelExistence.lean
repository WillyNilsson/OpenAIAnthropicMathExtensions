import Extensions.ObservationLabelLagrange
import Extensions.ObservationLabelFlow
import Extensions.ObservationLabelMomentsExact
import Extensions.ObservationLabelCounts
import Extensions.ObservationRealLabelAssembly

/-!
# Uniform existence of the optimized real observation labels

Every hypothesis of the finite-label assembly is discharged here by the
actual moving-node construction. The only external parameters are k >= 3
and 0 < delta <= 1/4. The absolute label-count constant is 131072.
-/

noncomputable section

open scoped BigOperators
open Set Finset

namespace Extensions.ObservationRealLabelExistence

open ObservationLabelGrid ObservationLabelLagrange ObservationLabelFlow
open ObservationLabelMomentsExact ObservationLabelCounts
open ObservationRealLabelConditions ObservationRealLabelAssembly

/-- The literal integer multiplicities determine a finite orthogonal label register. -/
abbrev ConstructedLabel (k : ℕ) (δ : ℝ) :=
  Label (addedMultiplicity k δ) (fun i : Fin (k - 1) => nodeMultiplicity k i)

def constructedColor (k : ℕ) (δ : ℝ) : ConstructedLabel k δ → Bool :=
  color (addedMultiplicity k δ) (fun i : Fin (k - 1) => nodeMultiplicity k i)

/-- The actual moving-node differential equation has a bounded solution for
the entire required interval. Its quantitative coefficient estimate is proved,
not an existence premise. -/
theorem exists_node_curve {k : ℕ} {δ : ℝ}
    (hk : 0 < k) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) :
    ∃ y : ℝ → NodeSpace k, Continuous y ∧ y 0 = baseNode (scale k δ) ∧
      (∀ t, NodeBox (scale k δ) (y t)) ∧
      ∀ t ∈ Icc 0 (endTime k δ), ∀ i,
        HasDerivWithinAt (fun u => y u i)
          (-(addedMultiplicity k δ : ℝ) * t * coefficient t (y t) i /
            ((nodeMultiplicity k i : ℝ) * y t i))
          (Icc 0 (endTime k δ)) t := by
  apply exists_node_curve_of_coefficient hk hδ
  intro t ht z hz i
  exact coefficient_bound (scale_pos hk hδ)
    (affineNode_mem_box (scale_pos hk hδ).le z hz) ht.1
    (ht.2.trans (endTime_le_scale hk hδ hδmax)) i

/-- Positive normalized finite real labels with exact cancellation through k,
a nonzero next moment, negative mass at most delta, and the cubic label count.
All moment, positivity, mass and counting obligations are proved internally. -/
theorem exists_real_labels (k : ℕ) (δ : ℝ)
    (hk : 3 ≤ k) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) :
    ∃ p : ConstructedLabel k δ → ℝ,
      LabelConditions k δ 131072 p (constructedColor k δ) := by
  have hk0 : 0 < k := by omega
  have hh := scale_pos hk0 hδ
  have hT := endTime_pos hk0 hδ
  have hN := ObservationLabelFlow.addedMultiplicity_pos hk0 hδ
  have hL : ∀ i : Fin (k - 1), 0 < nodeMultiplicity k i :=
    ObservationLabelFlow.nodeMultiplicity_pos hk0
  have hx : ∀ i : Fin (k - 1), 0 < baseNode (scale k δ) i := by
    intro i
    have hi := one_le_nodeNumber i
    unfold baseNode
    exact mul_pos hh (sq_pos_of_pos (by linarith))
  obtain ⟨y, hcont, hy0, hbox, hderiv⟩ := exists_node_curve hk0 hδ hδmax
  have hy : ∀ t ∈ Icc 0 (endTime k δ), ∀ i, y t i ≠ 0 := by
    intro t _ i
    exact (box_pos hh (hbox t) i).ne'
  have habove : ∀ t ∈ Icc 0 (endTime k δ), ∀ i, t < y t i := by
    intro t ht i
    exact t_lt_node hh (hbox t) (ht.2.trans (endTime_le_scale hk0 hδ hδmax)) i
  have hinj : ∀ t ∈ Icc 0 (endTime k δ), Function.Injective (y t) :=
    fun t _ => box_distinct hh (hbox t)
  have hL0 : ∀ i : Fin (k - 1), (nodeMultiplicity k i : ℝ) ≠ 0 := by
    intro i
    exact_mod_cast (hL i).ne'
  have hmom : ∀ j, 2 ≤ j → j ≤ k →
      (addedMultiplicity k δ : ℝ) * endTime k δ ^ j +
        ∑ i, (nodeMultiplicity k i : ℝ) *
          (y (endTime k δ) i ^ j - baseNode (scale k δ) i ^ j) = 0 := by
    intro j hj hjk
    have h := momentDifference_eq_zero (addedMultiplicity k δ : ℝ) (endTime k δ)
      (fun i => (nodeMultiplicity k i : ℝ)) (baseNode (scale k δ)) y
      hT hy0 hL0 hy hinj hderiv (j - 2) (by omega)
      (endTime k δ) (right_mem_Icc.mpr hT.le)
    simpa only [momentDifference, show j - 2 + 2 = j by omega] using h
  have hnext : (addedMultiplicity k δ : ℝ) * endTime k δ ^ (k + 1) +
      ∑ i, (nodeMultiplicity k i : ℝ) *
        (y (endTime k δ) i ^ (k + 1) - baseNode (scale k δ) i ^ (k + 1)) ≠ 0 := by
    have h := nextMoment_ne_zero (addedMultiplicity k δ : ℝ) (endTime k δ)
      (fun i => (nodeMultiplicity k i : ℝ)) (baseNode (scale k δ)) y
      (by exact_mod_cast hN) hT hy0 hcont hL0 hy habove hinj hderiv
    simpa only [momentDifference, show k - 1 + 2 = k + 1 by omega] using h
  refine ⟨probability (addedMultiplicity k δ) (fun i : Fin (k - 1) => nodeMultiplicity k i)
    (endTime k δ) (baseNode (scale k δ)) (y (endTime k δ)), ?_⟩
  exact assembled_label_conditions (fun i : Fin (k - 1) => nodeMultiplicity k i)
    hN hT hL hx (fun i => box_pos hh (hbox (endTime k δ)) i)
    (addedMultiplicity_mul_endTime hk0 hδ) (base_mass_le hk hδ hδmax) hδ.le
    hmom hnext (addedMultiplicity_ge hk hδ hδmax) (label_count_le hk hδ hδmax)

/-- A standard finite enumeration can be used without changing any label property. -/
theorem exists_fin_real_labels (k : ℕ) (δ : ℝ)
    (hk : 3 ≤ k) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) :
    ∃ ℓ : ℕ, ∃ p : Fin ℓ → ℝ, ∃ c : Fin ℓ → Bool,
      LabelConditions k δ 131072 p c := by
  obtain ⟨p, hp⟩ := exists_real_labels k δ hk hδ hδmax
  let e := (Fintype.equivFin (ConstructedLabel k δ)).symm
  exact ⟨Fintype.card (ConstructedLabel k δ), p ∘ e, constructedColor k δ ∘ e,
    hp.reindex e⟩

end Extensions.ObservationRealLabelExistence
