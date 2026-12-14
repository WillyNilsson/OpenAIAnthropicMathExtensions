import Extensions.ObservationLabelGrid
import Extensions.ObservationLabelElementary

/-!
# Uniform mass and cardinality bounds for the actual real-label parameters

All multiplicities are the literal natural ceilings from the grid module.
Only finite sums are used. The bounds are independent of the moving-node
flow and use the explicit absolute label-count constant 131072 = 2^17.
-/

open Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationLabelCounts

open ObservationLabelGrid ObservationLabelElementary

theorem nodeMultiplicity_lower {m : ℕ} (k : ℕ) (i : Fin m) :
    (k : ℝ)^3 / (nodeNumber i^3 * Real.sqrt (nodeNumber i)) ≤
      (nodeMultiplicity k i : ℝ) := Nat.le_ceil _

theorem nodeMultiplicity_pos {m k : ℕ} (hk : 0 < k) (i : Fin m) :
    0 < nodeMultiplicity k i := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hi := nodeNumber_pos i
  have hs := sqrt_nodeNumber_pos i
  apply Nat.ceil_pos.mpr
  positivity

theorem nodeMultiplicity_upper {m : ℕ} (k : ℕ) (i : Fin m) :
    (nodeMultiplicity k i : ℝ) ≤
      (k : ℝ)^3 / (nodeNumber i^3 * Real.sqrt (nodeNumber i)) + 1 := by
  have hi := (nodeNumber_pos i).le
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem addedMultiplicity_lower (k : ℕ) (δ : ℝ) :
    65536 * (k : ℝ)^3 / δ^2 ≤ (addedMultiplicity k δ : ℝ) := Nat.le_ceil _

theorem addedMultiplicity_pos {k : ℕ} {δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) :
    0 < addedMultiplicity k δ := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  apply Nat.ceil_pos.mpr
  positivity

theorem addedMultiplicity_upper (k : ℕ) (δ : ℝ) :
    (addedMultiplicity k δ : ℝ) ≤ 65536 * (k : ℝ)^3 / δ^2 + 1 := by
  exact (Nat.ceil_lt_add_one (by positivity)).le

/-- The finite three-halves series estimate on the actual zero-based node
type, using the grid module's proved one-based reindexing. -/
theorem sum_inv_node_sqrt_le (m : ℕ) :
    (∑ i : Fin m, 1 / (nodeNumber i * Real.sqrt (nodeNumber i))) ≤ 3 := by
  exact (sum_fin_succ m (fun j : ℕ => 1 / ((j : ℝ) * Real.sqrt (j : ℝ)))).trans_le
    (sum_inv_mul_sqrt_le_three m)

private theorem number_le_cube {u : ℝ} (hu : 1 ≤ u) : u ≤ u^3 := by
  have hu0 : 0 ≤ u := by linarith
  have hu2 : 1 ≤ u^2 := one_le_pow₀ hu
  nlinarith [mul_le_mul_of_nonneg_left hu2 hu0]

/-- Natural ceilings contribute at most one extra copy per node. -/
theorem sum_nodeMultiplicity_le (k m : ℕ) :
    (∑ i : Fin m, (nodeMultiplicity k i : ℝ)) ≤ 3 * (k : ℝ)^3 + (m : ℝ) := by
  have hpoint (i : Fin m) : (nodeMultiplicity k i : ℝ) ≤
      (k : ℝ)^3 * (1 / (nodeNumber i * Real.sqrt (nodeNumber i))) + 1 := by
    have hi := nodeNumber_pos i
    have hs := sqrt_nodeNumber_pos i
    have hden : nodeNumber i * Real.sqrt (nodeNumber i) ≤
        nodeNumber i^3 * Real.sqrt (nodeNumber i) :=
      mul_le_mul_of_nonneg_right (number_le_cube (one_le_nodeNumber i)) hs.le
    have hf := div_le_div_of_nonneg_left
      (show 0 ≤ (k : ℝ)^3 by positivity) (mul_pos hi hs) hden
    exact (nodeMultiplicity_upper k i).trans (by
      simpa only [div_eq_mul_inv, one_mul] using add_le_add hf (le_rfl : (1 : ℝ) ≤ 1))
  calc
    _ ≤ ∑ i : Fin m,
        ((k : ℝ)^3 * (1 / (nodeNumber i * Real.sqrt (nodeNumber i))) + 1) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = (k : ℝ)^3 * (∑ i : Fin m, 1 / (nodeNumber i * Real.sqrt (nodeNumber i))) +
        (m : ℝ) := by simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (k : ℝ)^3 * 3 + (m : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (sum_inv_node_sqrt_le m) (by positivity)) le_rfl
    _ = _ := by ring

theorem sum_nodeNumber_sq_le (k : ℕ) :
    (∑ i : Fin (k-1), nodeNumber i^2) ≤ (k : ℝ)^3 := by
  have hm : ((k-1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hpoint (i : Fin (k-1)) : nodeNumber i^2 ≤ (k : ℝ)^2 := by
    have hi := (nodeNumber_le i).trans hm
    nlinarith [mul_self_le_mul_self (nodeNumber_pos i).le hi]
  calc
    _ ≤ ∑ _i : Fin (k-1), (k : ℝ)^2 := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = ((k-1 : ℕ) : ℝ) * (k : ℝ)^2 := by simp
    _ ≤ (k : ℝ) * (k : ℝ)^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    _ = _ := by ring

/-- The fixed negative raw mass is at most δ. The deliberately loose bound
Σi²≤k³ leaves the construction's original parameter scale unchanged. -/
theorem base_mass_le {k : ℕ} {δ : ℝ}
    (hk : 3 ≤ k) (hδ : 0 < δ) (_hδmax : δ ≤ 1/4) :
    (∑ i : Fin (k-1), (nodeMultiplicity k i : ℝ) * baseNode (scale k δ) i) ≤ δ := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hh : 0 < scale k δ := by unfold scale; positivity
  have hpoint (i : Fin (k-1)) :
      (nodeMultiplicity k i : ℝ) * baseNode (scale k δ) i ≤
        scale k δ * ((k : ℝ)^3 / (nodeNumber i * Real.sqrt (nodeNumber i)) +
          nodeNumber i^2) := by
    have hi := nodeNumber_pos i
    have hs := sqrt_nodeNumber_pos i
    have hsq : (nodeNumber i - 1/2)^2 ≤ nodeNumber i^2 := by
      nlinarith [one_le_nodeNumber i]
    have hb : baseNode (scale k δ) i ≤ scale k δ * nodeNumber i^2 :=
      mul_le_mul_of_nonneg_left hsq hh.le
    calc
      _ ≤ ((k : ℝ)^3 / (nodeNumber i^3 * Real.sqrt (nodeNumber i)) + 1) *
          (scale k δ * nodeNumber i^2) :=
        mul_le_mul (nodeMultiplicity_upper k i) hb
          (mul_nonneg hh.le (sq_nonneg _)) (by positivity)
      _ = _ := by field_simp [hi.ne', hs.ne']
  calc
    _ ≤ ∑ i : Fin (k-1),
        scale k δ * ((k : ℝ)^3 / (nodeNumber i * Real.sqrt (nodeNumber i)) +
          nodeNumber i^2) := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = scale k δ *
        ((k : ℝ)^3 * (∑ i : Fin (k-1), 1 / (nodeNumber i * Real.sqrt (nodeNumber i))) +
          ∑ i : Fin (k-1), nodeNumber i^2) := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib, div_eq_mul_inv,
        one_mul, mul_add]
    _ ≤ scale k δ * ((k : ℝ)^3 * 3 + (k : ℝ)^3) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (sum_inv_node_sqrt_le (k-1))
          (by positivity)) (sum_nodeNumber_sq_le k)) hh.le
    _ = δ := by unfold scale; field_simp [hk'.ne']; ring

private theorem ceiling_main_lower {k : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hδmax : δ ≤ 1/4) :
    65536 * (k : ℝ)^3 ≤ 65536 * (k : ℝ)^3 / δ^2 := by
  have hδsq : δ^2 ≤ 1 := by
    nlinarith [mul_nonneg hδ.le (show 0 ≤ 1 - δ by linarith)]
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hδsq
    (show 0 ≤ 65536 * (k : ℝ)^3 by positivity)

/-- The new positive labels alone discharge the lower Haar dimension gate. -/
theorem addedMultiplicity_ge {k : ℕ} {δ : ℝ}
    (hk : 3 ≤ k) (hδ : 0 < δ) (hδmax : δ ≤ 1/4) :
    k ≤ addedMultiplicity k δ := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk3 := number_le_cube hk1
  have hp : 0 ≤ (k : ℝ)^3 := by positivity
  have h : (k : ℝ) ≤ (addedMultiplicity k δ : ℝ) := by
    calc
      _ ≤ 65536 * (k : ℝ)^3 := by linarith
      _ ≤ 65536 * (k : ℝ)^3 / δ^2 := ceiling_main_lower hδ hδmax
      _ ≤ _ := addedMultiplicity_lower k δ
  exact_mod_cast h

/-- Uniform cardinality bound for the actual natural multiplicities.
The constant is 131072 = 2^17 and is independent of k and δ. -/
theorem label_count_le {k : ℕ} {δ : ℝ}
    (hk : 3 ≤ k) (hδ : 0 < δ) (hδmax : δ ≤ 1/4) :
    ((addedMultiplicity k δ + 2 * ∑ i : Fin (k-1), nodeMultiplicity k i : ℕ) : ℝ) ≤
      (131072 : ℝ) * (k : ℝ)^3 / δ^2 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk3 := number_le_cube hk1
  have hk3one : (1 : ℝ) ≤ (k : ℝ)^3 := one_le_pow₀ hk1
  have hm : ((k-1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hN := addedMultiplicity_upper k δ
  have hsum := sum_nodeMultiplicity_le k (k-1)
  have hmain := ceiling_main_lower (k := k) hδ hδmax
  have hoverhead : 1 + 6 * (k : ℝ)^3 + 2 * (k : ℝ) ≤
      65536 * (k : ℝ)^3 / δ^2 := by linarith
  push_cast
  calc
    _ ≤ 2 * (65536 * (k : ℝ)^3 / δ^2) := by linarith
    _ = _ := by ring

#print axioms Extensions.ObservationLabelCounts.base_mass_le
#print axioms Extensions.ObservationLabelCounts.addedMultiplicity_ge
#print axioms Extensions.ObservationLabelCounts.label_count_le

end Extensions.ObservationLabelCounts
