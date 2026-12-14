import Extensions.ObservationLabelGrid
import Extensions.ObservationLabelElementary

/-!
# Uniform finite sums of relative denominator perturbations

The nodes below the distinguished index reflect to a harmonic sum; the nodes
above it shift to the inverse-three-halves sum. All indexing and estimates are
finite and retain the manuscript's constant `10 * rho`.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace Extensions.ObservationLabelPerturbationSums

open ObservationLabelGrid ObservationLabelElementary

private def errorTerm (i j : ℕ) : ℝ :=
  2 * rho / (|(i : ℝ) - (j : ℝ)| * Real.sqrt (max (i : ℝ) (j : ℝ)))

private theorem lower_sum_eq (i : ℕ) :
    ∑ j ∈ Icc 1 (i - 1), errorTerm i j =
      (2 * rho / Real.sqrt (i : ℝ)) * ∑ a ∈ Icc 1 (i - 1), 1 / (a : ℝ) := by
  rw [mul_sum]
  refine sum_bij (fun j _ ↦ i - j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Icc] at hj ⊢
    omega
  · intro a ha b hb hab
    simp only [mem_Icc] at ha hb
    omega
  · intro a ha
    refine ⟨i - a, ?_, ?_⟩
    · simp only [mem_Icc] at ha ⊢
      omega
    · simp only [mem_Icc] at ha
      omega
  · intro j hj
    have hji : j ≤ i := by simp only [mem_Icc] at hj; omega
    have hji' : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
    rw [errorTerm, max_eq_left hji', abs_of_nonneg (sub_nonneg.mpr hji'), Nat.cast_sub hji]
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ring

private theorem lower_sum_bound (i : ℕ) (hi : 1 ≤ i) :
    ∑ j ∈ Icc 1 (i - 1), errorTerm i j ≤ 4 * rho := by
  have hi' : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hs : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr hi'
  have hfactor : 0 ≤ 2 * rho / Real.sqrt (i : ℝ) :=
    div_nonneg (by norm_num [rho]) (Real.sqrt_nonneg _)
  have hmono : Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ Real.sqrt (i : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le i 1)
  rw [lower_sum_eq]
  calc
    (2 * rho / Real.sqrt (i : ℝ)) * ∑ a ∈ Icc 1 (i - 1), 1 / (a : ℝ) ≤
        (2 * rho / Real.sqrt (i : ℝ)) * (2 * Real.sqrt ((i - 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (harmonic_le_two_sqrt (i - 1)) hfactor
    _ ≤ (2 * rho / Real.sqrt (i : ℝ)) * (2 * Real.sqrt (i : ℝ)) := by gcongr
    _ = 4 * rho := by
      field_simp [hs.ne']
      ring

private theorem upper_point_bound (i j : ℕ) (hij : i < j) :
    errorTerm i j ≤ 2 * rho *
      (1 / (((j - i : ℕ) : ℝ) * Real.sqrt ((j - i : ℕ) : ℝ))) := by
  have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij.le
  have ha : 0 < ((j - i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hij
  have hs : 0 < Real.sqrt ((j - i : ℕ) : ℝ) := Real.sqrt_pos.mpr ha
  have hmono : Real.sqrt ((j - i : ℕ) : ℝ) ≤ Real.sqrt (j : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le j i)
  rw [errorTerm, max_eq_right hij', abs_of_nonpos (sub_nonpos.mpr hij'), neg_sub,
    ← Nat.cast_sub hij.le, mul_one_div]
  exact div_le_div_of_nonneg_left (by norm_num [rho]) (mul_pos ha hs)
    (mul_le_mul_of_nonneg_left hmono ha.le)

private theorem upper_sum_bound (m i : ℕ) (him : i ≤ m) :
    ∑ j ∈ Icc (i + 1) m, errorTerm i j ≤ 6 * rho := by
  calc
    ∑ j ∈ Icc (i + 1) m, errorTerm i j ≤
        ∑ j ∈ Icc (i + 1) m, 2 * rho *
          (1 / (((j - i : ℕ) : ℝ) * Real.sqrt ((j - i : ℕ) : ℝ))) := by
      apply sum_le_sum
      intro j hj
      exact upper_point_bound i j (by simp only [mem_Icc] at hj; omega)
    _ = 2 * rho * ∑ a ∈ Icc 1 (m - i), 1 / ((a : ℝ) * Real.sqrt (a : ℝ)) := by
      rw [mul_sum]
      refine sum_bij (fun j _ ↦ j - i) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [mem_Icc] at hj ⊢
        omega
      · intro a ha b hb hab
        simp only [mem_Icc] at ha hb
        omega
      · intro a ha
        refine ⟨i + a, ?_, ?_⟩
        · simp only [mem_Icc] at ha ⊢
          omega
        · omega
      · intro j hj
        rfl
    _ ≤ 2 * rho * 3 :=
      mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three (m - i)) (by norm_num [rho])
    _ = 6 * rho := by ring

/-- Uniform relative-denominator sum, including all nodes on either side. -/
theorem denominator_sum_bound (m i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) :
    (∑ j ∈ (Icc 1 m).erase i,
      2 * rho / (|(i : ℝ) - (j : ℝ)| * Real.sqrt (max (i : ℝ) (j : ℝ)))) ≤
        10 * rho := by
  have hsplit : (Icc 1 m).erase i = Icc 1 (i - 1) ∪ Icc (i + 1) m := by
    ext j
    simp only [mem_erase, mem_Icc, mem_union]
    omega
  have hdisjoint : Disjoint (Icc 1 (i - 1)) (Icc (i + 1) m) := by
    apply disjoint_left.mpr
    intro j hj hj'
    simp only [mem_Icc] at hj hj'
    omega
  change (∑ j ∈ (Icc 1 m).erase i, errorTerm i j) ≤ 10 * rho
  rw [hsplit, sum_union hdisjoint]
  linarith [lower_sum_bound i hi, upper_sum_bound m i him]

end Extensions.ObservationLabelPerturbationSums
