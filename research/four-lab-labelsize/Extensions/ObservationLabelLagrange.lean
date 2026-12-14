import Extensions.ObservationLabelGrid
import Extensions.ObservationLabelElementary
import Extensions.ObservationLabelPerturbationSums
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Uniform Lagrange bounds on the moving-label box

The products here are the actual finite products defining the interpolation
coefficients.  The estimates retain the manuscript's constants and do not
replace a product by an assumed bound.
-/

open Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationLabelLagrange

open ObservationLabelGrid
open ObservationLabelElementary

private theorem prod_Icc_cast (m : ℕ) :
    (∏ j ∈ Icc 1 m, (j : ℝ)) = (m.factorial : ℝ) := by
  rw [← Ico_add_one_right_eq_Icc]
  rw [← Nat.cast_prod, prod_Ico_id_eq_factorial]

private theorem factorial_balance (a b r : ℕ) (hab : a ≤ b) :
    (a + r).factorial * b.factorial ≤ a.factorial * (b + r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, Nat.add_succ, Nat.factorial_succ, Nat.factorial_succ]
    calc
      (a + r + 1) * (a + r).factorial * b.factorial
          = (a + r + 1) * ((a + r).factorial * b.factorial) := by ring
      _ ≤ (a + r + 1) * (a.factorial * (b + r).factorial) := Nat.mul_le_mul_left _ ih
      _ ≤ (b + r + 1) * (a.factorial * (b + r).factorial) := by gcongr
      _ = a.factorial * ((b + r + 1) * (b + r).factorial) := by ring

private theorem factorial_ratio_bound {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    (m.factorial : ℝ) ^ 2 ≤
      (m : ℝ) * ((m - i).factorial : ℝ) * ((m + i - 1).factorial : ℝ) := by
  have hm : 1 ≤ m := hi.trans him
  have h := factorial_balance (m - i) m (i - 1) (Nat.sub_le _ _)
  have ha : m - i + (i - 1) = m - 1 := by omega
  have hb : m + (i - 1) = m + i - 1 := by omega
  rw [ha, hb] at h
  have h' := Nat.mul_le_mul_left m h
  have hf : m * (m - 1).factorial = m.factorial := by
    conv_rhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
    congr 1
    omega
  rw [← mul_assoc, hf] at h'
  have h'' : m.factorial ^ 2 ≤ m * (m - i).factorial * (m + i - 1).factorial := by
    simpa only [pow_two, mul_assoc] using h'
  exact_mod_cast h''

private theorem prod_shift_factorial (m i : ℕ) (hi : 1 ≤ i) :
    ((i - 1).factorial : ℝ) * (∏ j ∈ Icc 1 m, ((i : ℝ) + j - 1)) =
      ((m + i - 1).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega)]
    have he : m + 1 + i - 1 = (m + i - 1) + 1 := by omega
    rw [he, Nat.factorial_succ, Nat.cast_mul]
    have he' : ((m + i - 1 + 1 : ℕ) : ℝ) = (m : ℝ) + i := by
      exact_mod_cast (show m + i - 1 + 1 = m + i by omega)
    rw [he']
    push_cast
    linear_combination ((m : ℝ) + i) * ih

private theorem prod_left_distance (i : ℕ) (hi : 1 ≤ i) :
    (∏ j ∈ Ico 1 i, |(i : ℝ) - j|) = ((i - 1).factorial : ℝ) := by
  calc
    (∏ j ∈ Ico 1 i, |(i : ℝ) - j|)
        = ∏ j ∈ Ico 1 i, ((i - j : ℕ) : ℝ) := by
          apply prod_congr rfl
          intro j hj
          have hji := (mem_Ico.mp hj).2.le
          rw [Nat.cast_sub hji, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hji))]
    _ = ∏ j ∈ Ico 1 i, (j : ℝ) := by
      simpa using prod_Ico_reflect (fun j : ℕ => (j : ℝ)) 1 (m := i) (n := i) (by omega)
    _ = ((i - 1).factorial : ℝ) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      rw [← Nat.cast_prod, prod_Ico_id_eq_factorial]

private theorem prod_right_distance (m i : ℕ) (him : i ≤ m) :
    (∏ j ∈ Ico (i + 1) (m + 1), |(i : ℝ) - j|) = ((m - i).factorial : ℝ) := by
  calc
    (∏ j ∈ Ico (i + 1) (m + 1), |(i : ℝ) - j|)
        = ∏ j ∈ Ico (i + 1) (m + 1), ((j - i : ℕ) : ℝ) := by
          apply prod_congr rfl
          intro j hj
          have hij : i ≤ j := by have := (mem_Ico.mp hj).1; omega
          rw [Nat.cast_sub hij, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij))]
    _ = ∏ j ∈ Ico 1 (m - i + 1), (j : ℝ) := by
      have he : m + 1 = (m - i + 1) + i := by omega
      rw [he]
      simpa [add_comm] using
        prod_Ico_add_right_sub_eq (f := fun j : ℕ => (j : ℝ)) 1 (m - i + 1) i
    _ = ((m - i).factorial : ℝ) := by
      rw [← Nat.cast_prod, prod_Ico_id_eq_factorial]

private theorem prod_abs_distance {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    (∏ j ∈ (Icc 1 m).erase i, |(i : ℝ) - j|) =
      ((i - 1).factorial : ℝ) * ((m - i).factorial : ℝ) := by
  have he : (Icc 1 m).erase i = Ico 1 i ∪ Ico (i + 1) (m + 1) := by
    ext j
    simp only [mem_erase, mem_Icc, mem_union, mem_Ico]
    omega
  have hd : Disjoint (Ico 1 i) (Ico (i + 1) (m + 1)) := by
    apply disjoint_left.mpr
    intro j hj hk
    simp only [mem_Ico] at hj hk
    omega
  rw [he, prod_union hd, prod_left_distance i hi, prod_right_distance m i him]

private def halfSquare (i : ℕ) : ℝ := ((i : ℝ) - 1 / 2) ^ 2

private theorem halfSquare_pos {i : ℕ} (hi : 1 ≤ i) : 0 < halfSquare i := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  dsimp [halfSquare]
  exact sq_pos_of_pos (by linarith)

private theorem halfSquare_prod_le (m : ℕ) :
    (∏ j ∈ Icc 1 m, halfSquare j) ≤ (m.factorial : ℝ) ^ 2 / (2 * m + 1) := by
  have he : (∏ j ∈ Icc 1 m, halfSquare j) =
      (m.factorial : ℝ) ^ 2 * (∏ j ∈ Icc 1 m, (1 - 1 / (2 * (j : ℝ))) ^ 2) := by
    rw [← prod_Icc_cast, ← prod_pow, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    have hj0 : (j : ℝ) ≠ 0 := by
      have : 1 ≤ j := (mem_Icc.mp hj).1
      exact_mod_cast (show j ≠ 0 by omega)
    dsimp [halfSquare]
    field_simp
  rw [he, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using half_grid_product_le m)
    (sq_nonneg _)

private theorem halfSquare_denominator {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    (∏ j ∈ (Icc 1 m).erase i, |halfSquare i - halfSquare j|) * (2 * (i : ℝ) - 1) =
      ((m - i).factorial : ℝ) * ((m + i - 1).factorial : ℝ) := by
  have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have he : (∏ j ∈ (Icc 1 m).erase i, |halfSquare i - halfSquare j|) =
      (∏ j ∈ (Icc 1 m).erase i, |(i : ℝ) - j|) *
        (∏ j ∈ (Icc 1 m).erase i, ((i : ℝ) + j - 1)) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    have hjR : (1 : ℝ) ≤ j := by
      exact_mod_cast (mem_Icc.mp (mem_erase.mp hj).2).1
    rw [show halfSquare i - halfSquare j = ((i : ℝ) - j) * ((i : ℝ) + j - 1) by
      dsimp [halfSquare]; ring, abs_mul,
      abs_of_nonneg (show 0 ≤ (i : ℝ) + j - 1 by linarith)]
  rw [he, prod_abs_distance hi him]
  have hall := prod_erase_mul (Icc 1 m) (fun j => (i : ℝ) + j - 1)
    (mem_Icc.mpr ⟨hi, him⟩)
  calc
    (((i - 1).factorial : ℝ) * ((m - i).factorial : ℝ) *
        (∏ j ∈ (Icc 1 m).erase i, ((i : ℝ) + j - 1))) * (2 * (i : ℝ) - 1)
        = ((m - i).factorial : ℝ) * (((i - 1).factorial : ℝ) *
            ((∏ j ∈ (Icc 1 m).erase i, ((i : ℝ) + j - 1)) * ((i : ℝ) + i - 1))) := by
              ring
    _ = ((m - i).factorial : ℝ) * (((i - 1).factorial : ℝ) *
          (∏ j ∈ Icc 1 m, ((i : ℝ) + j - 1))) := by rw [hall]
    _ = _ := by rw [prod_shift_factorial m i hi]

private theorem natural_coefficient_formula {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    (∏ j ∈ (Icc 1 m).erase i, halfSquare j / |halfSquare i - halfSquare j|) =
      2 * (∏ j ∈ Icc 1 m, halfSquare j) /
        (((i : ℝ) - 1 / 2) * ((m - i).factorial : ℝ) * ((m + i - 1).factorial : ℝ)) := by
  let a := ∏ j ∈ (Icc 1 m).erase i, halfSquare j
  let b := ∏ j ∈ (Icc 1 m).erase i, |halfSquare i - halfSquare j|
  have ha : a * halfSquare i = ∏ j ∈ Icc 1 m, halfSquare j :=
    prod_erase_mul (Icc 1 m) halfSquare (mem_Icc.mpr ⟨hi, him⟩)
  have hb : b * (2 * (i : ℝ) - 1) =
      ((m - i).factorial : ℝ) * ((m + i - 1).factorial : ℝ) :=
    halfSquare_denominator hi him
  have hfp : 0 < ((m - i).factorial : ℝ) * ((m + i - 1).factorial : ℝ) := by positivity
  have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hiHalf : 0 < (i : ℝ) - 1 / 2 := by linarith
  have hb0 : b ≠ 0 := by intro he; rw [he, zero_mul] at hb; linarith
  have hi0 : (i : ℝ) - 1 / 2 ≠ 0 := by linarith
  rw [prod_div_distrib]
  change a / b = _
  rw [← ha, ← mul_assoc]
  have hf0 : ((m - i).factorial : ℝ) ≠ 0 := by positivity
  have hg0 : ((m + i - 1).factorial : ℝ) ≠ 0 := by positivity
  apply (div_eq_div_iff hb0 (mul_ne_zero (mul_ne_zero hi0 hf0) hg0)).2
  dsimp [halfSquare] at ha ⊢
  nlinarith [congrArg (fun q : ℝ => a * ((i : ℝ) - 1 / 2) * q) hb]

private theorem natural_coefficient_bound {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    (∏ j ∈ (Icc 1 m).erase i, halfSquare j / |halfSquare i - halfSquare j|) ≤
      4 / (i : ℝ) := by
  have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hiHalf : 0 < (i : ℝ) - 1 / 2 := by linarith
  have hF : 0 < ((m - i).factorial : ℝ) * ((m + i - 1).factorial : ℝ) := by positivity
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hp : (∏ j ∈ Icc 1 m, halfSquare j) ≤
      ((m - i).factorial : ℝ) * ((m + i - 1).factorial : ℝ) := by
    apply (halfSquare_prod_le m).trans
    apply (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ) + 1)).2
    have hf := factorial_ratio_bound hi him
    nlinarith
  rw [natural_coefficient_formula hi him]
  calc
    _ ≤ 2 * (((m - i).factorial : ℝ) * ((m + i - 1).factorial : ℝ)) /
        (((i : ℝ) - 1 / 2) * ((m - i).factorial : ℝ) * ((m + i - 1).factorial : ℝ)) := by
          apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 2 / ((i : ℝ) - 1 / 2) := by
      have hf : ((m - i).factorial : ℝ) ≠ 0 := by positivity
      have hg : ((m + i - 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    _ ≤ 4 / (i : ℝ) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      linarith

private theorem prod_nodeNumber_erase {m : ℕ} (i : Fin m) (f : ℕ → ℝ) :
    (∏ j ∈ univ.erase i, f (j.val + 1)) =
      ∏ j ∈ (Icc 1 m).erase (i.val + 1), f j := by
  apply prod_bij (fun j _ => j.val + 1)
  · intro j hj
    have hji := (mem_erase.mp hj).1
    apply mem_erase.mpr
    refine ⟨?_, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    intro he
    apply hji
    apply Fin.ext
    omega
  · intro a _ b _ hab
    apply Fin.ext
    omega
  · intro j hj
    rcases mem_erase.mp hj with ⟨hji, hj⟩
    rcases mem_Icc.mp hj with ⟨hj1, hjm⟩
    refine ⟨⟨j - 1, by omega⟩, ?_, by simp; omega⟩
    apply mem_erase.mpr
    refine ⟨?_, mem_univ _⟩
    intro he
    have hv := congrArg Fin.val he
    change j - 1 = i.val at hv
    omega
  · intro j _
    rfl

/-- The starting half-integer-square grid has a uniform interpolation bound. -/
theorem base_coefficient_bound {m : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin m) :
    |coefficient 0 (baseNode h) i| ≤ 4 / nodeNumber i := by
  have he : |coefficient 0 (baseNode h) i| =
      ∏ j ∈ (Icc 1 m).erase (i.val + 1),
        halfSquare j / |halfSquare (i.val + 1) - halfSquare j| := by
    rw [coefficient, Finset.abs_prod]
    rw [← prod_nodeNumber_erase]
    apply prod_congr rfl
    intro j _
    have hi0 : 0 ≤ halfSquare (j.val + 1) := (halfSquare_pos (by omega)).le
    change |(0 - h * halfSquare (j.val + 1)) /
        (h * halfSquare (i.val + 1) - h * halfSquare (j.val + 1))| = _
    rw [abs_div, zero_sub, abs_neg,
      show h * halfSquare (i.val + 1) - h * halfSquare (j.val + 1) =
        h * (halfSquare (i.val + 1) - halfSquare (j.val + 1)) by ring,
      abs_mul, abs_mul, abs_of_pos hh, abs_of_nonneg hi0]
    exact mul_div_mul_left _ _ hh.ne'
  rw [he]
  exact natural_coefficient_bound (by omega) (by omega)

private def numeratorError {m : ℕ} (i : Fin m) : ℝ :=
  4 * rho / (nodeNumber i * Real.sqrt (nodeNumber i))

private def pairError (a b : ℝ) : ℝ :=
  2 * rho / (|a - b| * Real.sqrt (max a b))

private theorem numeratorError_nonneg {m : ℕ} (i : Fin m) : 0 ≤ numeratorError i := by
  have hr := rho_pos
  have hi := nodeNumber_pos i
  dsimp [numeratorError]
  positivity

private theorem numerator_bound {m : ℕ} {h t : ℝ} (hh : 0 < h)
    {y : Fin m → ℝ} (hy : NodeBox h y) (ht0 : 0 ≤ t) (ht : t ≤ h / 128)
    (i : Fin m) : |t - y i| ≤ baseNode h i * (1 + numeratorError i) := by
  have hi := nodeNumber_pos i
  have hsi := sqrt_nodeNumber_pos i
  have hr := rho_pos
  have hsq := Real.sq_sqrt hi.le
  have hpert : rho * h * Real.sqrt (nodeNumber i) ≤ baseNode h i * numeratorError i := by
    calc
      rho * h * Real.sqrt (nodeNumber i) =
          (h * nodeNumber i ^ 2 / 4) * numeratorError i := by
            dsimp [numeratorError]
            field_simp [hi.ne', hsi.ne']
            nlinarith [congrArg (fun q : ℝ => rho * h * nodeNumber i * q) hsq]
      _ ≤ baseNode h i * numeratorError i :=
        mul_le_mul_of_nonneg_right (baseNode_lower hh.le i) (numeratorError_nonneg i)
  have he := (abs_le.mp (hy i)).2
  rw [abs_of_neg (sub_neg.mpr (t_lt_node hh hy ht i))]
  nlinarith

private theorem nodeNumber_gap {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    1 ≤ |nodeNumber i - nodeNumber j| := by
  rcases lt_or_gt_of_ne hij with hij | hij
  · have h := nodeNumber_add_one_le hij
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h := nodeNumber_add_one_le hij
    rw [abs_of_nonneg (by linarith)]
    linarith

private theorem base_difference {m : ℕ} {h : ℝ} (hh : 0 < h) (i j : Fin m) :
    |baseNode h i - baseNode h j| =
      h * |nodeNumber i - nodeNumber j| * (nodeNumber i + nodeNumber j - 1) := by
  have hi := one_le_nodeNumber i
  have hj := one_le_nodeNumber j
  rw [show baseNode h i - baseNode h j =
    h * (nodeNumber i - nodeNumber j) * (nodeNumber i + nodeNumber j - 1) by
      dsimp [baseNode]; ring]
  rw [abs_mul, abs_mul, abs_of_pos hh,
    abs_of_nonneg (show 0 ≤ nodeNumber i + nodeNumber j - 1 by linarith)]

private theorem sqrt_pair_bound {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Real.sqrt a + Real.sqrt b) * Real.sqrt (max a b) ≤ 2 * (a + b - 1) := by
  have hmax : 0 ≤ max a b := le_trans (by linarith : 0 ≤ a) (le_max_left _ _)
  have hsa := Real.sqrt_le_sqrt (le_max_left a b)
  have hsb := Real.sqrt_le_sqrt (le_max_right a b)
  have hsum := mul_le_mul_of_nonneg_right (add_le_add hsa hsb)
    (Real.sqrt_nonneg (max a b))
  have hsq := Real.sq_sqrt hmax
  have hmax' : max a b ≤ a + b - 1 := max_le (by linarith) (by linarith)
  nlinarith

private theorem pairError_nonneg (a b : ℝ) : 0 ≤ pairError a b := by
  have hr := rho_pos
  dsimp [pairError]
  positivity

private theorem pairError_le {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    pairError (nodeNumber i) (nodeNumber j) ≤ 2 * rho := by
  have hgap := nodeNumber_gap hij
  have hm : 1 ≤ max (nodeNumber i) (nodeNumber j) :=
    (one_le_nodeNumber i).trans (le_max_left _ _)
  have hs : 1 ≤ Real.sqrt (max (nodeNumber i) (nodeNumber j)) := Real.one_le_sqrt.mpr hm
  have hd : 0 < |nodeNumber i - nodeNumber j| *
      Real.sqrt (max (nodeNumber i) (nodeNumber j)) := by positivity
  have hden := mul_le_mul hgap hs (by norm_num) (by positivity)
  dsimp [pairError]
  apply (div_le_iff₀ hd).2
  have hr := rho_pos
  nlinarith

private theorem denominator_error_bound {m : ℕ} {h : ℝ} (hh : 0 < h)
    {i j : Fin m} (hij : i ≠ j) :
    rho * h * (Real.sqrt (nodeNumber i) + Real.sqrt (nodeNumber j)) ≤
      pairError (nodeNumber i) (nodeNumber j) * |baseNode h i - baseNode h j| := by
  have hgap := nodeNumber_gap hij
  have hm : 0 < max (nodeNumber i) (nodeNumber j) :=
    (nodeNumber_pos i).trans_le (le_max_left _ _)
  have hs : 0 < Real.sqrt (max (nodeNumber i) (nodeNumber j)) := Real.sqrt_pos.mpr hm
  have hd : 0 < |nodeNumber i - nodeNumber j| *
      Real.sqrt (max (nodeNumber i) (nodeNumber j)) := by positivity
  have hsq := sqrt_pair_bound (one_le_nodeNumber i) (one_le_nodeNumber j)
  have hmul := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ rho * h * |nodeNumber i - nodeNumber j| by
      exact mul_nonneg (mul_nonneg rho_pos.le hh.le) (abs_nonneg _))
  rw [pairError, div_mul_eq_mul_div, base_difference hh]
  apply (le_div_iff₀ hd).2
  nlinarith

private theorem denominator_bound {m : ℕ} {h : ℝ} (hh : 0 < h)
    {y : Fin m → ℝ} (hy : NodeBox h y) {i j : Fin m} (hij : i ≠ j) :
    |baseNode h i - baseNode h j| * (1 - pairError (nodeNumber i) (nodeNumber j)) ≤
      |y i - y j| := by
  have hi := hy i
  have hj := hy j
  have herr := denominator_error_bound hh hij
  have ht : |baseNode h i - baseNode h j| ≤
      |y i - baseNode h i| + |y i - y j| + |y j - baseNode h j| := by
    calc
      |baseNode h i - baseNode h j| =
          |(baseNode h i - y i) + (y i - y j) + (y j - baseNode h j)| := by congr 1; ring
      _ ≤ |(baseNode h i - y i) + (y i - y j)| + |y j - baseNode h j| := abs_add_le _ _
      _ ≤ (|baseNode h i - y i| + |y i - y j|) + |y j - baseNode h j| := by
        gcongr
        exact abs_add_le _ _
      _ = _ := by rw [abs_sub_comm (baseNode h i) (y i)]
  nlinarith

private theorem numerator_sum_bound {m : ℕ} (i : Fin m) :
    (∑ j ∈ univ.erase i, numeratorError j) ≤ 12 * rho := by
  have hr := rho_pos
  have he : (∑ j : Fin m, numeratorError j) =
      4 * rho * (∑ j ∈ Icc 1 m, 1 / ((j : ℝ) * Real.sqrt (j : ℝ))) := by
    rw [← sum_fin_succ]
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [numeratorError, nodeNumber]
    ring
  calc
    (∑ j ∈ univ.erase i, numeratorError j) ≤ ∑ j : Fin m, numeratorError j :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _ => numeratorError_nonneg j)
    _ = _ := he
    _ ≤ 4 * rho * 3 :=
      mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three m) (by positivity)
    _ = _ := by ring

private theorem base_difference_pos {m : ℕ} {h : ℝ} (hh : 0 < h)
    {i j : Fin m} (hij : i ≠ j) : 0 < |baseNode h i - baseNode h j| := by
  rw [base_difference hh]
  have hg := nodeNumber_gap hij
  have hi := one_le_nodeNumber i
  have hj := one_le_nodeNumber j
  have hs : 0 < nodeNumber i + nodeNumber j - 1 := by linarith
  positivity

private theorem coefficient_factor_bound {m : ℕ} {h t : ℝ} (hh : 0 < h)
    {y : Fin m → ℝ} (hy : NodeBox h y) (ht0 : 0 ≤ t) (ht : t ≤ h / 128)
    {i j : Fin m} (hij : i ≠ j) :
    |(t - y j) / (y i - y j)| ≤
      (baseNode h j / |baseNode h i - baseNode h j|) *
        ((1 + numeratorError j) / (1 - pairError (nodeNumber i) (nodeNumber j))) := by
  have hbase := base_difference_pos hh hij
  have herr := pairError_le hij
  have hcomp : 0 < 1 - pairError (nodeNumber i) (nodeNumber j) := by
    norm_num [rho] at herr
    linarith
  have hD := denominator_bound hh hy hij
  have hDpos : 0 < |y i - y j| := (mul_pos hbase hcomp).trans_le hD
  have hn := numerator_bound hh hy ht0 ht j
  have hNpos : 0 ≤ baseNode h j * (1 + numeratorError j) := (abs_nonneg _).trans hn
  rw [abs_div]
  calc
    |t - y j| / |y i - y j| ≤
        (baseNode h j * (1 + numeratorError j)) / |y i - y j| :=
      div_le_div_of_nonneg_right hn hDpos.le
    _ ≤ (baseNode h j * (1 + numeratorError j)) /
        (|baseNode h i - baseNode h j| *
          (1 - pairError (nodeNumber i) (nodeNumber j))) :=
      div_le_div_of_nonneg_left hNpos (mul_pos hbase hcomp) hD
    _ = _ := by rw [div_mul_div_comm]

private theorem coefficient_bound_of_error_sum {m : ℕ} {h t : ℝ} (hh : 0 < h)
    {y : Fin m → ℝ} (hy : NodeBox h y) (ht0 : 0 ≤ t) (ht : t ≤ h / 128)
    (i : Fin m)
    (herrors : (∑ j ∈ univ.erase i, pairError (nodeNumber i) (nodeNumber j)) ≤ 10 * rho) :
    |coefficient t y i| ≤ 8 / nodeNumber i := by
  let s := univ.erase i
  let a := fun j : Fin m => numeratorError j
  let b := fun j : Fin m => pairError (nodeNumber i) (nodeNumber j)
  have ha0 : ∀ j ∈ s, 0 ≤ a j := fun j _ => numeratorError_nonneg j
  have hA : (∑ j ∈ s, a j) ≤ 3 / 16 := by
    calc
      (∑ j ∈ s, a j) ≤ 12 * rho := numerator_sum_bound i
      _ = 3 / 16 := by norm_num [rho]
  have hAsmall : (∑ j ∈ s, a j) < 1 := by linarith
  have hprodA : (∏ j ∈ s, (1 + a j)) ≤ 16 / 13 := by
    apply (prod_one_add_le_inv_one_sub_sum s a ha0 hAsmall).trans
    apply (div_le_iff₀ (by linarith : 0 < 1 - ∑ j ∈ s, a j)).2
    linarith
  have hb : ∀ j ∈ s, 0 ≤ b j ∧ b j ≤ 1 := by
    intro j hj
    refine ⟨pairError_nonneg _ _, ?_⟩
    have he := pairError_le (Ne.symm (mem_erase.mp hj).1)
    norm_num [rho] at he
    exact he.trans (by norm_num)
  have hB : (∑ j ∈ s, b j) ≤ 5 / 32 := by
    calc
      (∑ j ∈ s, b j) ≤ 10 * rho := herrors
      _ = 5 / 32 := by norm_num [rho]
  have hprodB : (27 / 32 : ℝ) ≤ ∏ j ∈ s, (1 - b j) := by
    have hp := one_sub_sum_le_prod_one_sub s b hb
    linarith
  have hprodBpos : 0 < ∏ j ∈ s, (1 - b j) := by linarith
  have hratio : (∏ j ∈ s, (1 + a j)) / (∏ j ∈ s, (1 - b j)) ≤ 2 := by
    apply (div_le_iff₀ hprodBpos).2
    linarith
  have hpoint : |coefficient t y i| ≤
      (∏ j ∈ s, baseNode h j / |baseNode h i - baseNode h j|) *
        ((∏ j ∈ s, (1 + a j)) / (∏ j ∈ s, (1 - b j))) := by
    rw [coefficient, Finset.abs_prod, ← prod_div_distrib, ← prod_mul_distrib]
    apply prod_le_prod (fun j _ => abs_nonneg _)
    intro j hj
    exact coefficient_factor_bound hh hy ht0 ht (Ne.symm (mem_erase.mp hj).1)
  have hbase : (∏ j ∈ s, baseNode h j / |baseNode h i - baseNode h j|) =
      |coefficient 0 (baseNode h) i| := by
    rw [coefficient, Finset.abs_prod]
    apply prod_congr rfl
    intro j _
    have hj0 : 0 ≤ baseNode h j := by dsimp [baseNode]; positivity
    rw [abs_div, zero_sub, abs_neg, abs_of_nonneg hj0]
  rw [hbase] at hpoint
  calc
    |coefficient t y i| ≤ |coefficient 0 (baseNode h) i| *
        ((∏ j ∈ s, (1 + a j)) / (∏ j ∈ s, (1 - b j))) := hpoint
    _ ≤ |coefficient 0 (baseNode h) i| * 2 :=
      mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
    _ ≤ (4 / nodeNumber i) * 2 :=
      mul_le_mul_of_nonneg_right (base_coefficient_bound hh i) (by norm_num)
    _ = _ := by ring

/- The manuscript's uniform coefficient estimate is unconditional: the
denominator perturbation sum is supplied by its finite interval proof. -/
theorem coefficient_bound {m : ℕ} {h t : ℝ} (hh : 0 < h)
    {y : Fin m → ℝ} (hy : NodeBox h y) (ht0 : 0 ≤ t) (ht : t ≤ h / 128)
    (i : Fin m) : |coefficient t y i| ≤ 8 / nodeNumber i := by
  apply coefficient_bound_of_error_sum hh hy ht0 ht i
  change (∑ j ∈ univ.erase i,
    2 * rho / (|((i.val + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ)| *
      Real.sqrt (max ((i.val + 1 : ℕ) : ℝ) ((j.val + 1 : ℕ) : ℝ)))) ≤ 10 * rho
  rw [sum_fin_succ_erase i (fun j : ℕ =>
    2 * rho / (|((i.val + 1 : ℕ) : ℝ) - (j : ℝ)| *
      Real.sqrt (max ((i.val + 1 : ℕ) : ℝ) (j : ℝ))))]
  exact ObservationLabelPerturbationSums.denominator_sum_bound m (i.val + 1)
    (by omega) (by omega)

end Extensions.ObservationLabelLagrange

#print axioms Extensions.ObservationLabelLagrange.coefficient_bound
