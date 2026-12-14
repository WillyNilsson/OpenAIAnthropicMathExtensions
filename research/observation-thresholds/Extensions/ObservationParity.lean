import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Independent sign likelihoods, parity-restricted configuration weights,
and the exact cost of the singleton cuts in a two-track chain.
Signs are represented by Booleans with false for +1. This file proves
identities at arbitrary likelihood weights. The identification of these
weights with a physical trajectory or a protocol is a separate argument.
-/

open Finset
noncomputable section
namespace Extensions.ObservationParity
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def sign (x : Bool) : ℝ := if x then -1 else 1

def parity (v : ι → Bool) : ℝ := ∏ i, sign (v i)

omit [DecidableEq ι] in
theorem parity_unit (v : ι → Bool) : parity v * parity v = 1 := by
  rw [parity, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => by cases h : v i <;> simp [sign]

omit [DecidableEq ι] in
theorem parity_one_or_neg (v : ι → Bool) : parity v = 1 ∨ parity v = -1 := by
  have he : (parity v - 1) * (parity v + 1) = 0 := by
    nlinarith only [parity_unit v]
  rcases mul_eq_zero.mp he with h|h
  · left; linarith
  · right; linarith

def weight (w : ι → Bool → ℝ) (v : ι → Bool) : ℝ := ∏ i, w i (v i)

def mass (w : ι → Bool → ℝ) (z : ℝ) : ℝ :=
  ∑ v : ι → Bool, if parity v = z then weight w v else 0

/-- Exact normalization of the two parity classes combined. -/
theorem sum_mass (w : ι → Bool → ℝ) :
    mass w 1 + mass w (-1) = ∏ i, (w i false + w i true) := by
  have he : (∏ i, (w i false + w i true)) = ∑ v : ι → Bool, weight w v := by
    simpa [Fintype.sum_bool,add_comm,weight] using (Fintype.prod_sum w)
  rw [he, mass,mass,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rcases parity_one_or_neg v with h|h <;> norm_num [h]

/-- Difference of unnormalized likelihoods, with no division by a
possibly zero normalizer. -/
theorem difference_mass (w : ι → Bool → ℝ) :
    mass w 1 - mass w (-1) = ∏ i, (w i false - w i true) := by
  have he : (∏ i, (w i false - w i true)) =
      ∑ v : ι → Bool, parity v * weight w v := by
    have e := Fintype.prod_sum (fun (i : ι) (x : Bool) => sign x * w i x)
    simp only [Fintype.sum_bool, prod_mul_distrib] at e
    simpa [sign, parity, weight, sub_eq_add_neg, add_comm] using e
  rw [he,mass,mass,← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  rcases parity_one_or_neg v with h|h <;> norm_num [h]

/-- An unobserved, or uninformative, sign suffices for exact blindness. -/
theorem blind_iff (w : ι → Bool → ℝ) :
    mass w 1 = mass w (-1) ↔ ∃ i, w i false = w i true := by
  rw [←sub_eq_zero, difference_mass]
  simp [prod_eq_zero_iff,sub_eq_zero]

/-- Parity gap as a posterior bias when all local weights have positive sums. -/
theorem relative_bias (w : ι → Bool → ℝ)
    (h : ∀ i, 0 < w i false + w i true) :
    (mass w 1 - mass w (-1))/(mass w 1 + mass w (-1)) =
    ∏ i, ((w i false - w i true)/(w i false + w i true)) ∧
    0 < mass w 1 + mass w (-1) := by
  rw [difference_mass, sum_mass, prod_div_distrib]
  exact ⟨rfl,prod_pos (fun i _ => h i)⟩

def step (t : ι → ℝ) (i : ι) (x : Bool) : ℝ :=
  if x then (1 - t i)/2 else (1 + t i)/2

/-- Total product weight of all binary routes ending with even parity. -/
theorem route_weight (t : ι → ℝ) :
    mass (step t) 1 = (1 + ∏ i, t i)/2 := by
  have hs := sum_mass (step t)
  have hd := difference_mass (step t)
  have hs' (i : ι) : step t i false + step t i true = 1 := by simp [step];ring
  have hd' (i : ι) : step t i false - step t i true = t i := by simp [step];ring
  simp_rw [hs',prod_const_one] at hs
  simp_rw [hd'] at hd
  linarith

/-- Flipping transition signs multiplies the observed difference by the
product of the strengths, even when some strengths vanish. -/
theorem route_direction (t : ι → ℝ) (b : ι → Bool) :
    mass (step t) 1 - mass (step (fun i => sign (b i)*t i)) 1 =
       (1 - parity b)/2 * ∏ i, t i := by
  rw [route_weight,route_weight,prod_mul_distrib, parity]
  ring

def baseCost (u : ι → ℝ) : ℝ := ∑ i, (1-u i)/2

/-- At each step select one node on the source side. The Boolean x i
records whether the selected node changes track at that step, and b i
whether a change is the favored transition. The cost charges the other
transition, from the selected node into the complement. -/
def cutCost (u : ι → ℝ) (b x : ι → Bool) : ℝ :=
  ∑ i, step (fun j => sign (b j) * u j) i (!(x i))

omit [DecidableEq ι] in
theorem cost_split (u : ι → ℝ) (b x : ι → Bool) :
    cutCost u b x = baseCost u + ∑ i, if x i = b i then 0 else u i := by
  rw [cutCost,baseCost, ←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : b i <;> cases g : x i <;> norm_num [step, sign, h, g] <;> ring

private lemma flip_one (b : ι → Bool) (j : ι) :
    parity (fun i => if i = j then !(b i) else b i) = -parity b := by
  unfold parity
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun i => sign (b i)) (mem_univ j)]
  have he : (∏ i ∈ univ.erase j, sign (if i = j then !(b i) else b i)) =
      ∏ i ∈ univ.erase j, sign (b i) := by
    exact prod_congr rfl fun i hi => by rw [if_neg (mem_erase.mp hi).1]
  rw [he]
  have hs : ∀ a, sign (!a) = -sign a := by intro x; cases x <;> norm_num [sign]
  simp only [ite_true,hs,neg_mul]

/-- Sharp optimization over all singleton choices. The two sides of the
cut have opposite boundary tracks. The case of zero strength is allowed. -/
theorem least_cut (u : ι → ℝ) (b : ι → Bool) (hu : ∀ i, 0 ≤ u i)
    (j : ι) (hj : ∀ i, u j ≤ u i) :
    IsLeast {z | ∃ x, parity x = -1 ∧ cutCost u b x = z}
      (baseCost u + if parity b = 1 then u j else 0) := by
  constructor
  · rcases parity_one_or_neg b with h|h
    · refine ⟨fun i => if i = j then !(b i) else b i, ?_, ?_⟩
      · rw [flip_one,h]
      · rw [cost_split, if_pos h]
        congr 1
        rw [sum_eq_single j]
        · cases h1 : b j <;> simp
        · intro i _ h1
          simp [h1]
        · simp
    · exact ⟨b,h,by rw [cost_split]; norm_num [h]⟩
  · rintro z ⟨x,hx,rfl⟩
    rw [cost_split]
    apply add_le_add_right
    have nonneg (i : ι) (_ : i ∈ univ) :
        0 ≤ if x i = b i then (0 : ℝ) else u i := by split <;> simp [hu]
    split
    next h =>
      have hn : x ≠ b := by intro he; subst x; linarith
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
      have hl := single_le_sum nonneg (mem_univ i)
      rw [if_neg hi] at hl
      exact (hj i).trans hl
    next => exact sum_nonneg nonneg

/-- The extra cut with capacity one accounts for the two end edges. -/
theorem capped_least (u : ι → ℝ) (b : ι → Bool) (hu : ∀ i, 0 ≤ u i)
    (j : ι) (hj : ∀ i, u j ≤ u i) :
    IsLeast (insert (1 : ℝ) {z | ∃ x, parity x = -1 ∧ cutCost u b x = z})
      (min 1 (baseCost u + if parity b = 1 then u j else 0)) := by
  have he := least_cut u b hu j hj
  constructor
  · rcases min_choice (1 : ℝ) (baseCost u + if parity b = 1 then u j else 0) with h|h
    · rw [h]; exact Set.mem_insert _ _
    · rw [h]; exact Set.mem_insert_of_mem _ he.1
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with ht|ht
    · rw [ht]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (he.2 ht)

theorem capacity_difference (C u : ℝ) (hu : 0 ≤ u) :
    min 1 (C+u) - min 1 C = min u (max 0 (1-C)) := by
  rcases le_total C 1 with h|h
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    rcases le_total (C+u) 1 with e|e
    · rw [min_eq_right e, min_eq_left (show u ≤ 1-C by linarith)]
      ring
    · rw [min_eq_left e, min_eq_right (show 1-C ≤ u by linarith)]
  · rw [min_eq_left h,max_eq_left (show 1-C ≤ 0 by linarith),
      min_eq_right hu, min_eq_left (show 1 ≤ C+u by linarith), sub_self]

#print axioms Extensions.ObservationParity.parity_unit
#print axioms Extensions.ObservationParity.parity_one_or_neg
#print axioms Extensions.ObservationParity.sum_mass
#print axioms Extensions.ObservationParity.difference_mass
#print axioms Extensions.ObservationParity.blind_iff
#print axioms Extensions.ObservationParity.relative_bias
#print axioms Extensions.ObservationParity.route_weight
#print axioms Extensions.ObservationParity.route_direction
#print axioms Extensions.ObservationParity.cost_split
#print axioms Extensions.ObservationParity.least_cut
#print axioms Extensions.ObservationParity.capped_least
#print axioms Extensions.ObservationParity.capacity_difference

end Extensions.ObservationParity
