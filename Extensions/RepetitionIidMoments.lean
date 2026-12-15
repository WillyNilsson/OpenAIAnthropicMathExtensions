import Extensions.RepetitionCountLaw
import Extensions.RepetitionRelativeEntropy

/-! Exact finite product moments and variance bounds for literal count laws. -/
noncomputable section
namespace Extensions.RepetitionIidMoments
open Finset RepetitionClassical RepetitionCountLaw
open scoped Classical

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

theorem expectation_product (p f : I → A → ℝ) :
    expectation (productLaw p) (fun x => ∏ i, f i (x i)) =
      ∏ i, expectation (p i) (f i) := by
  simp only [expectation, productLaw, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => p i a * f i a)).symm

theorem expectation_one (p : A → ℝ) (hp : IsProb p) :
    expectation p (fun _ => 1) = 1 := by
  simpa only [expectation, mul_one] using hp.2

theorem expectation_coordinate (p : I → A → ℝ) (hp : ∀ i, IsProb (p i))
    (i : I) (f : A → ℝ) :
    expectation (productLaw p) (fun x => f (x i)) = expectation (p i) f := by
  let g : I → A → ℝ := fun j a => if j = i then f a else 1
  have hg (x : I → A) : (∏ j, g j (x j)) = f (x i) := by
    simp [g]
  have hmean (j : I) : expectation (p j) (g j) =
      if j = i then expectation (p i) f else 1 := by
    by_cases hj : j = i
    · subst j
      simp only [g, if_true]
    · simpa only [g, if_neg hj] using expectation_one (p j) (hp j)
  have h := expectation_product p g
  simpa only [hg, hmean, Finset.prod_ite_eq', mem_univ, if_true] using h

theorem expectation_coordinate_cross_zero (p : I → A → ℝ)
    (_hp : ∀ i, IsProb (p i)) (i j : I) (hij : i ≠ j)
    (f g : A → ℝ) (hf : expectation (p i) f = 0) :
    expectation (productLaw p) (fun x => f (x i) * g (x j)) = 0 := by
  let z : I → A → ℝ := fun k a =>
    (if k = i then f a else 1) * (if k = j then g a else 1)
  have hz (x : I → A) : (∏ k, z k (x k)) = f (x i) * g (x j) := by
    simp only [z, Finset.prod_mul_distrib]
    simp
  have h := expectation_product p z
  have he : expectation (productLaw p) (fun x => f (x i) * g (x j)) =
      ∏ k, expectation (p k) (z k) := by simpa only [hz] using h
  rw [he]
  apply Finset.prod_eq_zero (mem_univ i)
  simpa only [z, if_true, if_neg hij, mul_one] using hf

theorem expectation_sum_sq (p f : I → A → ℝ) (hp : ∀ i, IsProb (p i))
    (hf : ∀ i, expectation (p i) (f i) = 0) :
    expectation (productLaw p) (fun x => (∑ i, f i (x i)) ^ 2) =
      ∑ i, expectation (p i) (fun a => (f i a)^2) := by
  have hpoint (x : I → A) : (∑ i, f i (x i))^2 =
      ∑ i, ∑ j, f i (x i) * f j (x j) := by
    rw [pow_two, Finset.sum_mul_sum]
  simp_rw [hpoint]
  rw [expectation_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [expectation_sum]
  rw [Finset.sum_eq_single i]
  · simpa only [← pow_two] using expectation_coordinate p hp i (fun a => (f i a)^2)
  · intro j _ hji
    exact expectation_coordinate_cross_zero p hp i j (Ne.symm hji) (f i) (f j) (hf i)
  · simp

theorem expectation_sum_sq_le (p f : I → A → ℝ) (hp : ∀ i, IsProb (p i))
    (hf : ∀ i, expectation (p i) (f i) = 0) (v : I → ℝ)
    (hv : ∀ i, expectation (p i) (fun a => (f i a)^2) ≤ v i) :
    expectation (productLaw p) (fun x => (∑ i, f i (x i))^2) ≤ ∑ i, v i := by
  rw [expectation_sum_sq p f hp hf]
  exact Finset.sum_le_sum fun i _ => hv i

theorem centered_indicator_mean (r : A → ℝ) (hr : IsProb r) (a : A) :
    expectation r (fun x => (if x = a then 1 else 0) - r a) = 0 := by
  simp only [expectation, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, if_true,
    ← Finset.sum_mul, hr.2, one_mul, sub_self]

theorem centered_indicator_second (r : A → ℝ) (hr : IsProb r) (a : A) :
    expectation r (fun x => ((if x = a then 1 else 0) - r a)^2) =
      r a - (r a)^2 := by
  have he (x : A) : r x * ((if x = a then 1 else 0) - r a)^2 =
      (if x = a then r x * (1-2*r a) else 0) + r x * (r a)^2 := by
    split_ifs <;> ring
  simp only [expectation, he, Finset.sum_add_distrib, Finset.sum_ite_eq',
    mem_univ, if_true, ← Finset.sum_mul, hr.2, one_mul]
  ring

omit [DecidableEq I] [Fintype A] in
theorem count_centered (r : A → ℝ) (a : A) (x : I → A) :
    (∑ i, ((if x i = a then (1:ℝ) else 0) - r a)) =
      (count x a : ℝ) - (Fintype.card I : ℝ) * r a := by
  simp only [count, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.card_filter, Nat.cast_sum]
  simp

theorem iid_count_variance (r : A → ℝ) (hr : IsProb r) (a : A) :
    expectation (iid (I := I) r)
      (fun x => ((count x a : ℝ) - (Fintype.card I : ℝ) * r a)^2) =
      (Fintype.card I : ℝ) * (r a - (r a)^2) := by
  have h := expectation_sum_sq (fun _ : I => r)
    (fun _ : I => fun x => (if x = a then 1 else 0) - r a)
    (fun _ => hr) (fun _ => centered_indicator_mean r hr a)
  simpa only [iid, count_centered, centered_indicator_second r hr a,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

def countDeviation (r : A → ℝ) (x : I → A) : ℝ :=
  ∑ a, ((count x a : ℝ) - (Fintype.card I : ℝ) * r a)^2

omit [DecidableEq I] in
theorem countDeviation_nonneg (r : A → ℝ) (x : I → A) : 0 ≤ countDeviation r x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem iid_countDeviation_le (r : A → ℝ) (hr : IsProb r) :
    expectation (iid (I := I) r) (countDeviation r) ≤ Fintype.card I := by
  unfold countDeviation
  rw [expectation_sum]
  simp only [iid_count_variance r hr]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hr.2]
  have hn : 0 ≤ ∑ a, (r a)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hc : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  nlinarith

omit [Fintype I] [DecidableEq I] in
theorem expectation_const (p : A → ℝ) (hp : IsProb p) (c : ℝ) :
    expectation p (fun _ => c) = c := by
  simp only [expectation, ← Finset.sum_mul, hp.2, one_mul]

theorem iid_count_mean (r : A → ℝ) (hr : IsProb r) (a : A) :
    expectation (iid (I := I) r) (fun x => (count x a : ℝ)) =
      (Fintype.card I : ℝ) * r a := by
  have h : expectation (iid (I := I) r)
      (fun x => (count x a : ℝ) - (Fintype.card I : ℝ) * r a) = 0 := by
    simp_rw [← count_centered]
    rw [expectation_sum]
    apply Finset.sum_eq_zero
    intro i _
    exact (expectation_coordinate (fun _ : I => r) (fun _ => hr) i
      (fun x => (if x = a then 1 else 0) - r a)).trans (centered_indicator_mean r hr a)
  rw [expectation_sub, expectation_const _ (iid_isProb r hr)] at h
  linarith

end Extensions.RepetitionIidMoments

namespace Extensions.RepetitionIidMoments
open Finset RepetitionClassical RepetitionCountLaw
open scoped Classical
variable {Ω : Type*} [Fintype Ω]

def tailMass (p f : Ω → ℝ) (t : ℝ) : ℝ := ∑ a with t ≤ f a, p a

theorem mul_tailMass_le (p f : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hf : ∀ a, 0 ≤ f a) (t : ℝ) : t * tailMass p f t ≤ expectation p f := by
  unfold tailMass expectation
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ a ∈ univ.filter (fun a => t ≤ f a), p a * f a := by
      apply Finset.sum_le_sum
      intro a ha
      nlinarith [mul_nonneg (hp a) (sub_nonneg.mpr (Finset.mem_filter.mp ha).2)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun a _ _ => mul_nonneg (hp a) (hf a))

/-- Finite weighted Markov/Chebyshev bound on the literal threshold event. -/
theorem tailMass_le (p f : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hf : ∀ a, 0 ≤ f a) (t : ℝ) (ht : 0 < t)
    (v : ℝ) (hv : expectation p f ≤ v) : tailMass p f t ≤ v / t := by
  apply (le_div_iff₀ ht).mpr
  rw [mul_comm]
  exact (mul_tailMass_le p f hp hf t).trans hv

end Extensions.RepetitionIidMoments
