import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Finite classical sampling and conditional mixtures

All probability distributions in this file are literal nonnegative real
weights with sum one. Conditional means are defined on every fiber,
including fibers of probability zero.
-/

noncomputable section

namespace Extensions.RepetitionClassical

open Finset
open scoped Classical

variable {Ω B J Q : Type*}

/-- A finite real probability vector. -/
def IsProb {A : Type*} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def expectation [Fintype Ω] (p f : Ω → ℝ) : ℝ := ∑ ω, p ω * f ω

def l1Distance [Fintype Q] (v w : Q → ℝ) : ℝ := ∑ a, |v a - w a|

def l2DistanceSq [Fintype Q] (v w : Q → ℝ) : ℝ := ∑ a, (v a - w a) ^ 2

theorem l1Distance_nonneg [Fintype Q] (v w : Q → ℝ) : 0 ≤ l1Distance v w :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l2DistanceSq_nonneg [Fintype Q] (v w : Q → ℝ) :
    0 ≤ l2DistanceSq v w := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem l1Distance_triangle [Fintype Q] (u v w : Q → ℝ) :
    l1Distance u w ≤ l1Distance u v + l1Distance v w := by
  rw [l1Distance, l1Distance, l1Distance, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => abs_sub_le (u a) (v a) (w a)

theorem l2DistanceSq_triangle [Fintype Q] (u v w : Q → ℝ) :
    l2DistanceSq u w ≤ 2 * l2DistanceSq u v + 2 * l2DistanceSq w v := by
  simp only [l2DistanceSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (u a + w a - 2 * v a)]

theorem expectation_nonneg [Fintype Ω] (p f : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ expectation p f := Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (hf ω)

theorem expectation_mono [Fintype Ω] (p f g : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hfg : ∀ ω, f ω ≤ g ω) :
    expectation p f ≤ expectation p g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (hp ω)

theorem expectation_add [Fintype Ω] (p f g : Ω → ℝ) :
    expectation p (fun ω => f ω + g ω) = expectation p f + expectation p g := by
  simp only [expectation, mul_add, Finset.sum_add_distrib]

theorem expectation_sub [Fintype Ω] (p f g : Ω → ℝ) :
    expectation p (fun ω => f ω - g ω) = expectation p f - expectation p g := by
  simp only [expectation, mul_sub, Finset.sum_sub_distrib]

theorem expectation_sum [Fintype Ω] [Fintype J] (p : Ω → ℝ) (f : J → Ω → ℝ) :
    expectation p (fun ω => ∑ j, f j ω) = ∑ j, expectation p (f j) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

theorem expectation_const_mul [Fintype Ω] (p f : Ω → ℝ) (c : ℝ) :
    expectation p (fun ω => c * f ω) = c * expectation p f := by
  simp only [expectation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- Weighted Cauchy--Schwarz with actual nonnegative finite weights. -/
theorem weighted_sum_sq_le [Fintype Ω] (p f : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) :
    (∑ ω, p ω * f ω) ^ 2 ≤ (∑ ω, p ω) * ∑ ω, p ω * (f ω) ^ 2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun ω _ => hp ω) (fun ω _ => mul_nonneg (hp ω) (sq_nonneg _))
  intro ω _
  nlinarith

theorem expectation_sq_le [Fintype Ω] (p f : Ω → ℝ) (hp : IsProb p) :
    (expectation p f) ^ 2 ≤ expectation p (fun ω => (f ω) ^ 2) := by
  simpa only [expectation, hp.2, one_mul] using weighted_sum_sq_le p f hp.1

/-- Finite weighted l1/l2 comparison, keeping the complete expectation. -/
theorem expectation_l1_sq_le [Fintype Ω] [Fintype Q]
    (p : Ω → ℝ) (v w : Ω → Q → ℝ) (hp : IsProb p) :
    (expectation p (fun ω => l1Distance (v ω) (w ω))) ^ 2 ≤
      Fintype.card Q * expectation p (fun ω => l2DistanceSq (v ω) (w ω)) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (univ : Finset (Ω × Q))
    (f := fun z => p z.1) (g := fun z => p z.1 * (v z.1 z.2 - w z.1 z.2)^2)
    (r := fun z => p z.1 * |v z.1 z.2 - w z.1 z.2|)
    (fun z _ => hp.1 z.1)
    (fun z _ => mul_nonneg (hp.1 z.1) (sq_nonneg _))
    (fun z _ => le_of_eq (by rw [mul_pow, sq_abs]; ring))
  simpa only [Fintype.sum_prod_type, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, hp.2, one_mul, mul_one,
    expectation, l1Distance, l2DistanceSq, Finset.card_univ] using h

theorem expectation_l1_le [Fintype Ω] [Fintype Q]
    (p : Ω → ℝ) (v w : Ω → Q → ℝ) (hp : IsProb p)
    (e : ℝ) (he : expectation p (fun ω => l2DistanceSq (v ω) (w ω)) ≤ e) :
    expectation p (fun ω => l1Distance (v ω) (w ω)) ≤
      Real.sqrt (Fintype.card Q * e) := by
  apply Real.le_sqrt_of_sq_le
  exact (expectation_l1_sq_le p v w hp).trans
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))

/-- Product law on an actual finite product of outcome sets. -/
def productLaw [Fintype J] (v : J → Q → ℝ) (x : J → Q) : ℝ := ∏ j, v j (x j)

theorem sum_productLaw [Fintype J] [Fintype Q] (v : J → Q → ℝ) :
    (∑ x : J → Q, productLaw v x) = ∏ j, ∑ a, v j a := by
  simpa only [productLaw, Fintype.piFinset_univ] using
    (Finset.sum_prod_piFinset (univ : Finset Q) v)

theorem productLaw_isProb [Fintype J] [Fintype Q]
    (v : J → Q → ℝ) (hv : ∀ j, IsProb (v j)) : IsProb (productLaw v) := by
  refine ⟨fun x => Finset.prod_nonneg (fun j _ => (hv j).1 (x j)), ?_⟩
  rw [sum_productLaw]
  simp only [(hv _).2, Finset.prod_const_one]

theorem productLaw_factor [Fintype J] (v : J → Q → ℝ) (x : J → Q) (i : J) :
    productLaw v x = v i (x i) * ∏ j ∈ univ.erase i, v j (x j) :=
  (Finset.mul_prod_erase univ (fun j => v j (x j)) (mem_univ i)).symm

/-- Changing one factor of a product probability law changes its l1
distance by exactly the l1 distance of that factor. -/
theorem l1_productLaw_one_change [Fintype J] [Fintype Q]
    (v w : J → Q → ℝ) (i : J) (hv : ∀ j, IsProb (v j))
    (heq : ∀ j, j ≠ i → v j = w j) :
    l1Distance (productLaw v) (productLaw w) = l1Distance (v i) (w i) := by
  let t : J → Q → ℝ := fun j a => if j = i then |v i a - w i a| else v j a
  have hpoint (x : J → Q) :
      |productLaw v x - productLaw w x| = productLaw t x := by
    have hw : (∏ j ∈ univ.erase i, w j (x j)) = ∏ j ∈ univ.erase i, v j (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [heq j (Finset.mem_erase.mp hj).1]
    have ht : (∏ j ∈ univ.erase i, t j (x j)) = ∏ j ∈ univ.erase i, v j (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [t, if_neg (Finset.mem_erase.mp hj).1]
    rw [productLaw_factor v x i, productLaw_factor w x i,
      productLaw_factor t x i, hw, ht, ← sub_mul, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg (fun j _ => (hv j).1 (x j)))]
    simp only [t, if_true]
  calc
    l1Distance (productLaw v) (productLaw w) = ∑ x, productLaw t x := by
      exact Finset.sum_congr rfl (fun x _ => hpoint x)
    _ = ∏ j, ∑ a, t j a := sum_productLaw t
    _ = ∏ j : J, if j = i then l1Distance (v i) (w i) else 1 := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · simp only [t, if_pos hj, l1Distance]
      · simp only [t, if_neg hj, (hv j).2]
    _ = l1Distance (v i) (w i) := by simp

/-- Telescoping products of actual finite probability vectors, in l1. -/
theorem l1_productLaw_le_sum [Fintype J] [Fintype Q]
    (v w : J → Q → ℝ) (hv : ∀ j, IsProb (v j)) (hw : ∀ j, IsProb (w j)) :
    l1Distance (productLaw v) (productLaw w) ≤ ∑ j, l1Distance (v j) (w j) := by
  let hybrid (s : Finset J) (j : J) := if j ∈ s then v j else w j
  have hprob (s : Finset J) (j : J) : IsProb (hybrid s j) := by
    dsimp only [hybrid]
    split_ifs
    · exact hv j
    · exact hw j
  have hbound (s : Finset J) :
      l1Distance (productLaw (hybrid s)) (productLaw w) ≤
        ∑ j ∈ s, l1Distance (v j) (w j) := by
    induction s using Finset.induction_on with
    | empty => simp [hybrid, l1Distance]
    | @insert i s hi ih =>
      have hone : l1Distance (productLaw (hybrid (insert i s)))
          (productLaw (hybrid s)) = l1Distance (v i) (w i) := by
        rw [l1_productLaw_one_change (hybrid (insert i s)) (hybrid s) i
          (hprob (insert i s))]
        · simp only [hybrid, mem_insert, true_or, if_true, if_neg hi]
        · intro j hji
          simp only [hybrid, mem_insert, hji, false_or]
      calc
        l1Distance (productLaw (hybrid (insert i s))) (productLaw w) ≤
            l1Distance (productLaw (hybrid (insert i s))) (productLaw (hybrid s)) +
              l1Distance (productLaw (hybrid s)) (productLaw w) :=
          l1Distance_triangle _ _ _
        _ ≤ l1Distance (v i) (w i) + ∑ j ∈ s, l1Distance (v j) (w j) := by
          rw [hone]
          exact add_le_add le_rfl ih
        _ = _ := (Finset.sum_insert (f := fun j => l1Distance (v j) (w j)) hi).symm
  simpa only [hybrid, mem_univ, if_true] using hbound univ

/-- Mixing laws cannot increase the average l1 distance. -/
theorem l1_mixture_le [Fintype Ω] [Fintype Q]
    (p : Ω → ℝ) (v w : Ω → Q → ℝ) (hp : ∀ ω, 0 ≤ p ω) :
    l1Distance (fun a => ∑ ω, p ω * v ω a) (fun a => ∑ ω, p ω * w ω a) ≤
      expectation p (fun ω => l1Distance (v ω) (w ω)) := by
  calc
    l1Distance (fun a => ∑ ω, p ω * v ω a) (fun a => ∑ ω, p ω * w ω a) =
        ∑ a, |∑ ω, p ω * (v ω a - w ω a)| := by
      simp only [l1Distance, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ a, ∑ ω, p ω * |v ω a - w ω a| := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [abs_mul, abs_of_nonneg (hp _)] using
        Finset.abs_sum_le_sum_abs (fun ω => p ω * (v ω a - w ω a)) univ
    _ = _ := by rw [Finset.sum_comm]; simp only [expectation, l1Distance, Finset.mul_sum]

section Conditioning

variable [Fintype Ω]

/-- Probability of the actual finite conditioning fiber. -/
def fiberMass (p : Ω → ℝ) (b : Ω → B) (t : B) : ℝ :=
  ∑ ω with b ω = t, p ω

theorem fiberMass_nonneg (p : Ω → ℝ) (b : Ω → B)
    (hp : ∀ ω, 0 ≤ p ω) (t : B) : 0 ≤ fiberMass p b t :=
  Finset.sum_nonneg fun ω _ => hp ω

theorem fiberMass_isProb [Fintype B] (p : Ω → ℝ) (b : Ω → B) (hp : IsProb p) :
    IsProb (fiberMass p b) := by
  refine ⟨fiberMass_nonneg p b hp.1, ?_⟩
  exact (Finset.sum_fiberwise univ b p).trans hp.2

theorem weight_eq_zero_of_fiberMass_eq_zero (p : Ω → ℝ) (b : Ω → B)
    (hp : ∀ ω, 0 ≤ p ω) (t : B) (hzero : fiberMass p b t = 0)
    (ω : Ω) (hω : b ω = t) : p ω = 0 := by
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun ω _ => hp ω)).mp hzero ω (by simp [hω])

/-- Actual fiber conditional mean. On a zero-mass fiber, use the supplied
probability vector; that choice has no effect on any weighted identity. -/
def conditionalMean (p : Ω → ℝ) (b : Ω → B) (v : Ω → Q → ℝ)
    (fallback : B → Q → ℝ) (t : B) (a : Q) : ℝ :=
  if fiberMass p b t = 0 then fallback t a
  else (fiberMass p b t)⁻¹ * ∑ ω with b ω = t, p ω * v ω a

theorem conditionalMean_isProb [Fintype Q] (p : Ω → ℝ) (b : Ω → B)
    (v : Ω → Q → ℝ) (fallback : B → Q → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hv : ∀ ω, IsProb (v ω))
    (hf : ∀ t, IsProb (fallback t)) (t : B) :
    IsProb (conditionalMean p b v fallback t) := by
  by_cases hm : fiberMass p b t = 0
  · simpa only [IsProb, conditionalMean, hm, if_true] using hf t
  · refine ⟨fun a => ?_, ?_⟩
    · simp only [conditionalMean, if_neg hm]
      exact mul_nonneg (inv_nonneg.mpr (fiberMass_nonneg p b hp t))
        (Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) ((hv ω).1 a))
    · simp only [conditionalMean, if_neg hm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (hv _).2, mul_one]
      exact inv_mul_cancel₀ hm

/-- Group an actual expectation by its conditioning fibers. -/
theorem expectation_fiber [Fintype B] (p : Ω → ℝ) (b : Ω → B) (f : B → ℝ) :
    expectation p (fun ω => f (b ω)) = ∑ t, fiberMass p b t * f t := by
  rw [expectation, ← Finset.sum_fiberwise univ b (fun ω => p ω * f (b ω))]
  apply Finset.sum_congr rfl
  intro t _
  simp only [fiberMass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ω hω
  rw [(Finset.mem_filter.mp hω).2]

theorem fiberMass_mul_conditionalMean (p : Ω → ℝ) (b : Ω → B)
    (v : Ω → Q → ℝ) (fallback : B → Q → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (t : B) (a : Q) :
    fiberMass p b t * conditionalMean p b v fallback t a =
      ∑ ω with b ω = t, p ω * v ω a := by
  by_cases hm : fiberMass p b t = 0
  · rw [hm, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro ω hω
    rw [weight_eq_zero_of_fiberMass_eq_zero p b hp t hm ω
      (Finset.mem_filter.mp hω).2, zero_mul]
  · simp only [conditionalMean, if_neg hm, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]

/-- Every actual weighted statistic of the conditional vector is independent
of its arbitrary values on zero-probability fibers. -/
theorem expectation_conditionalMean_fallback (p : Ω → ℝ) (b : Ω → B)
    (v : Ω → Q → ℝ) (f g : B → Q → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (F : Ω → (Q → ℝ) → ℝ) :
    expectation p (fun ω => F ω (conditionalMean p b v f (b ω))) =
      expectation p (fun ω => F ω (conditionalMean p b v g (b ω))) := by
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hm : fiberMass p b (b ω) = 0
  · rw [weight_eq_zero_of_fiberMass_eq_zero p b hp (b ω) hm ω rfl]
    simp only [zero_mul]
  · have heq : conditionalMean p b v f (b ω) = conditionalMean p b v g (b ω) := by
      funext a
      simp only [conditionalMean, if_neg hm]
    change p ω * F ω (conditionalMean p b v f (b ω)) =
      p ω * F ω (conditionalMean p b v g (b ω))
    rw [heq]

/-- Jensen's squared-error inequality on each actual finite fiber. -/
theorem conditionalMean_sq_le (p : Ω → ℝ) (b : Ω → B)
    (v : Ω → Q → ℝ) (u : B → Q → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (t : B) (a : Q) :
    fiberMass p b t * (conditionalMean p b v u t a - u t a)^2 ≤
      ∑ ω with b ω = t, p ω * (v ω a - u t a)^2 := by
  by_cases hm : fiberMass p b t = 0
  · rw [hm, zero_mul]
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)
  have hmpos : 0 < fiberMass p b t :=
    lt_of_le_of_ne (fiberMass_nonneg p b hp t) (Ne.symm hm)
  have hid : fiberMass p b t * (conditionalMean p b v u t a - u t a) =
      ∑ ω with b ω = t, p ω * (v ω a - u t a) := by
    rw [mul_sub, fiberMass_mul_conditionalMean p b v u hp t a]
    simp only [fiberMass, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  apply (mul_le_mul_iff_right₀ hmpos).mp
  calc
    fiberMass p b t * (fiberMass p b t *
        (conditionalMean p b v u t a - u t a)^2) =
        (fiberMass p b t * (conditionalMean p b v u t a - u t a))^2 := by ring
    _ = (∑ ω with b ω = t, p ω * (v ω a - u t a))^2 := by rw [hid]
    _ ≤ _ := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (f := p) (g := fun ω => p ω * (v ω a - u t a)^2)
        (r := fun ω => p ω * (v ω a - u t a))
        (fun ω _ => hp ω) (fun ω _ => mul_nonneg (hp ω) (sq_nonneg _))
      intro ω _
      exact le_of_eq (by ring)

/-- Global conditional Jensen, including all zero-mass fibers explicitly. -/
theorem conditionalMean_l2_le [Fintype B] [Fintype Q] (p : Ω → ℝ) (b : Ω → B)
    (v : Ω → Q → ℝ) (u : B → Q → ℝ) (hp : ∀ ω, 0 ≤ p ω) :
    expectation p (fun ω => l2DistanceSq
      (conditionalMean p b v u (b ω)) (u (b ω))) ≤
    expectation p (fun ω => l2DistanceSq (v ω) (u (b ω))) := by
  rw [expectation_fiber p b (fun t =>
    l2DistanceSq (conditionalMean p b v u t) (u t))]
  rw [expectation, ← Finset.sum_fiberwise univ b
    (fun ω => p ω * l2DistanceSq (v ω) (u (b ω)))]
  apply Finset.sum_le_sum
  intro t _
  calc
    fiberMass p b t * l2DistanceSq (conditionalMean p b v u t) (u t) =
        ∑ a, fiberMass p b t * (conditionalMean p b v u t a - u t a)^2 := by
          simp only [l2DistanceSq, Finset.mul_sum]
    _ ≤ ∑ a, ∑ ω with b ω = t, p ω * (v ω a - u t a)^2 :=
      Finset.sum_le_sum fun a _ => conditionalMean_sq_le p b v u hp t a
    _ = ∑ ω with b ω = t, p ω * l2DistanceSq (v ω) (u (b ω)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω hω
      rw [(Finset.mem_filter.mp hω).2]
      simp only [l2DistanceSq, Finset.mul_sum]

/-- Conditional Jensen with an independent arbitrary fallback vector.
In quantum applications the fallback can be the Born vector of a fixed density. -/
theorem conditionalMean_l2_le_fallback [Fintype B] [Fintype Q]
    (p : Ω → ℝ) (b : Ω → B) (v : Ω → Q → ℝ)
    (u f : B → Q → ℝ) (hp : ∀ ω, 0 ≤ p ω) :
    expectation p (fun ω => l2DistanceSq
      (conditionalMean p b v f (b ω)) (u (b ω))) ≤
      expectation p (fun ω => l2DistanceSq (v ω) (u (b ω))) :=
  (expectation_conditionalMean_fallback p b v f u hp
    (fun ω w => l2DistanceSq w (u (b ω)))).trans_le
    (conditionalMean_l2_le p b v u hp)

end Conditioning

section Mixtures

variable [Fintype Ω] [Fintype J] [Fintype Q]

def productMixture (p : Ω → ℝ) (v : Ω → J → Q → ℝ) (x : J → Q) : ℝ :=
  ∑ ω, p ω * productLaw (v ω) x

theorem mixture_isProb (p : Ω → ℝ) (v : Ω → Q → ℝ)
    (hp : IsProb p) (hv : ∀ ω, IsProb (v ω)) :
    IsProb (fun a => ∑ ω, p ω * v ω a) := by
  refine ⟨fun a => Finset.sum_nonneg (fun ω _ => mul_nonneg (hp.1 ω) ((hv ω).1 a)), ?_⟩
  rw [Finset.sum_comm]
  simpa only [← Finset.mul_sum, (hv _).2, mul_one] using hp.2

theorem productMixture_isProb (p : Ω → ℝ) (v : Ω → J → Q → ℝ)
    (hp : IsProb p) (hv : ∀ ω j, IsProb (v ω j)) : IsProb (productMixture p v) :=
  mixture_isProb p (fun ω => productLaw (v ω)) hp
    (fun ω => productLaw_isProb (v ω) (hv ω))

/-- Telescope before mixing, with every product factor an actual probability vector. -/
theorem l1_productMixture_le_sum (p : Ω → ℝ) (v w : Ω → J → Q → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hv : ∀ ω j, IsProb (v ω j))
    (hw : ∀ ω j, IsProb (w ω j)) :
    l1Distance (productMixture p v) (productMixture p w) ≤
      ∑ j, expectation p (fun ω => l1Distance (v ω j) (w ω j)) := by
  calc
    l1Distance (productMixture p v) (productMixture p w) ≤
        expectation p (fun ω => l1Distance (productLaw (v ω)) (productLaw (w ω))) :=
      l1_mixture_le p (fun ω => productLaw (v ω)) (fun ω => productLaw (w ω)) hp
    _ ≤ expectation p (fun ω => ∑ j, l1Distance (v ω j) (w ω j)) :=
      expectation_mono _ _ _ hp (fun ω => l1_productLaw_le_sum _ _ (hv ω) (hw ω))
    _ = _ := by
      simp only [expectation, Finset.mul_sum]
      exact Finset.sum_comm

omit [Fintype Q] in
/-- The literal mixture of conditional tensor powers does not depend on
the choice of zero-fiber fallback, even before taking a norm. -/
theorem productMixture_conditionalMean_fallback (p : Ω → ℝ) (b : Ω → B)
    (v : Ω → Q → ℝ) (f g : B → Q → ℝ) (hp : ∀ ω, 0 ≤ p ω) :
    productMixture p (fun ω (_ : J) => conditionalMean p b v f (b ω)) =
      productMixture p (fun ω (_ : J) => conditionalMean p b v g (b ω)) := by
  funext x
  exact expectation_conditionalMean_fallback p b v f g hp
    (fun _ w => productLaw (fun _ : J => w) x)

variable [Fintype B]

omit [Fintype Q] in
/-- Collapse repeated copies of the same conditional vector to the actual
finite distribution of frequency labels. -/
theorem productMixture_fiber (p : Ω → ℝ) (b : Ω → B) (w : B → Q → ℝ) :
    productMixture p (fun ω (_ : J) => w (b ω)) =
      productMixture (fiberMass p b) (fun t (_ : J) => w t) := by
  funext x
  exact expectation_fiber p b (fun t => productLaw (fun _ : J => w t) x)

omit [Fintype J] in
/-- Conditional Jensen and the squared triangle inequality give the factor four. -/
theorem conditionalMean_error_four (p : Ω → ℝ) (b : Ω → B)
    (v : Ω → J → Q → ℝ) (u : B → Q → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (j₂ j : J) (e : ℝ)
    (herror : ∀ i, expectation p (fun ω => l2DistanceSq (v ω i) (u (b ω))) ≤ e) :
    expectation p (fun ω => l2DistanceSq (v ω j)
      (conditionalMean p b (fun ω => v ω j₂) u (b ω))) ≤ 4 * e := by
  let W := conditionalMean p b (fun ω => v ω j₂) u
  have hW : expectation p (fun ω => l2DistanceSq (W (b ω)) (u (b ω))) ≤ e :=
    (conditionalMean_l2_le p b (fun ω => v ω j₂) u hp).trans (herror j₂)
  calc
    expectation p (fun ω => l2DistanceSq (v ω j) (W (b ω))) ≤
        expectation p (fun ω => 2 * l2DistanceSq (v ω j) (u (b ω)) +
          2 * l2DistanceSq (W (b ω)) (u (b ω))) :=
      expectation_mono _ _ _ hp (fun ω => l2DistanceSq_triangle _ _ _)
    _ = 2 * expectation p (fun ω => l2DistanceSq (v ω j) (u (b ω))) +
        2 * expectation p (fun ω => l2DistanceSq (W (b ω)) (u (b ω))) := by
      rw [expectation_add, expectation_const_mul, expectation_const_mul]
    _ ≤ 4 * e := by linarith [herror j]

omit [Fintype J] in
theorem conditionalMean_l1_le (p : Ω → ℝ) (b : Ω → B)
    (v : Ω → J → Q → ℝ) (u : B → Q → ℝ) (hp : IsProb p)
    (j₂ j : J) (e : ℝ)
    (herror : ∀ i, expectation p (fun ω => l2DistanceSq (v ω i) (u (b ω))) ≤ e) :
    expectation p (fun ω => l1Distance (v ω j)
      (conditionalMean p b (fun ω => v ω j₂) u (b ω))) ≤
      2 * Real.sqrt (Fintype.card Q * e) := by
  have h := expectation_l1_le p (fun ω => v ω j)
    (fun ω => conditionalMean p b (fun ω => v ω j₂) u (b ω)) hp (4 * e)
    (conditionalMean_error_four p b v u hp.1 j₂ j e herror)
  have heq : (Fintype.card Q : ℝ) * (4 * e) = 4 * (Fintype.card Q * e) := by ring
  have hsqrt : Real.sqrt (4 : ℝ) = 2 := by norm_num
  simpa only [heq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt] using h

omit [Fintype J] in
theorem conditionalMean_error_four_fallback (p : Ω → ℝ) (b : Ω → B)
    (v : Ω → J → Q → ℝ) (u f : B → Q → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (j₂ j : J) (e : ℝ)
    (herror : ∀ i, expectation p (fun ω => l2DistanceSq (v ω i) (u (b ω))) ≤ e) :
    expectation p (fun ω => l2DistanceSq (v ω j)
      (conditionalMean p b (fun ω => v ω j₂) f (b ω))) ≤ 4 * e :=
  (expectation_conditionalMean_fallback p b (fun ω => v ω j₂) f u hp
    (fun ω w => l2DistanceSq (v ω j) w)).trans_le
    (conditionalMean_error_four p b v u hp j₂ j e herror)

omit [Fintype J] in
theorem conditionalMean_l1_le_fallback (p : Ω → ℝ) (b : Ω → B)
    (v : Ω → J → Q → ℝ) (u f : B → Q → ℝ) (hp : IsProb p)
    (j₂ j : J) (e : ℝ)
    (herror : ∀ i, expectation p (fun ω => l2DistanceSq (v ω i) (u (b ω))) ≤ e) :
    expectation p (fun ω => l1Distance (v ω j)
      (conditionalMean p b (fun ω => v ω j₂) f (b ω))) ≤
      2 * Real.sqrt (Fintype.card Q * e) :=
  (expectation_conditionalMean_fallback p b (fun ω => v ω j₂) f u hp.1
    (fun ω w => l1Distance (v ω j) w)).trans_le
    (conditionalMean_l1_le p b v u hp j₂ j e herror)

/-- The finite conditional mixture estimate used in the marginal-selection lemma.
The target is the actual mixture of identical conditional probability vectors. -/
theorem conditional_productMixture_bound (p : Ω → ℝ) (b : Ω → B)
    (v : Ω → J → Q → ℝ) (u : B → Q → ℝ)
    (hp : IsProb p) (hv : ∀ ω j, IsProb (v ω j)) (hu : ∀ t, IsProb (u t))
    (j₂ : J) (e : ℝ)
    (herror : ∀ j, expectation p (fun ω => l2DistanceSq (v ω j) (u (b ω))) ≤ e) :
    l1Distance (productMixture p v)
      (productMixture p (fun ω _ => conditionalMean p b (fun ω => v ω j₂) u (b ω))) ≤
      2 * Fintype.card J * Real.sqrt (Fintype.card Q * e) := by
  let W := conditionalMean p b (fun ω => v ω j₂) u
  have hW (t : B) : IsProb (W t) :=
    conditionalMean_isProb p b (fun ω => v ω j₂) u hp.1 (fun ω => hv ω j₂) hu t
  calc
    l1Distance (productMixture p v) (productMixture p (fun ω _ => W (b ω))) ≤
        ∑ j, expectation p (fun ω => l1Distance (v ω j) (W (b ω))) :=
      l1_productMixture_le_sum p v (fun ω _ => W (b ω)) hp.1 hv (fun ω _ => hW (b ω))
    _ ≤ ∑ _j : J, 2 * Real.sqrt (Fintype.card Q * e) :=
      Finset.sum_le_sum fun j _ => conditionalMean_l1_le p b v u hp j₂ j e herror
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Conditional product-mixture estimate with an independent physical
fallback; its probability property follows separately from `conditionalMean_isProb`. -/
theorem conditional_productMixture_bound_fallback (p : Ω → ℝ) (b : Ω → B)
    (v : Ω → J → Q → ℝ) (u f : B → Q → ℝ)
    (hp : IsProb p) (hv : ∀ ω j, IsProb (v ω j)) (hu : ∀ t, IsProb (u t))
    (j₂ : J) (e : ℝ)
    (herror : ∀ j, expectation p (fun ω => l2DistanceSq (v ω j) (u (b ω))) ≤ e) :
    l1Distance (productMixture p v)
      (productMixture p (fun ω _ => conditionalMean p b (fun ω => v ω j₂) f (b ω))) ≤
      2 * Fintype.card J * Real.sqrt (Fintype.card Q * e) := by
  rw [productMixture_conditionalMean_fallback p b (fun ω => v ω j₂) f u hp.1]
  exact conditional_productMixture_bound p b v u hp hv hu j₂ e herror

end Mixtures

section Empirical

variable {L : Type*} [Fintype L]

/-- Empirical outcome frequency in one actual finite block. -/
def empirical (out : Ω → J × L → Q) (ω : Ω) (j : J) (a : Q) : ℝ :=
  (Fintype.card L : ℝ)⁻¹ * ∑ t : L, if out ω (j, t) = a then 1 else 0

theorem empirical_isProb [Fintype Q] [Nonempty L]
    (out : Ω → J × L → Q) (ω : Ω) (j : J) : IsProb (empirical out ω j) := by
  have hn : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun a => ?_, ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  · simp only [empirical, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hn

/-- Probability that two specified sites have the same measured outcome. -/
def agreement [Fintype Ω] (p : Ω → ℝ) (out : Ω → J × L → Q)
    (s t : J × L) : ℝ :=
  expectation p (fun ω => if out ω s = out ω t then 1 else 0)

omit [Fintype L] in
theorem agreement_nonneg [Fintype Ω] (p : Ω → ℝ) (out : Ω → J × L → Q)
    (hp : ∀ ω, 0 ≤ p ω) (s t : J × L) : 0 ≤ agreement p out s t :=
  expectation_nonneg _ _ hp (fun _ => by split_ifs <;> norm_num)

omit [Fintype L] in
theorem agreement_self [Fintype Ω] (p : Ω → ℝ) (out : Ω → J × L → Q)
    (hp : IsProb p) (s : J × L) : agreement p out s s = 1 := by
  simpa only [agreement, expectation, if_true, mul_one] using hp.2

omit [Fintype L] in
theorem agreement_symm [Fintype Ω] (p : Ω → ℝ) (out : Ω → J × L → Q)
    (s t : J × L) : agreement p out s t = agreement p out t s := by
  simp only [agreement, eq_comm]

/-- The empirical inner product expands into literal same-outcome indicators. -/
theorem empirical_inner [Fintype Q]
    (out : Ω → J × L → Q) (ω : Ω) (j k : J) :
    (∑ a, empirical out ω j a * empirical out ω k a) =
      ((Fintype.card L : ℝ)⁻¹)^2 *
        ∑ t : L, ∑ u : L, if out ω (j, t) = out ω (k, u) then 1 else 0 := by
  have hind (x y : Q) :
      (∑ a : Q, (if x = a then (1 : ℝ) else 0) * (if y = a then 1 else 0)) =
        if x = y then 1 else 0 := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, if_true]
    simp only [eq_comm]
  calc
    (∑ a, empirical out ω j a * empirical out ω k a) =
        ∑ a : Q, ((Fintype.card L : ℝ)⁻¹)^2 *
          ((∑ t : L, if out ω (j, t) = a then 1 else 0) *
            (∑ u : L, if out ω (k, u) = a then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [empirical]
      ring
    _ =
        ((Fintype.card L : ℝ)⁻¹)^2 *
          ∑ a : Q, (∑ t : L, if out ω (j, t) = a then 1 else 0) *
            (∑ u : L, if out ω (k, u) = a then 1 else 0) := by
      rw [Finset.mul_sum]
    _ = _ := by
      congr 1
      simp only [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => hind _ _)

theorem expectation_empirical_inner [Fintype Ω] [Fintype Q]
    (p : Ω → ℝ) (out : Ω → J × L → Q) (j k : J) :
    expectation p (fun ω => ∑ a, empirical out ω j a * empirical out ω k a) =
      ((Fintype.card L : ℝ)⁻¹)^2 *
        ∑ t : L, ∑ u : L, agreement p out (j, t) (k, u) := by
  simp_rw [empirical_inner]
  rw [expectation_const_mul, expectation_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  exact expectation_sum p _

theorem l2DistanceSq_eq_inner [Fintype Q] (v w : Q → ℝ) :
    l2DistanceSq v w = (∑ a, v a * v a) + (∑ a, w a * w a) -
      2 * ∑ a, v a * w a := by
  simp only [l2DistanceSq, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun a _ => by ring)

/-- Exact expected squared empirical-distance expansion. -/
theorem expectation_empirical_l2 [Fintype Ω] [Fintype Q]
    (p : Ω → ℝ) (out : Ω → J × L → Q) (j k : J) :
    expectation p (fun ω => l2DistanceSq (empirical out ω j) (empirical out ω k)) =
      ((Fintype.card L : ℝ)⁻¹)^2 *
        ((∑ t : L, ∑ u : L, agreement p out (j, t) (j, u)) +
         (∑ t : L, ∑ u : L, agreement p out (k, t) (k, u)) -
         2 * ∑ t : L, ∑ u : L, agreement p out (j, t) (k, u)) := by
  simp_rw [l2DistanceSq_eq_inner]
  rw [expectation_sub, expectation_add, expectation_const_mul]
  simp only [expectation_empirical_inner]
  ring

/-- Homogeneity of actual same-outcome pair probabilities controls the
empirical vectors. Repeated sites contribute the explicit term `2 / card L`. -/
theorem empirical_l2_bound [Fintype Ω] [Fintype Q] [Nonempty L]
    (p : Ω → ℝ) (out : Ω → J × L → Q) (hp : IsProb p)
    (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hom : ∀ s t : J × L, s ≠ t → |agreement p out s t - c| ≤ δ)
    (j k : J) (hjk : j ≠ k) :
    expectation p (fun ω => l2DistanceSq (empirical out ω j) (empirical out ω k)) ≤
      2 / Fintype.card L + 4 * δ := by
  let ell : ℝ := Fintype.card L
  have hn : ell ≠ 0 := by
    dsimp only [ell]
    exact_mod_cast (Fintype.card_ne_zero (α := L))
  have hwithin (i : J) :
      (∑ t : L, ∑ u : L, agreement p out (i, t) (i, u)) ≤ ell + ell^2 * (c + δ) := by
    calc
      (∑ t : L, ∑ u : L, agreement p out (i, t) (i, u)) ≤
          ∑ t : L, ∑ u : L, ((if t = u then 1 else 0) + c + δ) := by
        apply Finset.sum_le_sum
        intro t _
        apply Finset.sum_le_sum
        intro u _
        by_cases htu : t = u
        · subst u
          rw [agreement_self p out hp]
          simp only [if_true]
          linarith
        · have hs : (i, t) ≠ (i, u) := by simpa only [ne_eq, Prod.mk.injEq, true_and] using htu
          have hh := (abs_le.mp (hom (i, t) (i, u) hs)).2
          simp only [if_neg htu]
          linarith
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, if_true,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [ell]
        ring
  have hcross : ell^2 * (c - δ) ≤ ∑ t : L, ∑ u : L, agreement p out (j, t) (k, u) := by
    calc
      ell^2 * (c - δ) = ∑ _t : L, ∑ _u : L, (c - δ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [ell]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro t _
        apply Finset.sum_le_sum
        intro u _
        have hs : (j, t) ≠ (k, u) := by
          intro heq
          exact hjk (congrArg Prod.fst heq)
        have hh := (abs_le.mp (hom (j, t) (k, u) hs)).1
        linarith
  rw [expectation_empirical_l2]
  change ell⁻¹^2 * _ ≤ 2 / ell + 4 * δ
  calc
    ell⁻¹^2 * _ ≤ ell⁻¹^2 * (2 * ell + 4 * ell^2 * δ) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith [hwithin j, hwithin k]
    _ = _ := by field_simp

/-- A product of empirical vectors is exactly the law of independently
choosing one uniform site from each block. -/
theorem productLaw_empirical [Fintype J]
    (out : Ω → J × L → Q) (ω : Ω) (x : J → Q) :
    productLaw (empirical out ω) x =
      ((Fintype.card L : ℝ)⁻¹) ^ Fintype.card J *
        ∑ t : J → L, if (fun j => out ω (j, t j)) = x then 1 else 0 := by
  calc
    productLaw (empirical out ω) x =
        ((Fintype.card L : ℝ)⁻¹) ^ Fintype.card J *
          ∏ j : J, ∑ t : L, if out ω (j, t) = x j then 1 else 0 := by
      simp only [productLaw, empirical, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ]
    _ = ((Fintype.card L : ℝ)⁻¹) ^ Fintype.card J *
        ∑ t : J → L, productLaw (fun j u => if out ω (j, u) = x j then 1 else 0) t := by
      rw [sum_productLaw]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      simp only [productLaw, Fintype.prod_boole, funext_iff]

/-- The literal average law obtained by uniformly and independently
choosing one site in every block, then reading its outcome. -/
def selectedLaw [Fintype Ω] [Fintype J]
    (p : Ω → ℝ) (out : Ω → J × L → Q) (x : J → Q) : ℝ :=
  ∑ t : J → L, (Fintype.card (J → L) : ℝ)⁻¹ *
    ∑ ω, p ω * if (fun j => out ω (j, t j)) = x then 1 else 0

theorem productMixture_empirical_eq_selectedLaw [Fintype Ω] [Fintype J]
    (p : Ω → ℝ) (out : Ω → J × L → Q) :
    productMixture p (empirical out) = selectedLaw p out := by
  funext x
  change expectation p (fun ω => productLaw (empirical out ω) x) = selectedLaw p out x
  simp_rw [productLaw_empirical]
  rw [expectation_const_mul, expectation_sum]
  simp only [selectedLaw, Finset.mul_sum, expectation, Fintype.card_fun,
    Nat.cast_pow, inv_pow]

theorem selectedLaw_isProb [Fintype Ω] [Fintype J] [Fintype Q] [Nonempty L]
    (p : Ω → ℝ) (out : Ω → J × L → Q) (hp : IsProb p) :
    IsProb (selectedLaw p out) := by
  rw [← productMixture_empirical_eq_selectedLaw]
  exact productMixture_isProb p (empirical out) hp (fun ω j => empirical_isProb out ω j)

/-- Finite frequency labels are the actual image of the finite experiment.
Only this finite image is equipped with a `Fintype`; real numbers are not. -/
abbrev FrequencyLabel (out : Ω → J × L → Q) (j₁ : J) :=
  Set.range (fun ω => empirical out ω j₁)

def frequencyLabel (out : Ω → J × L → Q) (j₁ : J) (ω : Ω) :
    FrequencyLabel out j₁ := ⟨empirical out ω j₁, ⟨ω, rfl⟩⟩

def frequencyConditionalMean [Fintype Ω] (p : Ω → ℝ)
    (out : Ω → J × L → Q) (j₁ j₂ : J) (t : FrequencyLabel out j₁) : Q → ℝ :=
  conditionalMean p (frequencyLabel out j₁) (fun ω => empirical out ω j₂)
    (fun s => s.val) t

theorem frequencyConditionalMean_isProb [Fintype Ω] [Fintype Q] [Nonempty L]
    (p : Ω → ℝ) (out : Ω → J × L → Q) (hp : ∀ ω, 0 ≤ p ω)
    (j₁ j₂ : J) (t : FrequencyLabel out j₁) :
    IsProb (frequencyConditionalMean p out j₁ j₂ t) := by
  apply conditionalMean_isProb _ _ _ _ hp (fun ω => empirical_isProb out ω j₂)
  intro s
  obtain ⟨ω, hω⟩ := s.property
  exact hω ▸ empirical_isProb out ω j₁

/-- The empirical conditional-mixture estimate for any faithful finite
frequency code supplied by the quantum conditioning construction. -/
theorem empirical_bound_with_labels [Fintype Ω] [Fintype J] [Fintype Q]
    [Fintype B] [Nonempty L]
    (p : Ω → ℝ) (out : Ω → J × L → Q) (hp : IsProb p)
    (b : Ω → B) (u : B → Q → ℝ) (hu : ∀ t, IsProb (u t))
    (j₁ j₂ : J) (hlabel : ∀ ω, u (b ω) = empirical out ω j₁)
    (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hom : ∀ s t : J × L, s ≠ t → |agreement p out s t - c| ≤ δ) :
    l1Distance (selectedLaw p out)
      (productMixture p (fun ω _ => conditionalMean p b (fun ω => empirical out ω j₂) u (b ω))) ≤
      2 * Fintype.card J *
        Real.sqrt (Fintype.card Q * (2 / Fintype.card L + 4 * δ)) := by
  rw [← productMixture_empirical_eq_selectedLaw]
  apply conditional_productMixture_bound p b (empirical out) u hp
    (fun ω j => empirical_isProb out ω j) hu j₂
  intro j
  simp_rw [hlabel]
  by_cases hj : j = j₁
  · subst j
    simp only [l2DistanceSq, sub_self, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, expectation, mul_zero]
    positivity
  · exact empirical_l2_bound p out hp c δ hc hδ hom j j₁ hj

/-- The same empirical estimate with independent fallback probabilities,
allowing a genuine quantum default state on zero-mass fibers. -/
theorem empirical_bound_with_labels_fallback [Fintype Ω] [Fintype J] [Fintype Q]
    [Fintype B] [Nonempty L]
    (p : Ω → ℝ) (out : Ω → J × L → Q) (hp : IsProb p)
    (b : Ω → B) (u f : B → Q → ℝ) (hu : ∀ t, IsProb (u t))
    (j₁ j₂ : J) (hlabel : ∀ ω, u (b ω) = empirical out ω j₁)
    (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hom : ∀ s t : J × L, s ≠ t → |agreement p out s t - c| ≤ δ) :
    l1Distance (selectedLaw p out)
      (productMixture p (fun ω _ => conditionalMean p b (fun ω => empirical out ω j₂) f (b ω))) ≤
      2 * Fintype.card J *
        Real.sqrt (Fintype.card Q * (2 / Fintype.card L + 4 * δ)) := by
  rw [productMixture_conditionalMean_fallback p b (fun ω => empirical out ω j₂) f u hp.1]
  exact empirical_bound_with_labels p out hp b u hu j₁ j₂ hlabel c δ hc hδ hom

/-- The exact same bound with the mixture indexed by actual frequency
fibers and their actual probabilities, rather than by the original samples. -/
theorem empirical_bound_fiberMixture [Fintype Ω] [Fintype J] [Fintype Q]
    [Fintype B] [Nonempty L]
    (p : Ω → ℝ) (out : Ω → J × L → Q) (hp : IsProb p)
    (b : Ω → B) (u f : B → Q → ℝ) (hu : ∀ t, IsProb (u t))
    (j₁ j₂ : J) (hlabel : ∀ ω, u (b ω) = empirical out ω j₁)
    (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hom : ∀ s t : J × L, s ≠ t → |agreement p out s t - c| ≤ δ) :
    l1Distance (selectedLaw p out)
      (productMixture (fiberMass p b)
        (fun t (_ : J) => conditionalMean p b (fun ω => empirical out ω j₂) f t)) ≤
      2 * Fintype.card J *
        Real.sqrt (Fintype.card Q * (2 / Fintype.card L + 4 * δ)) := by
  rw [← productMixture_fiber p b (conditionalMean p b (fun ω => empirical out ω j₂) f)]
  exact empirical_bound_with_labels_fallback p out hp b u f hu j₁ j₂ hlabel c δ hc hδ hom

/-- Complete classical empirical/conditional-mixture estimate using the
actual finite frequency image, with no supplied conditional-error premise. -/
theorem empirical_conditionalMixture_bound [Fintype Ω] [Fintype J] [Fintype Q]
    [Nonempty L]
    (p : Ω → ℝ) (out : Ω → J × L → Q) (hp : IsProb p)
    (j₁ j₂ : J) (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hom : ∀ s t : J × L, s ≠ t → |agreement p out s t - c| ≤ δ) :
    l1Distance (selectedLaw p out)
      (productMixture p (fun ω _ => frequencyConditionalMean p out j₁ j₂
        (frequencyLabel out j₁ ω))) ≤
      2 * Fintype.card J *
        Real.sqrt (Fintype.card Q * (2 / Fintype.card L + 4 * δ)) := by
  let : Fintype (FrequencyLabel out j₁) :=
    (Set.finite_range (fun ω => empirical out ω j₁)).fintype
  apply empirical_bound_with_labels p out hp (frequencyLabel out j₁)
    (fun t => t.val) _ j₁ j₂ (fun _ => rfl) c δ hc hδ hom
  intro t
  obtain ⟨ω, hω⟩ := t.property
  exact hω ▸ empirical_isProb out ω j₁

/-- Concrete finite-image version with an independent physical fallback. -/
theorem empirical_conditionalMixture_bound_fallback [Fintype Ω] [Fintype J] [Fintype Q]
    [Nonempty L]
    (p : Ω → ℝ) (out : Ω → J × L → Q) (hp : IsProb p)
    (j₁ j₂ : J) (f : FrequencyLabel out j₁ → Q → ℝ)
    (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hom : ∀ s t : J × L, s ≠ t → |agreement p out s t - c| ≤ δ) :
    l1Distance (selectedLaw p out)
      (productMixture p (fun ω (_ : J) =>
        conditionalMean p (frequencyLabel out j₁) (fun ω => empirical out ω j₂) f
          (frequencyLabel out j₁ ω))) ≤
      2 * Fintype.card J *
        Real.sqrt (Fintype.card Q * (2 / Fintype.card L + 4 * δ)) := by
  rw [productMixture_conditionalMean_fallback p (frequencyLabel out j₁)
    (fun ω => empirical out ω j₂) f (fun t => t.val) hp.1]
  exact empirical_conditionalMixture_bound p out hp j₁ j₂ c δ hc hδ hom

end Empirical

end Extensions.RepetitionClassical
