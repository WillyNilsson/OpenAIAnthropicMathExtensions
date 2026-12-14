import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A finite comparison of binary experiments, on a common ordered grid of
posteriors. The laws may put zero mass at different grid points.
-/

open Finset
open scoped Classical
noncomputable section
namespace Extensions.ObservationComparison

variable {ι : Type} [Fintype ι] [LinearOrder ι]

def upper (p : ι → ℝ) (i : ι) : ℝ := ∑ j : ι with i ≤ j, p j

def strict (p : ι → ℝ) (i : ι) : ℝ := ∑ j : ι with i < j, p j

def joint (p q : ι → ℝ) (i j : ι) : ℝ :=
  (min (upper p i) (upper q j) - min (strict p i) (upper q j)) -
  (min (upper p i) (strict q j) - min (strict p i) (strict q j))

omit [Fintype ι] in
private lemma telescoping (p : ι → ℝ) (f : ℝ → ℝ) (s : Finset ι) :
    (∑ i ∈ s, (f (∑ j ∈ s with i ≤ j, p j) - f (∑ j ∈ s with i < j, p j))) =
    f (∑ j ∈ s, p j) - f 0 := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => lt_irrefl a (ha a h)
    have h₁ : (insert a s).filter (a ≤ ·) = insert a s := by
      apply filter_true_of_mem
      intro i hi
      rcases mem_insert.mp hi with rfl|hs
      · exact le_rfl
      · exact (ha i hs).le
    have h₂ : (insert a s).filter (a < ·) = s := by
      rw [filter_insert, if_neg (lt_irrefl a), filter_true_of_mem ha]
    rw [sum_insert hn, h₁, h₂]
    have he : (∑ i ∈ s, (f (∑ j ∈ insert a s with i ≤ j, p j) -
        f (∑ j ∈ insert a s with i < j, p j))) =
        f (∑ j ∈ s, p j) - f 0 := by
      refine Eq.trans ?_ ih
      apply sum_congr rfl
      intro i hi
      rw [filter_insert, if_neg (not_le.mpr (ha i hi)),
          filter_insert, if_neg (not_lt.mpr (ha i hi).le)]
    rw [he]
    ring

private lemma all_tel (p : ι → ℝ) (f : ℝ → ℝ) :
    (∑ i, (f (upper p i) - f (strict p i))) = f (∑ i, p i) - f 0 :=
  telescoping p f univ

private lemma above_tel (p : ι → ℝ) (f : ℝ → ℝ) (k : ι) :
    (∑ i : ι with k ≤ i, (f (upper p i) - f (strict p i))) = f (upper p k) - f 0 := by
  have ht := telescoping p f (univ.filter (k ≤ ·))
  refine Eq.trans ?_ ht
  apply sum_congr rfl
  intro i hi
  have hk := (mem_filter.mp hi).2
  have h₁ : (univ.filter (k ≤ ·)).filter (i ≤ ·) = univ.filter (i ≤ ·) := by
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp hk.trans
  have h₂ : (univ.filter (k ≤ ·)).filter (i < ·) = univ.filter (i < ·) := by
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp (fun h => hk.trans h.le)
  rw [h₁,h₂]
  rfl

private lemma bounds {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (i : ι) :
    0 ≤ strict p i ∧ strict p i ≤ upper p i ∧ upper p i ≤ ∑ j, p j := by
  exact ⟨sum_nonneg fun j _ => hp j,
    sum_le_sum_of_subset_of_nonneg (show univ.filter (i < ·) ⊆ univ.filter (i ≤ ·) from
        fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.le⟩)
      (fun j _ _ => hp j),
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hp j)⟩

private lemma upper_diff (p : ι → ℝ) (i : ι) : upper p i - strict p i = p i := by
  have he : univ.filter (i ≤ ·) = insert i (univ.filter (i < ·)) := by
    ext j
    simp [le_iff_eq_or_lt,eq_comm]
  unfold upper strict
  rw [he, sum_insert (by simp)]
  ring

theorem joint_nonneg {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (i j : ι) : 0 ≤ joint p q i j := by
  have ha := (bounds hp i).2.1
  have hb := (bounds hq j).2.1
  unfold joint
  simp only [min_def]
  split_ifs <;> linarith

theorem joint_flip (p q : ι → ℝ) (i j : ι) : joint p q i j = joint q p j i := by
  unfold joint
  rw [min_comm (upper p i) (upper q j),min_comm (strict p i) (upper q j),
      min_comm (upper p i) (strict q j),min_comm (strict p i) (strict q j)]
  ring

theorem row_sum {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (he : ∑ i, p i = ∑ j, q j) (i : ι) : ∑ j, joint p q i j = p i := by
  have h := all_tel q (fun t => min (upper p i) t - min (strict p i) t)
  change (∑ j, joint p q i j) = _ at h
  have ⟨a,b,c⟩ := bounds hp i
  rw [h, ← he, min_eq_left c, min_eq_left (b.trans c), min_eq_right (a.trans b),
      min_eq_right a, sub_self, sub_zero, upper_diff]

theorem quadrant {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (k l : ι) :
    (∑ i : ι with k ≤ i, ∑ j : ι with l ≤ j, joint p q i j) =
       min (upper p k) (upper q l) := by
  have ha (i : ι) : (∑ j : ι with l ≤ j, joint p q i j) =
        min (upper p i) (upper q l) - min (strict p i) (upper q l) := by
    have h := above_tel q (fun t => min (upper p i) t - min (strict p i) t) l
    have ⟨a,b,_⟩ := bounds hp i
    change (∑ j : ι with l ≤ j, joint p q i j) = _ at h
    rw [h, min_eq_right (a.trans b), min_eq_right a, sub_self, sub_zero]
  simp_rw [ha]
  have h := above_tel p (fun t => min t (upper q l)) k
  have ⟨a,b,_⟩ := bounds hq l
  rw [h, min_eq_left (a.trans b), sub_zero]


def point (d : ι → ℝ) (i : ι) : ℝ := ∑ k : ι with k ≤ i, d k

def transport (d : ι → ℝ) (w : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * |point d i - point d j|

private lemma point_mono {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) : Monotone (point d) := by
  intro i j hij
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans hij⟩
  · exact fun k _ _ => hd k

private lemma abs_min (x y : ℝ) : |x-y| = x+y-2*min x y := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private lemma point_min {d : ι → ℝ} (hd : ∀ k, 0 ≤ d k) (i j : ι) :
    min (point d i) (point d j) = ∑ k : ι with k ≤ i ∧ k ≤ j, d k := by
  rw [← (point_mono hd).map_min]
  simp only [point,le_min_iff]

private lemma tail_mean (d p : ι → ℝ) :
    (∑ i, p i * point d i) = ∑ k, d k * upper p k := by
  simp only [point,upper,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp only [mul_comm]

private lemma min_mean {d : ι → ℝ} (hd : ∀ k, 0 ≤ d k) (w : ι → ι → ℝ) :
    (∑ i, ∑ j, w i j * min (point d i) (point d j)) =
    ∑ k, d k * (∑ i : ι with k ≤ i, ∑ j : ι with k ≤ j, w i j) := by
  simp only [point_min hd,sum_filter,mul_sum,mul_ite,mul_zero]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  by_cases h : k ≤ i
  · simp [h,mul_comm]
  · simp [h]

private lemma transport_sum {d : ι → ℝ} (hd : ∀ k, 0 ≤ d k) (w : ι → ι → ℝ)
    {p q : ι → ℝ} (hr : ∀ i, ∑ j, w i j = p i)
    (hc : ∀ j, ∑ i, w i j = q j) :
    transport d w = ∑ k, d k * (upper p k + upper q k -
         2 * (∑ i : ι with k ≤ i, ∑ j : ι with k ≤ j, w i j)) := by
  have ha : (∑ i, ∑ j, w i j * point d i) = ∑ k, d k * upper p k := by
    simp_rw [← sum_mul,hr,tail_mean]
  have hb : (∑ i, ∑ j, w i j * point d j) = ∑ k, d k * upper q k := by
    rw [sum_comm]
    simp_rw [← sum_mul,hc,tail_mean]
  unfold transport
  simp_rw [abs_min,mul_sub,mul_add,← mul_assoc, mul_comm (w _ _) 2, mul_assoc (2 : ℝ)]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [ha,hb,min_mean hd]
  simp only [mul_comm,mul_left_comm,mul_assoc,mul_sum,sum_mul]

theorem joint_cost {d p q : ι → ℝ} (hd : ∀ k, 0 ≤ d k)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (he : ∑ i, p i = ∑ j, q j) :
    transport d (joint p q) = ∑ k, d k * |upper p k - upper q k| := by
  have hc : ∀ j, ∑ i, joint p q i j = q j := by
    intro j
    simp_rw [joint_flip p q]
    exact row_sum hq he.symm j
  rw [transport_sum hd _ (row_sum hp he) hc]
  simp_rw [quadrant hp hq, abs_min]

private lemma prod_cost {d p q : ι → ℝ} (hd : ∀ k, 0 ≤ d k)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) :
    transport d (fun i j => p i * q j) =
      ∑ k, d k * (upper p k + upper q k - 2 * (upper p k * upper q k)) := by
  rw [transport_sum hd _ (p := p) (q := q)
    (fun i => by rw [← mul_sum,hq,mul_one])
    (fun j => by rw [← sum_mul,hp,one_mul])]
  simp_rw [← mul_sum,← sum_mul]
  rfl


def payoff (d p : ι → ℝ) (i : ι) : ℝ := ∑ j, p j * |point d i - point d j|

private lemma prod_change {d p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) {ε : ℝ}
    (h : ∀ i, payoff d q i - payoff d p i ≤ ε) :
    transport d (fun i j => p i * q j) - transport d (fun i j => p i * p j) ≤ ε := by
  calc
    _ = ∑ i, p i * (payoff d q i - payoff d p i) := by
          simp only [transport,payoff,mul_sub,sum_sub_distrib,mul_sum,mul_assoc]
    _ ≤ ∑ i, p i * ε :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)
    _ = ε := by rw [← sum_mul,ht,one_mul]

theorem squared_cost {d p q : ι → ℝ} (hd : ∀ k, 0 ≤ d k) (ht : ∑ k, d k ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (ha : ∑ i, p i = 1) (hb : ∑ j, q j = 1)
    {ε : ℝ} (h : ∀ i, |payoff d p i - payoff d q i| ≤ ε) :
    transport d (joint p q) ^ 2 ≤ ε := by
  have he := prod_change hp ha (fun i => (abs_sub_le_iff.mp (h i)).2)
  have hf := prod_change hq hb (fun i => (abs_sub_le_iff.mp (h i)).1)
  have hg : (∑ k, d k * (upper p k - upper q k)^2) ≤ ε := by
    have hh := add_le_add he hf
    rw [prod_cost hd ha hb,prod_cost hd ha ha,prod_cost hd hb ha,
      prod_cost hd hb hb] at hh
    simp only [← sum_sub_distrib,← sum_add_distrib] at hh
    have hh' : 2 * (∑ k, d k * (upper p k - upper q k)^2) ≤ ε + ε := by
      rw [mul_sum]
      apply le_trans _ hh
      apply sum_le_sum
      intro k _
      exact le_of_eq (by ring)
    linarith
  rw [joint_cost hd hp hq (ha.trans hb.symm)]
  calc
    _ ≤ (∑ k, d k) * (∑ k, d k * (upper p k - upper q k)^2) := by
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun i _ => hd i
      · exact fun i _ => mul_nonneg (hd i) (sq_nonneg _)
      · intro i _
        rw [mul_pow,sq_abs]
        exact le_of_eq (by ring)
    _ ≤ 1 * (∑ k, d k * (upper p k - upper q k)^2) :=
      mul_le_mul_of_nonneg_right ht (sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _))
    _ ≤ ε := by rwa [one_mul]


def density (d : ι → ℝ) (b : Bool) (i : ι) : ℝ :=
  if b then 2 * point d i else 2 * (1 - point d i)

def experiment (d p : ι → ℝ) (b : Bool) (i : ι) : ℝ :=
  p i * density d b i

def risk (d p : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ i, min (u * experiment d p true i) ((1-u) * experiment d p false i)

def loss (d p : ι → ℝ) (u : ℝ) (test : ι → ℝ) : ℝ :=
  ∑ i, ((1 - test i) * (u * experiment d p true i) +
    test i * ((1-u) * experiment d p false i))

theorem risk_optimum (d p : ι → ℝ) (u : ℝ) :
    (∃ test, (∀ i, test i ∈ Set.Icc (0 : ℝ) 1) ∧ loss d p u test = risk d p u) ∧
    ∀ test, (∀ i, test i ∈ Set.Icc (0 : ℝ) 1) → risk d p u ≤ loss d p u test := by
  let a := fun i => u * experiment d p true i
  let b := fun i => (1-u) * experiment d p false i
  constructor
  · refine ⟨fun i => if a i ≤ b i then 0 else 1, ?_, ?_⟩
    · intro i
      by_cases hj : a i ≤ b i <;> simp [hj]
    · unfold loss risk
      apply sum_congr rfl
      intro i _
      by_cases h : a i ≤ b i
      · simp only [if_pos h,sub_zero,one_mul,zero_mul,add_zero]
        exact (min_eq_left h).symm
      · simp only [if_neg h,sub_self,zero_mul,one_mul,zero_add]
        exact (min_eq_right (not_le.mp h).le).symm
  · intro test ht
    apply sum_le_sum
    intro i _
    change min (a i) (b i) ≤ (1-test i) * a i + test i * b i
    have hh := add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left (a i) (b i)) (sub_nonneg.mpr (ht i).2))
      (mul_le_mul_of_nonneg_left (min_le_right (a i) (b i)) (ht i).1)
    linarith

theorem experiment_laws {d p : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (ht : ∑ i, d i ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = 1) (hm : ∑ i, p i * point d i = 1/2)
    (b : Bool) : (∀ i, 0 ≤ experiment d p b i) ∧ ∑ i, experiment d p b i = 1 := by
  constructor
  · intro i
    have h₁ : 0 ≤ point d i := sum_nonneg fun k _ => hd k
    have h₂ : point d i ≤ 1 := le_trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hd j)) ht
    apply mul_nonneg (hp i)
    cases b
    · exact mul_nonneg (by norm_num) (sub_nonneg.mpr h₂)
    · exact mul_nonneg (by norm_num) h₁
  · cases b <;> simp only [experiment,density,Bool.false_eq_true,if_false,if_true,
        mul_left_comm (p _) 2, mul_sub,mul_one,sum_sub_distrib,← mul_sum,← sum_mul,ha,hm] <;> norm_num

private lemma risk_atom (t u w : ℝ) (hw : 0 ≤ w) :
    min ((1-t)*(w*(2*u))) ((1-(1-t))*(w*(2*(1-u)))) =
    (1-2*t)*(w*u)+t*w-w*|t-u| := by
  rcases le_total u t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_left (by nlinarith [mul_nonneg hw (sub_nonneg.mpr h)])]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_right (by nlinarith [mul_nonneg hw (sub_nonneg.mpr h)])]
    ring

theorem risk_formula {d p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ha : ∑ i, p i = 1)
    (hm : ∑ i, p i * point d i = 1/2) (i : ι) :
    risk d p (1 - point d i) = 1/2 - payoff d p i := by
  unfold risk payoff
  have he (j : ι) := risk_atom (point d i) (point d j) (p j) (hp j)
  simp only [experiment,density,Bool.false_eq_true,if_false,if_true,he,
    sum_sub_distrib,sum_add_distrib,← mul_sum,hm,ha]
  ring


def channel (p q : ι → ℝ) (i j : ι) : ℝ :=
  if p i = 0 then q j else joint p q i j / p i

def tvError (d p q : ι → ℝ) (b : Bool) : ℝ :=
  (∑ j, |(∑ i, experiment d p b i * channel p q i j) - experiment d q b j|) / 2

theorem stochastic {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (ha : ∑ i, p i = 1) (hb : ∑ j, q j = 1) (i : ι) :
    (∀ j, 0 ≤ channel p q i j) ∧ ∑ j, channel p q i j = 1 := by
  by_cases h : p i = 0
  · simp only [channel,if_pos h]
    exact ⟨hq,hb⟩
  · simp only [channel,if_neg h]
    exact ⟨fun j => div_nonneg (joint_nonneg hp hq i j) (hp i),
      by simp_rw [div_eq_mul_inv]; rw [← sum_mul,row_sum hp (ha.trans hb.symm),mul_inv_cancel₀ h]⟩

private lemma joint_channel {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (he : ∑ i, p i = ∑ j, q j) (i j : ι) : p i * channel p q i j = joint p q i j := by
  unfold channel
  by_cases h : p i = 0
  · have h₀ := (sum_eq_zero_iff_of_nonneg
      (s := univ) (f := joint p q i) (fun k _ => joint_nonneg hp hq i k)).mp
      ((row_sum hp he i).trans h)
    rw [h,zero_mul,h₀ j (mem_univ _)]
  · rw [if_neg h,mul_div_cancel₀ _ h]

theorem simulation_error (d : ι → ℝ) {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (he : ∑ i, p i = ∑ j, q j) (b : Bool) :
    tvError d p q b ≤ transport d (joint p q) := by
  have hc : ∀ j, ∑ i, joint p q i j = q j := by
    intro j
    simp_rw [joint_flip p q]
    exact row_sum hq he.symm j
  have hu (i j : ι) :
      experiment d p b i * channel p q i j = joint p q i j * density d b i := by
    rw [experiment,mul_right_comm,joint_channel hp hq he]
  have hv (i j : ι) : |density d b i - density d b j| =
       |point d i - point d j| * 2 := by
    cases b
    · have h : density d false i - density d false j =
          (point d j - point d i)*2 := by simp [density]; ring
      rw [h,abs_mul,abs_sub_comm,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · have h : density d true i - density d true j =
          (point d i - point d j)*2 := by simp [density]; ring
      rw [h,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  unfold tvError transport
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  conv_rhs => rw [sum_comm]
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  simp_rw [hu]
  rw [experiment,← hc j,sum_mul,← sum_sub_distrib,sum_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul,abs_of_nonneg (joint_nonneg hp hq i j),hv,mul_assoc]


/-- Binary experiments with posterior grid positions given by cumulative
    increments d and mixture weights p,q. Both conditional laws are normalized
    by experiment_laws. A single stochastic channel, independent of the bit,
    works in each direction. Only the risks at the complementary grid points
    are needed. Swapping the direction uses the same quantile coupling. -/
theorem binary_simulation {d p q : ι → ℝ} (hd : ∀ k, 0 ≤ d k) (ht : ∑ k, d k ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (ha : ∑ i, p i = 1) (hb : ∑ i, q i = 1)
    (hm : ∑ i, p i * point d i = 1/2) (hn : ∑ i, q i * point d i = 1/2)
    {ε : ℝ} (h : ∀ i, |risk d p (1 - point d i) - risk d q (1 - point d i)| ≤ ε) :
    (∀ i, (∀ j, 0 ≤ channel p q i j) ∧ ∑ j, channel p q i j = 1) ∧
    (∀ i, (∀ j, 0 ≤ channel q p i j) ∧ ∑ j, channel q p i j = 1) ∧
    (∀ b, tvError d p q b ^ 2 ≤ ε ∧ tvError d q p b ^ 2 ≤ ε) := by
  refine ⟨stochastic hp hq ha hb,stochastic hq hp hb ha,?_⟩
  have hr (i : ι) : |payoff d p i - payoff d q i| ≤ ε := by
    have hh := h i
    rw [risk_formula hp ha hm,risk_formula hq hb hn,
       sub_sub_sub_cancel_left,abs_sub_comm] at hh
    exact hh
  intro b
  constructor
  · exact le_trans (pow_le_pow_left₀ (by unfold tvError; positivity)
        (simulation_error d hp hq (ha.trans hb.symm) b) 2)
        (squared_cost hd ht hp hq ha hb hr)
  · exact le_trans (pow_le_pow_left₀ (by unfold tvError; positivity)
        (simulation_error d hq hp (hb.trans ha.symm) b) 2)
        (squared_cost hd ht hq hp hb ha (fun i => by rw [abs_sub_comm]; exact hr i))

end Extensions.ObservationComparison

#print axioms Extensions.ObservationComparison.joint_nonneg
#print axioms Extensions.ObservationComparison.joint_flip
#print axioms Extensions.ObservationComparison.row_sum
#print axioms Extensions.ObservationComparison.quadrant
#print axioms Extensions.ObservationComparison.joint_cost
#print axioms Extensions.ObservationComparison.squared_cost
#print axioms Extensions.ObservationComparison.risk_optimum
#print axioms Extensions.ObservationComparison.experiment_laws
#print axioms Extensions.ObservationComparison.risk_formula
#print axioms Extensions.ObservationComparison.stochastic
#print axioms Extensions.ObservationComparison.simulation_error
#print axioms Extensions.ObservationComparison.binary_simulation
