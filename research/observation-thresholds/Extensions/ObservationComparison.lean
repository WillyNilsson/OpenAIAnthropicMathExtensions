import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A finite comparison of binary experiments, on a common ordered grid of
posteriors. The laws may put zero mass at different grid points.
The transcript argument treats product terminal maps in the Bell-phase problem.
The label section proves exact blindness of finite assignments through a
prescribed order. A contraction proof then treats the isolating box for the
separate construction with real labels.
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

section Transcript
open scoped ComplexConjugate

variable {α τ : Type} [Fintype α] [DecidableEq α]

/-- Unnormalized characters. The columns have squared norm equal to the
    full terminal dimension. Includes cyclic phases and bit strings. -/
def orthogonalPhases (P : α → α → ℂ) : Prop :=
  ∀ i j, (∑ x, P x i * conj (P x j)) =
    if i = j then (Fintype.card α : ℂ) else 0

def amplitude (A B : α → α → ℂ) (i : α) : ℂ :=
  ∑ j, A j i * B j i

def dummy (A B : α → α → ℂ) : ℝ :=
  (∑ i, (∑ j, ‖A j i‖ ^ 2) * (∑ j, ‖B j i‖ ^ 2)) / (Fintype.card α : ℝ)

def fidelityTerm (P A B : α → α → ℂ) (x : α) : ℝ :=
  ‖∑ i, P x i * amplitude A B i‖ ^ 2 / (Fintype.card α : ℝ) ^ 2

theorem phase_parseval {P : α → α → ℂ} (h : orthogonalPhases P) (w : α → ℂ) :
    (∑ x, ‖∑ i, P x i * w i‖^2) = (Fintype.card α : ℝ) * ∑ i, ‖w i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.sq_norm,
    ← Complex.mul_conj,map_sum,map_mul]
  have e (x : α) : (∑ i, P x i * w i) * (∑ j, conj (P x j) * conj (w j)) =
      ∑ i, ∑ j, P x i * conj (P x j) * (w i * conj (w j)) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [← sum_mul]
  have hi (j : α) := h i j
  simp_rw [hi]
  simp [ite_mul]

omit [DecidableEq α] in
theorem amplitude_bound (A B : α → α → ℂ) (i : α) :
    ‖amplitude A B i‖^2 ≤ (∑ j, ‖A j i‖^2) * (∑ j, ‖B j i‖^2) := by
  unfold amplitude
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  simp_rw [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem phase_transcript_bound [Nonempty α]
    {P : α → α → ℂ} (h : orthogonalPhases P) (A B : α → α → ℂ) :
    (∑ x, fidelityTerm P A B x) ≤ dummy A B := by
  have hd : (0 : ℝ) < Fintype.card α := by positivity
  unfold fidelityTerm dummy
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,phase_parseval h]
  calc
    _ = (∑ i, ‖amplitude A B i‖ ^ 2) * (Fintype.card α : ℝ)⁻¹ := by
      rw [mul_comm (Fintype.card α : ℝ), pow_two, mul_inv, ← mul_assoc,
        mul_assoc _ (Fintype.card α : ℝ) _, mul_inv_cancel₀ hd.ne',mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sum_le_sum fun i _ => amplitude_bound _ _ _) (inv_nonneg.mpr hd.le)

private lemma completion [Nonempty α] {w : ℝ} {f : α → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i ≤ w) :
    ∃ g : α → ℝ, (∀ i, 0 ≤ g i) ∧ (∑ i, g i = 1) ∧ ∀ i, f i ≤ w * g i := by
  let a := Classical.arbitrary α
  have hw : 0 ≤ w := le_trans (sum_nonneg fun i _ => hf i) hs
  rcases hw.eq_or_lt with hz|hp
  · have h0 := (sum_eq_zero_iff_of_nonneg (s := univ) (f := f) fun i _ => hf i).mp
      (le_antisymm (hs.trans_eq hz.symm) (sum_nonneg fun i _ => hf i))
    refine ⟨fun i => if a=i then 1 else 0, ?_, ?_, ?_⟩
    · intro i
      by_cases h : a=i <;> simp [h]
    · simp
    · intro i
      rw [h0 i (mem_univ i),← hz,zero_mul]
  let r := w - ∑ i, f i
  have hr : 0 ≤ r := sub_nonneg.mpr hs
  refine ⟨fun i => (f i + if a=i then r else 0) / w,?_,?_,?_⟩
  · intro i
    exact div_nonneg (add_nonneg (hf i) (by split <;> first | exact hr | exact le_rfl)) hp.le
  · simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
    unfold r
    rw [add_sub_cancel, mul_inv_cancel₀ hp.ne']
  · intro i
    rw [mul_div_cancel₀ _ hp.ne']
    exact le_add_of_nonneg_right (by split <;> first | exact hr | exact le_rfl)

/-- A finite list of product Kraus branches on the two terminals, and arbitrary
    nonnegative prior-weighted record responses r(t,x). The constructed guesses
    depend on the terminal maps and phase table alone. The weighted fidelity
    bound holds for every record, even on zero-mass transcripts. -/
theorem phase_guess [Nonempty α] [Fintype τ] {P : α → α → ℂ}
    (h : orthogonalPhases P) (A B : τ → α → α → ℂ) :
    ∃ g : τ → α → ℝ,
      (∀ t, (∀ x, 0 ≤ g t x) ∧ ∑ x, g t x = 1) ∧
      ∀ r : τ → α → ℝ, (∀ t x, 0 ≤ r t x) →
        (∑ t, ∑ x, r t x * fidelityTerm P (A t) (B t) x) ≤
          ∑ t, ∑ x, r t x * dummy (A t) (B t) * g t x := by
  have ex (t : τ) := completion
    (f := fidelityTerm P (A t) (B t)) (fun x => by unfold fidelityTerm; positivity)
    (phase_transcript_bound h (A t) (B t))
  let g := fun t => Classical.choose (ex t)
  have hg (t : τ) := Classical.choose_spec (ex t)
  refine ⟨g, fun t => ⟨(hg t).1,(hg t).2.1⟩, ?_⟩
  intro r hr
  apply sum_le_sum
  intro t _
  apply sum_le_sum
  intro x _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hg t).2.2 x) (hr t x)

end Transcript

section Label

/-- At coordinate j, choose one of R^(j+2) ordinary copies, or a single
    negative copy of mass R. The labels are actual finite assignments. -/
abbrev Tag (R k : ℕ) := (j : Fin (k-1)) → Option (Fin (R^(j.val+2)))

def tagSign {R k : ℕ} (a : Tag R k) : ℝ :=
  ∏ j, if a j = none then (-1 : ℝ) else 1

def tagWeight {R k : ℕ} (a : Tag R k) : ℝ :=
  ∏ j, if a j = none then (R : ℝ) else 1

def tagTotal (R k : ℕ) : ℝ :=
  ∏ j : Fin (k-1), ((R : ℝ)^(j.val+2) + R)

def tagProb {R k : ℕ} (a : Tag R k) : ℝ := tagWeight a / tagTotal R k

theorem tag_sign {R k : ℕ} (a : Tag R k) : |tagSign a| = 1 := by
  unfold tagSign
  have hs : (∏ j, if a j = none then (-1 : ℝ) else 1)^2 = 1 := by
    rw [← prod_pow]
    exact prod_eq_one fun j _ => by by_cases h : a j = none <;> simp [h]
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rwa [sq_abs,one_pow])

private lemma total_pos {R k : ℕ} (hR : 1 < R) : 0 < tagTotal R k := by
  have hh : 0 < R := by omega
  unfold tagTotal
  exact prod_pos fun _ _ => by positivity

theorem tag_distribution {R k : ℕ} (hR : 1 < R) :
    (∀ a : Tag R k, 0 < tagProb a) ∧ (∑ a : Tag R k, tagProb a) = 1 := by
  have ht := total_pos (k:=k) hR
  constructor
  · intro a
    refine div_pos (prod_pos fun i _ => ?_) ht
    have hh : 0 < R := by omega
    split <;> positivity
  · have hw : (∑ a : Tag R k, tagWeight a) = tagTotal R k := by
      let f := fun (j : Fin (k-1)) (v : Option (Fin (R^(j.val+2)))) =>
        if v = none then (R : ℝ) else 1
      refine Eq.trans (Fintype.prod_sum f).symm ?_
      apply prod_congr rfl
      intro i _
      simp [Fintype.sum_option,f,add_comm]
    simp only [tagProb,div_eq_mul_inv,← sum_mul,hw,mul_inv_cancel₀ ht.ne']

theorem signed_moments (R k n : ℕ) :
    (∑ a : Tag R k, tagSign a * tagProb a ^ n) =
    (∏ j : Fin (k-1), ((R : ℝ) ^ (j.val+2) - (R : ℝ)^n)) / tagTotal R k ^ n := by
  have hw : (∑ a : Tag R k, tagSign a * tagWeight a ^ n) =
      ∏ j : Fin (k-1), ((R : ℝ) ^ (j.val+2) - (R : ℝ)^n) := by
    let f := fun (j : Fin (k-1)) (v : Option (Fin (R^(j.val+2)))) =>
      (if v = none then (-1 : ℝ) else 1) * (if v = none then (R : ℝ) else 1)^n
    unfold tagSign tagWeight
    simp_rw [← prod_pow,← prod_mul_distrib]
    refine Eq.trans (Fintype.prod_sum f).symm ?_
    apply prod_congr rfl
    intro i _
    simp [Fintype.sum_option,f,sub_eq_neg_add]
  simp only [tagProb,div_pow]
  simp only [div_eq_mul_inv,← mul_assoc,← sum_mul,hw]

theorem vanish_through {k n : ℕ} (R : ℕ) (h₂ : 2 ≤ n) (hk : n ≤ k) :
    (∑ a : Tag R k, tagSign a * tagProb a ^ n) = 0 := by
  let i : Fin (k-1) := ⟨n-2, by omega⟩
  have h : i.val+2=n := by dsimp [i]; omega
  rw [signed_moments,prod_eq_zero (mem_univ i) (by rw [h,sub_self]),zero_div]

theorem first_higher {R k : ℕ} (hR : 1 < R) (hk : 2 ≤ k) :
    (∑ a : Tag R k, tagSign a * tagProb a ^ (k+1)) ≠ 0 := by
  rw [signed_moments]
  apply div_ne_zero _ (pow_ne_zero _ (total_pos hR).ne')
  rw [prod_ne_zero_iff]
  intro i _
  exact sub_ne_zero.mpr (pow_lt_pow_right₀ (by exact_mod_cast hR : (1:ℝ) < R)
    (show i.val+2<k+1 by omega)).ne

/-- For an active cycle with n slots, changing the sign assignment to
    branches cannot change the summed contribution, whatever the two
    coefficients for the plain and swap alternatives. -/
theorem cancel_choice {R k n : ℕ} (h₂ : 2 ≤ n) (hk : n ≤ k) (p q : ℝ) :
    (∑ a : Tag R k, tagProb a ^ n * (if tagSign a = 1 then p else q)) =
    ∑ a : Tag R k, tagProb a ^ n * (if tagSign a = 1 then q else p) := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = ∑ a : Tag R k, (tagSign a * tagProb a ^ n) * (p-q) := by
      apply sum_congr rfl
      intro a _
      have h := tag_sign a
      rcases le_total 0 (tagSign a) with h₀|h₀
      · rw [abs_of_nonneg h₀] at h
        rw [if_pos h,if_pos h,h]
        ring
      · rw [abs_of_nonpos h₀] at h
        have hn : tagSign a ≠ 1 := by linarith
        have hv : tagSign a = -1 := by linarith
        rw [if_neg hn,if_neg hn,hv]
        ring
    _ = 0 := by rw [← sum_mul,vanish_through R h₂ hk,zero_mul]

private lemma bias_bound (x : ℝ) (hx : 1 < x) (m : ℕ) :
    (1 - ∏ i ∈ range m, (x^(i+2)-x)/(x^(i+2)+x))*(x-1)
      ≤ 2*(1-1/x^m) := by
  have xp : 0 < x := by linarith
  let f := fun i : ℕ => (x^(i+2)-x)/(x^(i+2)+x)
  have f₀ (i : ℕ) : 0 ≤ f i := by
    have hu := pow_lt_pow_right₀ hx (by omega : 1 < i+2)
    rw [pow_one] at hu
    exact div_nonneg (sub_nonneg.mpr hu.le) (by positivity)
  have f₁ (i : ℕ) : f i ≤ 1 :=
    (div_le_one (by positivity : 0 < x^(i+2)+x)).mpr (by linarith)
  have gap (i : ℕ) : 1 - f i ≤ 2/x^(i+1) := by
    unfold f
    rw [one_sub_div (ne_of_gt (by positivity)),
      div_le_div_iff₀ (by positivity) (by positivity)]
    rw [show i+2 = i+1+1 by omega, pow_succ _ (i+1)]
    nlinarith
  induction m with
  | zero => simp
  | succ m ih =>
    let t := ∏ i ∈ range m, f i
    have ht : t ≤ 1 := prod_le_one (fun i _ => f₀ i) (fun i _ => f₁ i)
    rw [prod_range_succ]
    change (1-t*f m)*(x-1) ≤ _
    change (1-t)*(x-1) ≤ _ at ih
    have he : 1-t*f m ≤ (1-t)+2/x^(m+1) := by
      have hh := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (f₁ m))
      linarith [gap m]
    have eq : 2*(1-1/x^m)+2/x^(m+1)*(x-1)=2*(1-1/x^(m+1)) := by
      rw [pow_succ]
      field_simp
      ring
    calc
      _ ≤ ((1-t)+2/x^(m+1))*(x-1) :=
        mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hx.le)
      _ ≤ 2*(1-1/x^m)+2/x^(m+1)*(x-1) := by
        rw [add_mul]
        exact add_le_add_left ih _
      _ = _ := eq

theorem label_bias {R k : ℕ} (hR : 1 < R) :
    1-2/((R : ℝ)-1) ≤ ∑ a : Tag R k, tagSign a * tagProb a := by
  have hx : (1:ℝ) < R := by exact_mod_cast hR
  have he := signed_moments R k 1
  simp only [pow_one,tagTotal,← prod_div_distrib] at he
  rw [he,Fin.prod_univ_eq_prod_range (fun j => (((R:ℝ)^(j+2)-R)/((R:ℝ)^(j+2)+R)))]
  have hh := bias_bound R hx (k-1)
  have h₀ : 0 ≤ 1 / (R:ℝ)^(k-1) := by positivity
  rw [sub_le_comm,le_div_iff₀ (sub_pos.mpr hx)]
  linarith

def choice {R k : ℕ} (a : Tag R k) : Bool := if tagSign a = 1 then true else false

private lemma tag_indicator {R k n : ℕ} (h₂ : 2 ≤ n) (hk : n ≤ k) (s : Bool) :
    (∑ a : Tag R k, tagProb a ^ n * (if choice a = s then (1:ℝ) else 0)) =
    ∑ a : Tag R k, tagProb a ^ n * (if (!choice a) = s then (1:ℝ) else 0) := by
  cases s
  · have h := cancel_choice (R:=R) h₂ hk 0 1
    apply Eq.trans _ (Eq.trans h _)
    · apply sum_congr rfl
      intro i _
      by_cases hi : tagSign i = 1 <;> simp [choice,hi]
    · apply sum_congr rfl
      intro i _
      by_cases hi : tagSign i = 1 <;> simp [choice,hi]
  · have h := cancel_choice (R:=R) h₂ hk 1 0
    apply Eq.trans _ (Eq.trans h _)
    · apply sum_congr rfl
      intro i _
      by_cases hi : tagSign i = 1 <;> simp [choice,hi]
    · apply sum_congr rfl
      intro i _
      by_cases hi : tagSign i = 1 <;> simp [choice,hi]

variable {β : Type} [Fintype β] [DecidableEq β]

private lemma assignment_sum {R k : ℕ} (n : β → ℕ) (g : Tag R k → Bool)
    (F : (β → Bool) → ℝ) :
    (∑ a : β → Tag R k, (∏ i, tagProb (a i) ^ n i) * F (fun i => g (a i))) =
    ∑ b : β → Bool, (∏ i, ∑ x : Tag R k,
        tagProb x ^ n i * (if g x = b i then (1:ℝ) else 0)) * F b := by
  simp_rw [Fintype.prod_sum, sum_mul]
  rw [sum_comm (s := (univ : Finset (β → Bool)))]
  apply sum_congr rfl
  intro a _
  simp_rw [prod_mul_distrib,prod_ite_zero]
  have hi (b : β → Bool) : (∀ i ∈ (univ : Finset β), g (a i) = b i) ↔
      (fun i => g (a i)) = b := by simp [funext_iff]
  simp_rw [hi]
  simp [mul_ite,ite_mul]

/-- Every mixed-state contraction whose remaining controlled cycles have
    lengths 2 through k is invariant under reversing all tag choices.
    No independence is required in the coefficient function F. -/
theorem blind_assignments {k : ℕ} (R : ℕ) (n : β → ℕ)
    (hn : ∀ i, 2 ≤ n i) (hk : ∀ i, n i ≤ k) (F : (β → Bool) → ℝ) :
    (∑ a : β → Tag R k, (∏ i, tagProb (a i) ^ n i) * F (fun i => choice (a i))) =
    ∑ a : β → Tag R k, (∏ i, tagProb (a i) ^ n i) * F (fun i => !choice (a i)) := by
  rw [assignment_sum n choice F, assignment_sum n (fun a => !choice a) F]
  apply sum_congr rfl
  intro b _
  exact congrArg (· * F b)
    (prod_congr rfl fun i _ => tag_indicator (hn i) (hk i) (b i))

end Label

section Box
open scoped NNReal

def variation (n : ℕ) (c r : ℝ) : ℝ := (c+r)^n - c^n

private lemma var_nonneg (n : ℕ) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    0 ≤ variation n c r :=
  sub_nonneg.mpr (pow_le_pow_left₀ hc (le_add_of_nonneg_right hr) n)

private lemma power_diff (n : ℕ) {x c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hx : |x - c| ≤ r) : |x^n - c^n| ≤ variation n c r := by
  have hp : |x| ≤ c+r := by
    have hh := abs_le.mp hx
    apply abs_le.mpr
    constructor <;> linarith
  induction n with
  | zero => simp [variation]
  | succ n ih =>
    calc
      _ = |x*(x^n-c^n) + (x-c)*c^n| := by
        congr 1
        ring
      _ ≤ |x| * |x^n-c^n| + |x-c| * |c^n| := by
        simpa only [abs_mul] using abs_add_le (x*(x^n-c^n)) ((x-c)*c^n)
      _ ≤ (c+r)*variation n c r + r*c^n := by
        rw [abs_of_nonneg (pow_nonneg hc n)]
        exact add_le_add (mul_le_mul hp ih (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hx (pow_nonneg hc n))
      _ = _ := by unfold variation; ring

/-- Uniform error in replacing a secant on a box by the derivative at its
    centre. This is the numerical test used by the label certificate. -/
theorem power_linearization (n : ℕ) {x y c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hx : |x-c| ≤ r) (hy : |y-c| ≤ r) :
    |x^(n+1)-y^(n+1) - ((n:ℝ)+1)*c^n*(x-y)| ≤
        ((n:ℝ)+1)*variation n c r * |x-y| := by
  have hp : |x| ≤ c+r := by
    have hh := abs_le.mp hx
    apply abs_le.mpr
    constructor <;> linarith
  induction n with
  | zero => simp [variation]
  | succ n ih =>
    let e := x^(n+1)-y^(n+1)-((n:ℝ)+1)*c^n*(x-y)
    let f := ((n:ℝ)+1)*c^n
    have hf : 0 ≤ f := by unfold f; positivity
    calc
      _ = |x*e + f*(x-c)*(x-y) + (y^(n+1)-c^(n+1))*(x-y)| := by
        congr 1
        unfold e f
        push_cast
        ring
      _ ≤ (|x*e|+|f*(x-c)*(x-y)|)+|(y^(n+1)-c^(n+1))*(x-y)| :=
        le_trans (abs_add_le _ _) (add_le_add_left (abs_add_le _ _) _)
      _ ≤ ((c+r)*(((n:ℝ)+1)*variation n c r * |x-y|)+ f*r * |x-y|) +
               variation (n+1) c r * |x-y| := by
        simp only [abs_mul,abs_of_nonneg hf]
        exact add_le_add (add_le_add
          (mul_le_mul hp ih (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hf) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_right (power_diff (n+1) hc hr hy) (abs_nonneg _))
      _ = _ := by
        unfold f variation
        push_cast
        ring

variable {ι : Type} [Fintype ι]

/-- Row j has degree n j + 1 and a prescribed power sum b j. -/
def system (n : ι → ℕ) (w b x : ι → ℝ) : ι → ℝ :=
  fun j => (∑ l, w l * x l ^ (n j+1)) - b j

def jac (n : ι → ℕ) (w c : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j l => w l * (((n j : ℝ)+1) * (c l)^(n j))

def rowVariation (n : ι → ℕ) (w c : ι → ℝ) (r : ℝ) (j : ι) : ℝ :=
  ∑ l, |w l| * (((n j : ℝ)+1)*variation (n j) (c l) r)

theorem power_residual (n : ι → ℕ) (w b : ι → ℝ) {c : ι → ℝ} (hc : ∀ l, 0 ≤ c l)
    {r : ℝ} (hr : 0 ≤ r) {x y : ι → ℝ}
    (hx : x ∈ Metric.closedBall c r) (hy : y ∈ Metric.closedBall c r) (j : ι) :
    |((system n w b x - system n w b y) - (jac n w c).mulVec (x-y)) j| ≤
      rowVariation n w c r j * dist x y := by
  have hd (z : ι → ℝ) (hz : z ∈ Metric.closedBall c r) (l : ι) :
      |z l - c l| ≤ r := by
    rw [← Real.dist_eq]
    exact (dist_pi_le_iff hr).mp (Metric.mem_closedBall.mp hz) l
  have hp (l : ι) : |x l-y l| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y l
  change |((∑ l, w l * x l ^ (n j+1)) - b j - ((∑ l, w l * y l ^ (n j+1)) - b j)) -
    (∑ l, w l * (((n j : ℝ)+1) * (c l)^(n j)) * (x l-y l))| ≤ _
  rw [sub_sub_sub_cancel_right,← sum_sub_distrib,← sum_sub_distrib]
  unfold rowVariation
  rw [sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro l _
  rw [← mul_sub,mul_assoc (w l),← mul_sub,abs_mul,mul_assoc |w l|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (power_linearization (n j) (hc l) hr (hd x hx l) (hd y hy l)).trans
  exact mul_le_mul_of_nonneg_left (hp l)
    (mul_nonneg (by positivity) (var_nonneg (n j) (hc l) hr))

variable [DecidableEq ι]

private lemma box_lipschitz {n : ι → ℕ} {w c : ι → ℝ} (b : ι → ℝ)
    (hc : ∀ l, 0 ≤ c l) {r : ℝ} (hr : 0 ≤ r) {B : Matrix ι ι ℝ}
    (hinv : B * jac n w c = 1)
    (hrow : ∀ i, ∑ j, |B i j| * rowVariation n w c r j ≤ 1/4)
    {x y : ι → ℝ} (hx : x ∈ Metric.closedBall c r) (hy : y ∈ Metric.closedBall c r) :
    dist (x-B.mulVec (system n w b x)) (y-B.mulVec (system n w b y)) ≤
      1/4 * dist x y := by
  let e := (system n w b x - system n w b y) - (jac n w c).mulVec (x-y)
  have he : B.mulVec e =
      (y-B.mulVec (system n w b y)) - (x-B.mulVec (system n w b x)) := by
    unfold e
    rw [Matrix.mulVec_sub,Matrix.mulVec_sub,Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec]
    abel
  rw [dist_comm (x-_)]
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq,← Pi.sub_apply,← he]
  change |∑ j, B i j * e j| ≤ _
  calc
    _ ≤ ∑ j, |B i j * e j| := abs_sum_le_sum_abs _ _
    _ ≤ (∑ j, |B i j| * rowVariation n w c r j) * dist x y := by
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      rw [abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (power_residual n w b hc hr hx hy j) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i) dist_nonneg

/-- Existence and uniqueness of the prescribed power sums in the certified
    box, using only the finite matrix, residual, and row tests. No hypothesis
    that a solution exists, or that the Newton search converges, is needed. -/
theorem certified_root {n : ι → ℕ} {w c b : ι → ℝ}
    (hc : ∀ l, 0 ≤ c l) {r : ℝ} (hr : 0 ≤ r) {B : Matrix ι ι ℝ}
    (hinv : B * jac n w c = 1)
    (hcenter : ∀ i, |B.mulVec (system n w b c) i| ≤ r/4)
    (hrow : ∀ i, ∑ j, |B i j| * rowVariation n w c r j ≤ 1/4) :
    ∃! x, x ∈ Metric.closedBall c r ∧ system n w b x = 0 := by
  let S := Metric.closedBall c r
  let f := fun x => x-B.mulVec (system n w b x)
  have hcS : c ∈ S := Metric.mem_closedBall_self hr
  have hf : dist (f c) c ≤ r/4 := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    rw [Real.dist_eq]
    change |(c i - B.mulVec (system n w b c) i) - c i| ≤ r/4
    rw [sub_right_comm,sub_self,zero_sub,abs_neg]
    exact hcenter i
  have hL : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ 1/4 * dist x y :=
    fun _ hx _ hy => box_lipschitz b hc hr hinv hrow hx hy
  have hS : Set.MapsTo f S S := by
    intro x hx
    apply Metric.mem_closedBall.mpr
    apply le_trans (dist_triangle (f x) (f c) c)
    have hh := Metric.mem_closedBall.mp hx
    linarith [hL x hx c hcS]
  let g := Set.MapsTo.restrict f S S hS
  have hg : ContractingWith (1/4 : ℝ≥0) g := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    rw [Subtype.dist_eq, Subtype.dist_eq]
    change dist (f x.val) (f y.val) ≤ ((1/4 : ℝ≥0) : ℝ) * dist x.val y.val
    simpa using hL x.val x.property y.val y.property
  have hsC : IsComplete S := Metric.isClosed_closedBall.isComplete
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint' hsC hS hg hcS (edist_ne_top _ _)
  have h0 : B.mulVec (system n w b x) = 0 := by
    have hh : x - B.mulVec (system n w b x) = x := hfix
    exact sub_eq_self.mp hh
  have h0' := congrArg (jac n w c).mulVec h0
  rw [Matrix.mulVec_mulVec,mul_eq_one_comm.mp hinv,Matrix.one_mulVec,Matrix.mulVec_zero] at h0'
  refine ⟨x, ⟨hx,h0'⟩, ?_⟩
  rintro y ⟨hy,hzero⟩
  have hyf : f y = y := by unfold f; rw [hzero,Matrix.mulVec_zero,sub_zero]
  have hl := hL y hy x hx
  rw [hyf,hfix.eq] at hl
  exact dist_le_zero.mp (by linarith)

/-- The box also gives a strict next-power inequality, using the upper corner
    and positivity of all weights and nodes. -/
theorem matched_unmatched {n : ι → ℕ} {w c b : ι → ℝ}
    (hw : ∀ l, 0 ≤ w l) {r : ℝ} (hr : 0 ≤ r) (hc : ∀ l, r < c l)
    {B : Matrix ι ι ℝ} (hinv : B * jac n w c = 1)
    (hcenter : ∀ i, |B.mulVec (system n w b c) i| ≤ r/4)
    (hrow : ∀ i, ∑ j, |B i j| * rowVariation n w c r j ≤ 1/4)
    {p : ℕ} {t : ℝ} (hnext : ∑ l, w l * (c l + r)^p < t) :
    ∃! x, x ∈ Metric.closedBall c r ∧ (∀ l, 0 < x l) ∧
        system n w b x = 0 ∧ ∑ l, w l * (x l)^p < t := by
  obtain ⟨x, ⟨hx,h0⟩, hu⟩ :=
    certified_root (fun l => hr.trans (hc l).le) hr hinv hcenter hrow
  have hb (l : ι) : 0 < x l ∧ x l ≤ c l + r := by
    have hh := (dist_pi_le_iff hr).mp (Metric.mem_closedBall.mp hx) l
    rw [Real.dist_eq,abs_le] at hh
    constructor <;> linarith [hc l]
  refine ⟨x, ⟨hx,fun l => (hb l).1,h0,?_⟩,fun y hy => hu y ⟨hy.1,hy.2.2.1⟩⟩
  apply lt_of_le_of_lt _ hnext
  exact sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb l).1.le (hb l).2 p) (hw l)

end Box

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
#print axioms Extensions.ObservationComparison.phase_parseval
#print axioms Extensions.ObservationComparison.amplitude_bound
#print axioms Extensions.ObservationComparison.phase_transcript_bound
#print axioms Extensions.ObservationComparison.phase_guess
#print axioms Extensions.ObservationComparison.tag_sign
#print axioms Extensions.ObservationComparison.tag_distribution
#print axioms Extensions.ObservationComparison.signed_moments
#print axioms Extensions.ObservationComparison.vanish_through
#print axioms Extensions.ObservationComparison.first_higher
#print axioms Extensions.ObservationComparison.cancel_choice
#print axioms Extensions.ObservationComparison.label_bias
#print axioms Extensions.ObservationComparison.blind_assignments
#print axioms Extensions.ObservationComparison.power_linearization
#print axioms Extensions.ObservationComparison.power_residual
#print axioms Extensions.ObservationComparison.certified_root
#print axioms Extensions.ObservationComparison.matched_unmatched
