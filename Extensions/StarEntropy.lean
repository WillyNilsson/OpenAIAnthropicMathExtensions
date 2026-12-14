import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Entropy comparison for a complex isometry with diagonal
compression. The graph application uses product Schmidt vectors and
a diagonal operator equal to a row price plus a column price. -/
namespace Extensions.StarEntropy
open Finset ComplexConjugate
noncomputable section

variable {E K : Type*} [Fintype E] [Fintype K]

def avgLog (p w : E → ℝ) (s : ℝ) := ∑ e, p e * Real.log (s + w e)
def frac (p w : E → ℝ) (s : ℝ) := ∑ e, p e / (s + w e)
def ent (p w : E → ℝ) := -∑ e, p e * Real.log (w e)

theorem log_deriv (p w : E → ℝ) (hw : ∀ i, 0 ≤ w i) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (avgLog p w) (frac p w s) s := by
  unfold avgLog frac
  refine HasDerivAt.fun_sum ?_
  intro e _
  have g : 0 < s + w e := add_pos_of_pos_of_nonneg hs (hw e)
  simpa only [mul_one_div] using
    (((hasDerivAt_id' s).add_const (w e)).log g.ne').const_mul (p e)

theorem log_monotone {p w : E → ℝ} {a d : K → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ k, 0 ≤ d k)
    (test : ∀ s, 0 < s → frac a d s ≤ frac p w s) :
    MonotoneOn (fun s => avgLog p w s - avgLog a d s) (Set.Ioi 0) := by
  have der (s : ℝ) (hs : s ∈ Set.Ioi (0:ℝ)) :=
    (log_deriv p w hw hs).sub (log_deriv a d hd hs)
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun s hs => (der s hs).continuousAt.continuousWithinAt
  · exact fun s hs => (der s (interior_subset hs)).differentiableAt.differentiableWithinAt
  intro s hs
  change 0 ≤ deriv (avgLog p w - avgLog a d) s
  rw [(der s (interior_subset hs)).deriv]
  exact sub_nonneg.mpr (test s (interior_subset hs))

theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x-y)/y := by
  rw [← Real.log_div hx.ne' hy.ne',sub_div,div_self hy.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx hy)

theorem log_top {p w : E → ℝ} (hp : ∀ e, 0 ≤ p e) (hw : ∀ e, 0 ≤ w e)
    (h : (∑ e, p e) = 1) {s : ℝ} (hs : 0 < s) :
    avgLog p w s - Real.log s ≤ (∑ e, p e * w e)/s := by
  have g : Real.log s = ∑ e, p e * Real.log s := by rw [← sum_mul,h,one_mul]
  unfold avgLog
  rw [g,← sum_sub_distrib,sum_div]
  refine sum_le_sum ?_
  intro e _
  rw [← mul_sub,mul_div_assoc]
  have z := log_tangent (add_pos_of_pos_of_nonneg hs (hw e)) hs
  rw [add_sub_cancel_left] at z
  exact mul_le_mul_of_nonneg_left z (hp e)

theorem log_bottom {p w : E → ℝ} (hp : ∀ e, 0 ≤ p e) (hw : ∀ e, 0 ≤ w e)
    (h : (∑ e, p e) = 1) {s : ℝ} (hs : 0 < s) :
    Real.log s ≤ avgLog p w s := by
  have g : Real.log s = ∑ e, p e * Real.log s := by rw [← sum_mul,h,one_mul]
  rw [g]
  exact sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (Real.log_le_log hs (le_add_of_nonneg_right (hw e))) (hp e)

/-- Transfer an order of resolvents to an inequality of logarithms. -/
theorem log_compare {p w : E → ℝ} {a d : K → ℝ}
    (hp : ∀ e, 0 ≤ p e) (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ e, 0 ≤ w e) (hd : ∀ i, 0 ≤ d i)
    (p1 : (∑ e, p e) = 1) (a1 : (∑ i, a i) = 1)
    (test : ∀ s, 0 < s → frac a d s ≤ frac p w s)
    {t : ℝ} (ht : 0 < t) : avgLog p w t ≤ avgLog a d t := by
  by_contra! h
  let c := avgLog p w t - avgLog a d t
  let z := ∑ e, p e * w e
  have hc : 0 < c := sub_pos.mpr h
  let s := max t (z/c+1)
  have st : t ≤ s := le_max_left _ _
  have hs : 0 < s := ht.trans_le st
  have sc : z/s < c := by
    rw [div_lt_iff₀ hs,mul_comm]
    have h' : z/c < s := (lt_add_one _).trans_le (le_max_right _ _)
    exact (div_lt_iff₀ hc).mp h'
  have p := log_top hp hw p1 hs
  have q := log_bottom ha hd a1 hs
  have j := log_monotone hw hd test (Set.mem_Ioi.mpr ht) (Set.mem_Ioi.mpr hs) st
  dsimp only [c,z] at sc
  linarith

theorem gibbs_edge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log y - x * Real.log x ≤ y - x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simpa using hy.le
  rw [← mul_sub]
  have z := mul_le_mul_of_nonneg_left (log_tangent hy h) hx
  rwa [mul_div_cancel₀ _ h.ne'] at z

/-- Zero prices are allowed only at cells of zero probability. The
compressed prices need not be strictly positive. -/
theorem ent_compare {p w : E → ℝ} {a d : K → ℝ}
    (hp : ∀ e, 0 ≤ p e) (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ e, 0 ≤ w e) (hd : ∀ i, 0 ≤ d i)
    (p1 : (∑ e, p e) = 1) (a1 : (∑ i, a i) = 1)
    (h0 : ∀ e, p e ≠ 0 → 0 < w e)
    (cap : (∑ i, d i) ≤ 1) (test : ∀ s, 0 < s → frac a d s ≤ frac p w s) :
    ent a a ≤ ent p w := by
  unfold ent
  rw [neg_le_neg_iff]
  let g := (∑ e, p e * Real.log (w e)) - ∑ i, a i * Real.log (a i)
  by_contra! h
  have pos : 0 < g := sub_pos.mpr h
  let k := (Fintype.card K : ℝ)
  let t := g/(k+1)
  have kt : 0 ≤ k := Nat.cast_nonneg _
  have pt : 0 < t := by unfold t; positivity
  have e : t*(k+1)=g := div_mul_cancel₀ _ (by positivity)
  have l : (∑ e, p e * Real.log (w e)) ≤ avgLog p w t := by
    refine sum_le_sum ?_
    intro e _
    by_cases v : p e = 0
    · simp [v]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (h0 e v) (le_add_of_nonneg_left pt.le)) (hp e)
  have u := sum_le_sum (s:=univ) (fun i _ =>
    gibbs_edge (ha i) (add_pos_of_pos_of_nonneg pt (hd i)))
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,a1] at u
  have h' := l.trans (log_compare hp ha hw hd p1 a1 test pt)
  unfold avgLog at h'
  unfold g k at e
  linarith

def synthesis (U : E → K → ℂ) (c : K → ℂ) (x : E) := ∑ k, U x k * c k
def prob (v : E → ℂ) (x : E) := Complex.normSq (v x)

variable [DecidableEq K]

def compress (U : E → K → ℂ) (w : E → ℝ) (d : K → ℝ) :=
  ∀ i j, (∑ e, (w e : ℂ) * (conj (U e i) * U e j)) = if i=j then (d i : ℂ) else 0

def ortho (U : E → K → ℂ) :=
  ∀ i j, (∑ e, conj (U e i) * U e j) = if i=j then 1 else 0

omit [Fintype K] in
theorem ortho.constant {U : E → K → ℂ} (h : ortho U) :
    compress U (fun _ => 1) (fun _ => 1) := by
  intro i j
  simp [h i j]

omit [Fintype K] in
theorem compress.shift {U : E → K → ℂ} {w : E → ℝ} {d : K → ℝ}
    (h : compress U w d) (hu : ortho U) (s : ℝ) :
    compress U (fun e => s+w e) (fun i => s+d i) := by
  intro i j
  simp only [Complex.ofReal_add,add_mul,sum_add_distrib,← mul_sum,hu i j,h i j]
  split <;> simp

theorem compress.pair {U : E → K → ℂ} {w : E → ℝ} {d : K → ℝ}
    (h : compress U w d) (c g : K → ℂ) :
    (∑ e, (w e : ℂ) * (conj (synthesis U c e) * synthesis U g e)) =
    ∑ i, (d i : ℂ) * (conj (c i) * g i) := by
  have aux (e : E) :
      (w e : ℂ) * (conj (synthesis U c e) * synthesis U g e) =
      ∑ i, ∑ j, (w e : ℂ) * (conj (U e i) * U e j) * (conj (c i) * g j) := by
    unfold synthesis
    rw [map_sum,sum_mul,mul_sum]
    refine sum_congr rfl ?_
    intro i _
    rw [mul_sum,mul_sum,map_mul]
    refine sum_congr rfl ?_
    intro j _
    ring
  simp_rw [aux]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm]
  simp_rw [← sum_mul,h i]
  simp [ite_mul]

theorem compress.mass {U : E → K → ℂ} {w : E → ℝ} {d : K → ℝ}
    (h : compress U w d) (c : K → ℂ) :
    (∑ e, w e * prob (synthesis U c) e) = ∑ i, d i * prob c i := by
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_sum,Complex.ofReal_mul,prob,Complex.normSq_eq_conj_mul_self]
  exact h.pair c c

theorem ortho.mass {U : E → K → ℂ} (h : ortho U) (c : K → ℂ) :
    (∑ e, prob (synthesis U c) e) = ∑ i, prob c i := by
  simpa using h.constant.mass c

def payoff (x y : ℂ) (z : ℝ) :=
  2 * (conj x * y).re - z * Complex.normSq y

theorem scalar_max (x y : ℂ) {z : ℝ} (hz : 0 < z) :
    payoff x y z ≤ Complex.normSq x / z := by
  apply (le_div_iff₀ hz).mpr
  unfold payoff
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith only [sq_nonneg (x.re-z*y.re),sq_nonneg (x.im-z*y.im)]

theorem scalar_eq (x : ℂ) {z : ℝ} (hz : 0 < z) :
    payoff x (((z⁻¹:ℝ):ℂ) * x) z = Complex.normSq x / z := by
  unfold payoff
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  field_simp
  ring

theorem compress.payoff_sum {U : E → K → ℂ} {w : E → ℝ} {d : K → ℝ}
    (h : compress U w d) (hu : ortho U) (c g : K → ℂ) :
    (∑ e, payoff (synthesis U c e) (synthesis U g e) (w e)) =
    ∑ i, payoff (c i) (g i) (d i) := by
  have p := congrArg Complex.re (hu.constant.pair c g)
  simp only [Complex.ofReal_one,one_mul,Complex.re_sum] at p
  unfold payoff
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,p]
  exact congrArg (_ - ·) (h.mass g)

theorem compress.resolvent {U : E → K → ℂ} {w : E → ℝ} {d : K → ℝ}
    (h : compress U w d) (hu : ortho U)
    (hw : ∀ e, 0 ≤ w e) (hd : ∀ i, 0 ≤ d i) (c : K → ℂ) (s : ℝ) (hs : 0 < s) :
    frac (prob c) d s ≤ frac (prob (synthesis U c)) w s := by
  let g (i) := (((s+d i)⁻¹ : ℝ) : ℂ) * c i
  have p := (h.shift hu s).payoff_sum hu c g
  refine le_trans (le_of_eq ?_) (sum_le_sum (s:=univ) (fun e _ =>
    scalar_max (synthesis U c e) (synthesis U g e) (add_pos_of_pos_of_nonneg hs (hw e))))
  rw [p]
  exact sum_congr rfl fun i _ => (scalar_eq _ (add_pos_of_pos_of_nonneg hs (hd i))).symm

variable {A B : Type*} [Fintype A] [Fintype B]

def joint (L : A → K → ℂ) (R : B → K → ℂ) (e : A × B) (i : K) :=
  L e.1 i * R e.2 i

def bill (x : A → ℝ) (y : B → ℝ) (e : A × B) := x e.1 + y e.2

def diagCost (L : A → K → ℂ) (x : A → ℝ) (i : K) :=
  ∑ a, x a * Complex.normSq (L a i)

omit [Fintype K] in
theorem ortho.joint_ok {L : A → K → ℂ} {R : B → K → ℂ}
    (hl : ortho L) (hr : ortho R) : ortho (joint L R) := by
  intro i j
  have pair (a : A) (b : B) : conj (joint L R (a,b) i) * joint L R (a,b) j =
      (conj (L a i) * L a j) * (conj (R b i) * R b j) := by
    simp only [joint,map_mul]
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [pair,← mul_sum,← sum_mul,hl i j,hr i j]
  split <;> simp

omit [Fintype K] in
theorem ortho.joint_price {L : A → K → ℂ} {R : B → K → ℂ}
    (hl : ortho L) (hr : ortho R) (x : A → ℝ) (y : B → ℝ) :
    compress (joint L R) (bill x y) (fun i => diagCost L x i + diagCost R y i) := by
  intro i j
  have pair (a : A) (b : B) :
      (bill x y (a,b) : ℂ) * (conj (joint L R (a,b) i) * joint L R (a,b) j) =
      (x a * (conj (L a i) * L a j)) * (conj (R b i) * R b j) +
      (conj (L a i) * L a j) * (y b * (conj (R b i) * R b j)) := by
    simp only [bill,joint,map_mul,Complex.ofReal_add]
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [pair,sum_add_distrib,← mul_sum,← sum_mul,hl i j,hr i j]
  split_ifs with h
  · subst j
    simp [diagCost,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
  simp

theorem ortho.row_le {L : A → K → ℂ} (hl : ortho L) (i : A) :
    (∑ k, Complex.normSq (L i k)) ≤ 1 := by
  let c (k) := conj (L i k)
  let a := ∑ k, Complex.normSq (L i k)
  have e : synthesis L c i = (a:ℂ) := by
    unfold synthesis a c
    rw [Complex.ofReal_sum]
    refine sum_congr rfl ?_
    intro k _
    rw [Complex.normSq_eq_conj_mul_self,mul_comm]
  have h := single_le_sum (s:=univ) (f:=prob (synthesis L c))
    (fun j _ => Complex.normSq_nonneg _) (mem_univ i)
  rw [hl.mass] at h
  have g : prob (synthesis L c) i = a^2 := by simp [prob,e,sq]
  have u : (∑ k, prob c k) = a := by simp [prob,c,a]
  rw [g,u] at h
  change a ≤ 1
  nlinarith

theorem ortho.bill_le {L : A → K → ℂ} (hl : ortho L)
    {x : A → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∑ k, diagCost L x k) ≤ ∑ a, x a := by
  unfold diagCost
  rw [sum_comm]
  refine sum_le_sum ?_
  intro a _
  rw [← mul_sum]
  exact mul_le_of_le_one_right (hx a) (hl.row_le a)

/-- Every pure bipartite coefficient matrix supplied in Schmidt form
obeys the vertex-price entropy bound. Here ent uses natural logarithms. -/
theorem schmidt_upper {L : A → K → ℂ} {R : B → K → ℂ}
    (hl : ortho L) (hr : ortho R) (c : K → ℂ) (hc : (∑ i, prob c i) = 1)
    {x : A → ℝ} {y : B → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (budget : (∑ i, x i) + (∑ j, y j) ≤ 1)
    (support : ∀ e, prob (synthesis (joint L R) c) e ≠ 0 → 0 < bill x y e) :
    ent (prob c) (prob c) ≤ ent (prob (synthesis (joint L R) c)) (bill x y) := by
  let d := fun k => diagCost L x k + diagCost R y k
  have hu := hl.joint_ok hr
  have h1 := (hu.mass c).trans hc
  have hp (e) : 0 ≤ bill x y e := add_nonneg (hx _) (hy _)
  have hd (k) : 0 ≤ d k :=
    add_nonneg (sum_nonneg fun i _ => mul_nonneg (hx i) (Complex.normSq_nonneg _))
      (sum_nonneg fun j _ => mul_nonneg (hy j) (Complex.normSq_nonneg _))
  have cap : (∑ i, d i) ≤ 1 := by
    unfold d
    rw [sum_add_distrib]
    exact (add_le_add (hl.bill_le hx) (hr.bill_le hy)).trans budget
  exact ent_compare (fun _ => Complex.normSq_nonneg _) (fun _ => Complex.normSq_nonneg _)
    hp hd h1 hc support cap ((hl.joint_price hr x y).resolvent hu hp hd c)

/-- The diagonal of the average state, with no constraint at all on
off-diagonal entries. The Schmidt bases may depend on the outcome. -/
def upper (p : A × B → ℝ) (H : ℝ) : Prop :=
  ∀ (Z K : Type) (_ : Fintype Z) (_ : Fintype K) (_ : DecidableEq K)
    (w : Z → ℝ) (L : Z → A → K → ℂ) (R : Z → B → K → ℂ) (c : Z → K → ℂ),
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    (∀ z, ortho (L z)) → (∀ z, ortho (R z)) → (∀ z, (∑ i, prob (c z) i) = 1) →
    (∀ e, (∑ z, w z * prob (synthesis (joint (L z) (R z)) (c z)) e) = p e) →
    (∑ z, w z * ent (prob (c z)) (prob (c z))) ≤ H

theorem weighted_log {Z : Type*} [Fintype Z]
    {p : E → ℝ} (q : Z → E → ℝ) (w : Z → ℝ) (v : E → ℝ)
    (h : ∀ e, (∑ z, w z * q z e) = p e) :
    (∑ z, w z * ent (q z) v) = ent p v := by
  unfold ent
  simp_rw [mul_neg,sum_neg_distrib,mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc,← sum_mul,h]

theorem ensemble_upper {p : A × B → ℝ} {x : A → ℝ} {y : B → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (budget : (∑ i, x i) + (∑ j, y j) ≤ 1)
    (support : ∀ e, p e ≠ 0 → 0 < bill x y e) :
    upper p (ent p (bill x y)) := by
  intro Z T insZ insT eqT w L R c hw _ hl hr hc hp
  let q (z : Z) := prob (synthesis (joint (L z) (R z)) (c z))
  rw [← weighted_log q w _ hp]
  refine sum_le_sum ?_
  intro z _
  rcases (hw z).eq_or_lt with hz|hz
  · rw [← hz,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (hw z)
  apply schmidt_upper (hl z) (hr z) _ (hc z) hx hy budget
  intro e he
  apply support
  have one := single_le_sum (s:=univ) (f:=fun a => w a * q a e)
    (fun a _ => mul_nonneg (hw a) (Complex.normSq_nonneg _)) (mem_univ z)
  have pl : 0 < q z e := lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm he)
  exact ((mul_pos hz pl).trans_le (one.trans_eq (hp e))).ne'
end
end Extensions.StarEntropy
