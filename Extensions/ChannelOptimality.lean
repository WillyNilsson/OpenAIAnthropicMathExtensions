import Extensions.CapacityZero
import Extensions.StarFactor

/-!
Optimality certificates for the actual finite classical channel definitions.

The reference output is explicitly positive. The final theorem derives this
condition from strict positivity of the channel and supplies existence and
uniqueness. This module does not prove that an arbitrary channel's optimal
output is positive on every reachable column when transition entries may vanish.
Information and relative entropy use natural logarithms.
-/
namespace Extensions.ChannelOptimality
open Finset Real Laws
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

private lemma rowD_self (q : Y → ℝ) (positive : ∀ y, 0 < q y) :
    rowD q q = 0 := by
  unfold rowD
  exact sum_eq_zero fun y _ => by rw [div_self (positive y).ne', log_one, mul_zero]

private lemma relative_nonneg {v q : Y → ℝ} (hv : Prob v) (hq : Prob q)
    (positive : ∀ y, 0 < q y) : 0 ≤ rowD q v := by
  by_cases same : v = q
  · rw [same]
    exact (rowD_self q positive).ge
  exact (strict_kl hv hq positive same).le

private def segment {D : Type} (p r : D → ℝ) (t : ℝ) (x : D) : ℝ :=
  p x + t * (r x - p x)

private lemma segment_prob {p r : X → ℝ} (hp : Prob p) (hr : Prob r)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : Prob (segment p r t) := by
  constructor
  · intro x
    have cell : segment p r t x = (1 - t) * p x + t * r x := by
      unfold segment
      ring
    rw [cell]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hp.1 x))
      (mul_nonneg ht (hr.1 x))
  simp only [segment, sum_add_distrib, ← mul_sum, sum_sub_distrib, hp.2, hr.2,
    sub_self, mul_zero, add_zero]

private lemma segment_score (p r : X → ℝ) (score : X → ℝ) (t : ℝ) :
    (∑ x, segment p r t x * score x) =
      (∑ x, p x * score x) + t * ((∑ x, r x * score x) - ∑ x, p x * score x) := by
  simp only [segment, add_mul, mul_assoc, sub_mul, sum_add_distrib, ← mul_sum,
    sum_sub_distrib]

omit [Fintype Y] in
private lemma segment_output (p r : X → ℝ) (W : X → Y → ℝ) (t : ℝ) :
    out (segment p r t) W = segment (out p W) (out r W) t := by
  funext y
  exact segment_score p r (fun x => W x y) t

private def pointPrior (x : X) : X → ℝ := by
  classical
  exact fun z => if z = x then 1 else 0

private lemma point_prob (x : X) : Prob (pointPrior x) := by
  classical
  constructor
  · intro z
    simp only [pointPrior]
    split_ifs <;> norm_num
  simp [pointPrior]

private lemma point_score (x : X) (score : X → ℝ) :
    (∑ z, pointPrior x z * score z) = score x := by
  classical
  simp [pointPrior, ite_mul]

omit [Fintype Y] in
private lemma point_output (x : X) (W : X → Y → ℝ) : out (pointPrior x) W = W x := by
  funext y
  exact point_score x (fun z => W z y)

private lemma relative_direction_derivative (q r : Y → ℝ)
    (hq : Prob q) (hr : Prob r) (positive : ∀ y, 0 < q y) :
    HasDerivAt (fun t : ℝ => rowD q (segment q r t)) 0 0 := by
  have derivative : HasDerivAt (fun t : ℝ => rowD q (segment q r t))
      (∑ y, (r y - q y)) 0 := by
    unfold rowD
    refine HasDerivAt.fun_sum ?_
    intro y _
    have u : HasDerivAt (fun t : ℝ => q y + t * (r y - q y)) (r y - q y) 0 := by
      simpa only [one_mul] using
        ((hasDerivAt_id' (0 : ℝ)).mul_const (r y - q y)).const_add (q y)
    have logarithm := (u.div_const (q y)).log (by simp [(positive y).ne'])
    have product := u.fun_mul logarithm
    simpa only [segment, zero_mul, add_zero, div_self (positive y).ne', log_one,
      mul_zero, zero_add, div_one, mul_div_cancel₀ _ (positive y).ne'] using product
  simpa only [sum_sub_distrib, hr.2, hq.2, sub_self] using derivative

private lemma row_bound [Nonempty Y] (W : X → Y → ℝ)
    (rows : ∀ x, Prob (W x)) (p : X → ℝ) (hp : Prob p)
    (optimal : information p W = capacity W) (positive : ∀ y, 0 < out p W y)
    (x : X) : rowD (out p W) (W x) ≤ capacity W := by
  let q := out p W
  let f := fun t : ℝ => information p W + t * (rowD q (W x) - information p W) -
    rowD q (segment q (W x) t)
  have self : rowD q q = 0 := rowD_self q positive
  have atZero : segment q (W x) 0 = q := by
    funext y
    simp [segment]
  have initial : f 0 = information p W := by
    simp only [f, zero_mul, add_zero, atZero, self, sub_zero]
  have original : (∑ z, p z * rowD q (W z)) = information p W := by
    have h := center hp rows q positive
    change information p W + rowD q q = _ at h
    rw [self, add_zero] at h
    exact h.symm
  have derivative : HasDerivAt f (rowD q (W x) - information p W) 0 := by
    have linear := ((hasDerivAt_id' (0 : ℝ)).mul_const
      (rowD q (W x) - information p W)).const_add (information p W)
    have relative := relative_direction_derivative q (W x) (out_prob hp rows) (rows x) positive
    simpa only [f, one_mul, sub_zero] using linear.fun_sub relative
  have maximum (t : ℝ) (ht : 0 < t) (ht' : t < 1) : f t ≤ f 0 := by
    have prior := segment_prob hp (point_prob x) ht.le ht'.le
    have output : out (segment p (pointPrior x) t) W = segment q (W x) t := by
      rw [segment_output, point_output]
    have weighted : (∑ z, segment p (pointPrior x) t z * rowD q (W z)) =
        information p W + t * (rowD q (W x) - information p W) := by
      rw [segment_score, original, point_score]
    have balance := center prior rows q positive
    rw [output, weighted] at balance
    have identity : information (segment p (pointPrior x) t) W = f t :=
      eq_sub_of_add_eq balance
    rw [initial, ← identity, optimal]
    exact Endpoints.information_le W rows prior
  have slope := StarFactor.right_max derivative maximum
  rw [optimal] at slope
  exact sub_nonpos.mp slope

private lemma optimizer_iff_bound (W : X → Y → ℝ)
    (rows : ∀ x, Prob (W x)) (q : Y → ℝ) (hq : Prob q)
    (positive : ∀ y, 0 < q y) (C : ℝ) (bound : ∀ x, rowD q (W x) ≤ C)
    (p : X → ℝ) (hp : Prob p) :
    information p W = C ↔
      out p W = q ∧ ∀ x, 0 < p x → rowD q (W x) = C := by
  have weighted : (∑ x, p x * rowD q (W x)) ≤ C := by
    have h := sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_left (bound x) (hp.1 x))
    simpa only [← sum_mul, hp.2, one_mul] using h
  have balance := center hp rows q positive
  have nonneg := relative_nonneg (out_prob hp rows) hq positive
  constructor
  · intro optimal
    have zero : rowD q (out p W) = 0 := by linarith
    have output : out p W = q := by
      by_contra different
      have strict := strict_kl (out_prob hp rows) hq positive different
      linarith
    have gap : (∑ x, p x * (C - rowD q (W x))) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.2, one_mul]
      linarith
    refine ⟨output, ?_⟩
    intro x hx
    have cells (z : X) : 0 ≤ p z * (C - rowD q (W z)) :=
      mul_nonneg (hp.1 z) (sub_nonneg.mpr (bound z))
    have lower : p x * (C - rowD q (W x)) ≤ ∑ z, p z * (C - rowD q (W z)) :=
      single_le_sum (fun z _ => cells z) (mem_univ x)
    rw [gap] at lower
    have termZero : p x * (C - rowD q (W x)) = 0 := le_antisymm lower (cells x)
    have difference := (mul_eq_zero.mp termZero).resolve_left hx.ne'
    linarith
  · rintro ⟨output, active⟩
    have cells (x : X) : p x * rowD q (W x) = p x * C := by
      by_cases zero : p x = 0
      · simp [zero]
      rw [active x (lt_of_le_of_ne (hp.1 x) (Ne.symm zero))]
    have weightedEq : (∑ x, p x * rowD q (W x)) = C := by
      simp only [cells, ← sum_mul, hp.2, one_mul]
    rw [output, rowD_self q positive] at balance
    linarith

/-- A positive-reference KKT certificate determines the actual capacity and
every optimizer. Rows may have zero entries and need not all have equal
divergence: equality is required only on the support of one attaining prior.
Neither a claimed capacity nor an already-optimal input is assumed. -/
theorem capacity_certificate [Nonempty Y] (W : X → Y → ℝ)
    (rows : ∀ x, Prob (W x)) (q : Y → ℝ) (hq : Prob q)
    (positive : ∀ y, 0 < q y) (C : ℝ) (bound : ∀ x, rowD q (W x) ≤ C)
    (hit : ∃ p : X → ℝ, Prob p ∧ out p W = q ∧
      ∀ x, 0 < p x → rowD q (W x) = C) :
    capacity W = C ∧ ∀ p : X → ℝ, Prob p →
      (information p W = C ↔ out p W = q ∧ ∀ x, 0 < p x → rowD q (W x) = C) := by
  obtain ⟨p, hp, output, active⟩ := hit
  have witness : information p W = C :=
    (optimizer_iff_bound W rows q hq positive C bound p hp).mpr ⟨output, active⟩
  let : Nonempty {r : X → ℝ // Prob r} := ⟨⟨p, hp⟩⟩
  have upper (r : {r : X → ℝ // Prob r}) : information r.val W ≤ C := by
    have balance := center r.property rows q positive
    have nonneg := relative_nonneg (out_prob r.property rows) hq positive
    have weighted : (∑ x, r.val x * rowD q (W x)) ≤ C := by
      have h := sum_le_sum (s := univ)
        (fun x _ => mul_le_mul_of_nonneg_left (bound x) (r.property.1 x))
      simpa only [← sum_mul, r.property.2, one_mul] using h
    linarith
  refine ⟨le_antisymm (ciSup_le upper)
    (witness.symm.le.trans (Endpoints.information_le W rows hp)), ?_⟩
  intro r hr
  exact optimizer_iff_bound W rows q hq positive C bound r hr

/-- At an actual maximizing prior whose output is positive, every row
divergence is at most capacity and the complete optimizer set is the output
fiber restricted to the rows attaining equality. The derivative condition is
proved from admissible mixtures with every point prior. -/
theorem optimality_of_positive_output [Nonempty Y] (W : X → Y → ℝ)
    (rows : ∀ x, Prob (W x)) (p : X → ℝ) (hp : Prob p)
    (optimal : information p W = capacity W) (positive : ∀ y, 0 < out p W y) :
    (∀ x, rowD (out p W) (W x) ≤ capacity W) ∧
      ∀ r : X → ℝ, Prob r → (information r W = capacity W ↔
        out r W = out p W ∧ ∀ x, 0 < r x → rowD (out p W) (W x) = capacity W) := by
  have bound := row_bound W rows p hp optimal positive
  refine ⟨bound, ?_⟩
  intro r hr
  exact optimizer_iff_bound W rows (out p W) (out_prob hp rows) positive (capacity W) bound r hr

omit [Fintype Y] in
private lemma output_positive {p : X → ℝ} {W : X → Y → ℝ} (hp : Prob p)
    (positive : ∀ x y, 0 < W x y) : ∀ y, 0 < out p W y := by
  have existsPositive : ∃ x, 0 < p x := by
    by_contra! none
    have nonpos : (∑ x, p x) ≤ 0 := sum_nonpos fun x _ => none x
    rw [hp.2] at nonpos
    norm_num at nonpos
  obtain ⟨x, hx⟩ := existsPositive
  intro y
  exact lt_of_lt_of_le (mul_pos hx (positive x y))
    (single_le_sum (f := fun z => p z * W z y)
      (fun z _ => mul_nonneg (hp.1 z) (positive z y).le) (mem_univ x))

/-- Every strictly positive finite stochastic channel has one positive optimal
output law and a complete actual-capacity KKT certificate. The maximizing input
is supplied by compactness, and positivity of its output is derived from the
channel. No uniqueness or full support of the input is assumed or asserted. -/
theorem positive_channel_certificate [Nonempty X] [Nonempty Y] (W : X → Y → ℝ)
    (rows : ∀ x, Prob (W x)) (positive : ∀ x y, 0 < W x y) :
    ∃! q : Y → ℝ, Prob q ∧ (∀ y, 0 < q y) ∧
      (∀ x, rowD q (W x) ≤ capacity W) ∧
      ∀ p : X → ℝ, Prob p → (information p W = capacity W ↔
        out p W = q ∧ ∀ x, 0 < p x → rowD q (W x) = capacity W) := by
  obtain ⟨p, hp, optimal⟩ := CapacityZero.capacity_attained W rows
  have output := output_positive hp positive
  have certificate := optimality_of_positive_output W rows p hp optimal output
  refine ⟨out p W, ⟨out_prob hp rows, output, certificate.1, certificate.2⟩, ?_⟩
  intro q hq
  exact ((hq.2.2.2 p hp).mp optimal).1.symm

end
end Extensions.ChannelOptimality
