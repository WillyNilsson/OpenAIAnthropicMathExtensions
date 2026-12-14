import Extensions.Endpoints
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
The zero-capacity endpoint for the actual finite-channel definitions in
`Extensions.Laws`, including unused output columns and priors with zero mass.

`rowD` is a real-valued expression with totalized division and logarithm.
Consequently its nonnegativity is used only after proving the required
support inclusion. No positivity of all transition probabilities is assumed.
All information quantities are in nats, and variances are in nats squared.
-/
namespace Extensions.CapacityZero
open Finset Real Laws Prescribe
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

private lemma rowD_self (q : Y → ℝ) : rowD q q = 0 := by
  unfold rowD
  apply sum_eq_zero
  intro y _
  by_cases h : q y = 0
  · simp [h]
  rw [div_self h, log_one, mul_zero]

private lemma kl_term_nonneg (v q : ℝ) (hv : 0 ≤ v) (hq : 0 ≤ q)
    (support : q = 0 → v = 0) : 0 ≤ v * log (v / q) - v + q := by
  by_cases hz : q = 0
  · simp [hz, support hz]
  have qp : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
  have h := mul_nonneg hq (Dispersion.phi_nonneg (v / q) (div_nonneg hv hq))
  unfold Dispersion.phi at h
  rw [mul_add, mul_sub, mul_one, ← mul_assoc, mul_div_cancel₀ _ qp.ne'] at h
  exact h

private lemma kl_term_pos (v q : ℝ) (hv : 0 ≤ v) (hq : 0 < q)
    (ne : v ≠ q) : 0 < v * log (v / q) - v + q := by
  rcases hv.eq_or_lt with z | a
  · rw [← z, zero_mul, sub_zero, zero_add]
    exact hq
  have g := log_lt_sub_one_of_pos (div_pos hq a)
    (show q / v ≠ 1 from fun eq => ne ((div_eq_one_iff_eq a.ne').mp eq).symm)
  rw [show q / v = (v / q)⁻¹ from by simp, log_inv] at g
  have f := mul_lt_mul_of_pos_left g a
  rw [inv_div, mul_sub v (q / v), mul_div_cancel₀ _ a.ne', mul_one] at f
  linarith

private lemma supported_kl {v q : Y → ℝ} (hv : Prob v) (hq : Prob q)
    (support : ∀ y, q y = 0 → v y = 0) :
    0 ≤ rowD q v ∧ (rowD q v = 0 ↔ v = q) := by
  have total : (∑ y, (v y * log (v y / q y) - v y + q y)) = rowD q v := by
    simp only [sum_add_distrib, sum_sub_distrib, hv.2, hq.2, sub_add_cancel, rowD]
  have nonneg : 0 ≤ rowD q v := by
    rw [← total]
    exact sum_nonneg fun y _ => kl_term_nonneg _ _ (hv.1 y) (hq.1 y) (support y)
  refine ⟨nonneg, ?_⟩
  constructor
  · intro zero
    by_contra ne
    obtain ⟨y, hy⟩ : ∃ y, v y ≠ q y := Function.ne_iff.mp ne
    have qp : 0 < q y := by
      by_cases hz : q y = 0
      · exact False.elim (hy ((support y hz).trans hz.symm))
      exact lt_of_le_of_ne (hq.1 y) (Ne.symm hz)
    have pos : 0 < ∑ j, (v j * log (v j / q j) - v j + q j) :=
      sum_pos' (fun j _ => kl_term_nonneg _ _ (hv.1 j) (hq.1 j) (support j))
        ⟨y, mem_univ y, kl_term_pos _ _ (hv.1 y) qp hy⟩
    rw [total, zero] at pos
    exact lt_irrefl _ pos
  · intro same
    rw [same]
    exact rowD_self q

private lemma active_row_support {p : X → ℝ} {W : X → Y → ℝ}
    (hp : Prob p) (rows : ∀ x, Prob (W x)) {x : X} (hx : 0 < p x) :
    ∀ y, out p W y = 0 → W x y = 0 := by
  intro y hy
  have lower : p x * W x y ≤ out p W y :=
    single_le_sum (f := fun z => p z * W z y)
      (fun z _ => mul_nonneg (hp.1 z) ((rows z).1 y)) (mem_univ x)
  rw [hy] at lower
  have zero : p x * W x y = 0 :=
    le_antisymm lower (mul_nonneg (hp.1 x) ((rows x).1 y))
  exact (mul_eq_zero.mp zero).resolve_left hx.ne'

private lemma weighted_row_nonneg {p : X → ℝ} {W : X → Y → ℝ}
    (hp : Prob p) (rows : ∀ x, Prob (W x)) (x : X) :
    0 ≤ p x * rowD (out p W) (W x) := by
  by_cases hz : p x = 0
  · simp [hz]
  have hx : 0 < p x := lt_of_le_of_ne (hp.1 x) (Ne.symm hz)
  exact mul_nonneg (hp.1 x)
    (supported_kl (rows x) (out_prob hp rows) (active_row_support hp rows hx)).1

/-- Actual mutual information is nonnegative, including zero transition
entries, inactive inputs and unused output columns. -/
theorem information_nonneg {p : X → ℝ} {W : X → Y → ℝ}
    (hp : Prob p) (rows : ∀ x, Prob (W x)) : 0 ≤ information p W := by
  exact sum_nonneg fun x _ => weighted_row_nonneg hp rows x

/-- Zero actual mutual information means that every row with positive
prior mass equals the actual output law. Rows of zero prior are unrestricted. -/
theorem information_zero_iff {p : X → ℝ} {W : X → Y → ℝ}
    (hp : Prob p) (rows : ∀ x, Prob (W x)) :
    information p W = 0 ↔ ∀ x, 0 < p x → W x = out p W := by
  constructor
  · intro zero x hx
    have lower : p x * rowD (out p W) (W x) ≤ information p W :=
      single_le_sum (fun z _ => weighted_row_nonneg hp rows z) (mem_univ x)
    rw [zero] at lower
    have rowzero : rowD (out p W) (W x) = 0 :=
      (mul_eq_zero.mp (le_antisymm lower (weighted_row_nonneg hp rows x))).resolve_left hx.ne'
    exact (supported_kl (rows x) (out_prob hp rows)
      (active_row_support hp rows hx)).2.mp rowzero
  · intro same
    apply sum_eq_zero
    intro x _
    by_cases hz : p x = 0
    · simp [hz]
    rw [same x (lt_of_le_of_ne (hp.1 x) (Ne.symm hz)), rowD_self, mul_zero]

private def uniformPrior (X : Type*) [Fintype X] (_x : X) : ℝ :=
  1 / Fintype.card X

private lemma uniform_positive [Nonempty X] (x : X) : 0 < uniformPrior X x := by
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  exact div_pos one_pos hn

private lemma uniform_prob [Nonempty X] : Prob (uniformPrior X) := by
  refine ⟨fun x => (uniform_positive x).le, ?_⟩
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [uniformPrior, sum_const, card_univ, nsmul_eq_mul]
  field_simp

omit [Fintype Y] in
private lemma constant_output {p : X → ℝ} {W : X → Y → ℝ} (hp : Prob p)
    (same : ∀ x z, W x = W z) (x : X) : out p W = W x := by
  funext y
  have cell (z : X) : W z y = W x y := congrFun (same z x) y
  simp only [out, cell, ← sum_mul, hp.2, one_mul]

private lemma constant_information {p : X → ℝ} {W : X → Y → ℝ}
    (hp : Prob p) (rows : ∀ x, Prob (W x))
    (same : ∀ x z, W x = W z) : information p W = 0 := by
  apply (information_zero_iff hp rows).mpr
  intro x _
  exact (constant_output hp same x).symm

/-- A finite stochastic channel has zero capacity exactly when all its rows
coincide. Capacity is the project's supremum over all actual probability priors;
no balanced-row, optimizer, rational-output or full-support premise is used. -/
theorem capacity_zero_iff [Nonempty X] [Nonempty Y] (W : X → Y → ℝ)
    (rows : ∀ x, Prob (W x)) :
    capacity W = 0 ↔ ∀ x z, W x = W z := by
  constructor
  · intro zero
    have hI : information (uniformPrior X) W = 0 :=
      le_antisymm ((Endpoints.information_le W rows uniform_prob).trans_eq zero)
        (information_nonneg uniform_prob rows)
    have same := (information_zero_iff uniform_prob rows).mp hI
    intro x z
    exact (same x (uniform_positive x)).trans (same z (uniform_positive z)).symm
  · intro same
    let : Nonempty {p : X → ℝ // Prob p} := ⟨⟨uniformPrior X, uniform_prob⟩⟩
    have allzero (p : {p : X → ℝ // Prob p}) : information p.val W = 0 :=
      constant_information p.property rows same
    unfold capacity
    simp_rw [allzero]
    simp

/-- Every prior is optimal at zero capacity and has the same actual output,
equal to any selected channel row. -/
theorem zero_capacity_priors [Nonempty X] [Nonempty Y] (W : X → Y → ℝ)
    (rows : ∀ x, Prob (W x)) (zero : capacity W = 0)
    (p : X → ℝ) (hp : Prob p) (x : X) :
    information p W = capacity W ∧ out p W = W x := by
  have same := (capacity_zero_iff W rows).mp zero
  exact ⟨(constant_information hp rows same).trans zero.symm, constant_output hp same x⟩

/-- Vanishing information forces the actual joint information variance to
vanish. This theorem concerns any input prior, rather than only an optimizer. -/
theorem zero_information_variance {p : X → ℝ} {W : X → Y → ℝ}
    (hp : Prob p) (rows : ∀ x, Prob (W x)) (zero : information p W = 0) :
    joint p W = 0 := by
  have same := (information_zero_iff hp rows).mp zero
  unfold joint
  rw [zero]
  apply sum_eq_zero
  intro x _
  by_cases hz : p x = 0
  · simp [hz]
  have roweq := same x (lt_of_le_of_ne (hp.1 x) (Ne.symm hz))
  have inner : (∑ y, W x y * (log (W x y / out p W y) - 0) ^ 2) = 0 := by
    apply sum_eq_zero
    intro y _
    rw [congrFun roweq y]
    by_cases hy : out p W y = 0
    · simp [hy]
    rw [div_self hy, log_one]
    simp
  rw [inner, mul_zero]

/-- The complete set of optimal information variances at zero capacity is the
singleton zero, with an actual probability prior supplying attainment. -/
theorem zero_capacity_possible_iff [Nonempty X] [Nonempty Y] (W : X → Y → ℝ)
    (rows : ∀ x, Prob (W x)) (zero : capacity W = 0) (v : ℝ) :
    possible W v ↔ v = 0 := by
  constructor
  · rintro ⟨p, hp, opt, rfl⟩
    exact zero_information_variance hp rows (opt.trans zero)
  · rintro rfl
    have opt : information (uniformPrior X) W = capacity W :=
      (zero_capacity_priors W rows zero (uniformPrior X) uniform_prob (Classical.choice
        (inferInstance : Nonempty X))).1
    exact ⟨uniformPrior X, uniform_prob, opt,
      zero_information_variance uniform_prob rows (opt.trans zero)⟩

private lemma center_supported {p : X → ℝ} {W : X → Y → ℝ}
    (hp : Prob p) (rows : ∀ x, Prob (W x)) (q : Y → ℝ)
    (support : ∀ y, q y = 0 → out p W y = 0) :
    information p W + rowD q (out p W) = ∑ x, p x * rowD q (W x) := by
  have cell : ∀ x y, p x * (W x y * log (W x y / out p W y)) +
      p x * W x y * log (out p W y / q y) =
      p x * (W x y * log (W x y / q y)) := by
    intro x y
    by_cases h : p x * W x y = 0
    · simp only [← mul_assoc, h, zero_mul, add_zero]
    have wn : W x y ≠ 0 := right_ne_zero_of_mul h
    have op : 0 < out p W y := lt_of_lt_of_le
      ((mul_nonneg (hp.1 x) ((rows x).1 y)).lt_of_ne (Ne.symm h))
      (single_le_sum (f := fun z => p z * W z y)
        (fun z _ => mul_nonneg (hp.1 z) ((rows z).1 y)) (mem_univ x))
    have qn : q y ≠ 0 := fun hz => op.ne' (support y hz)
    rw [log_div wn op.ne', log_div op.ne' qn, log_div wn qn]
    ring
  have eq : rowD q (out p W) = ∑ x, ∑ y, p x * W x y * log (out p W y / q y) := by
    rw [sum_comm]
    unfold rowD
    exact sum_congr rfl fun y _ => by rw [← sum_mul]; rfl
  rw [eq]
  unfold information rowD
  simp only [mul_sum, ← sum_add_distrib, cell]

private def midpoint (p r : X → ℝ) (x : X) := (p x + r x) / 2

private lemma midpoint_prob {p r : X → ℝ} (hp : Prob p) (hr : Prob r) :
    Prob (midpoint p r) := by
  constructor
  · intro x
    exact div_nonneg (add_nonneg (hp.1 x) (hr.1 x)) (by norm_num)
  simp only [midpoint, div_eq_mul_inv, ← sum_mul, sum_add_distrib, hp.2, hr.2]
  norm_num

omit [Fintype Y] in
private lemma midpoint_output (p r : X → ℝ) (W : X → Y → ℝ) (y : Y) :
    out (midpoint p r) W y = (out p W y + out r W y) / 2 := by
  unfold out midpoint
  calc
    _ = ∑ x, (p x * W x y + r x * W x y) / 2 :=
      sum_congr rfl fun x _ => by ring
    _ = _ := by simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]

/-- Any two priors that attain the actual channel capacity have exactly the
same output law. This is general optimizer uniqueness of the output, including
zero transition entries; existence or uniqueness of an optimal input is not
assumed or asserted. -/
theorem optimal_output_unique [Nonempty Y] (W : X → Y → ℝ)
    (rows : ∀ x, Prob (W x)) (p r : X → ℝ) (hp : Prob p) (hr : Prob r)
    (optp : information p W = capacity W) (optr : information r W = capacity W) :
    out p W = out r W := by
  have mp := midpoint_prob hp hr
  have sp : ∀ y, out (midpoint p r) W y = 0 → out p W y = 0 := by
    intro y hz
    rw [midpoint_output] at hz
    have a := (out_prob hp rows).1 y
    have b := (out_prob hr rows).1 y
    linarith
  have sr : ∀ y, out (midpoint p r) W y = 0 → out r W y = 0 := by
    intro y hz
    rw [midpoint_output] at hz
    have a := (out_prob hp rows).1 y
    have b := (out_prob hr rows).1 y
    linarith
  have cp := center_supported hp rows (out (midpoint p r) W) sp
  have cr := center_supported hr rows (out (midpoint p r) W) sr
  have average : information (midpoint p r) W =
      ((∑ x, p x * rowD (out (midpoint p r) W) (W x)) +
        ∑ x, r x * rowD (out (midpoint p r) W) (W x)) / 2 := by
    unfold information
    calc
      _ = ∑ x, (p x * rowD (out (midpoint p r) W) (W x) +
          r x * rowD (out (midpoint p r) W) (W x)) / 2 :=
        sum_congr rfl fun x _ => by unfold midpoint; ring
      _ = _ := by simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  rw [← cp, ← cr, optp, optr] at average
  have lp := supported_kl (out_prob hp rows) (out_prob mp rows) sp
  have lr := supported_kl (out_prob hr rows) (out_prob mp rows) sr
  have upper := Endpoints.information_le W rows mp
  have zp : rowD (out (midpoint p r) W) (out p W) = 0 := by
    linarith [lp.1, lr.1]
  have zr : rowD (out (midpoint p r) W) (out r W) = 0 := by
    linarith [lp.1, lr.1]
  exact (lp.2.mp zp).trans (lr.2.mp zr).symm

private def entropyExpression (W : X → Y → ℝ) (p : X → ℝ) : ℝ :=
  (∑ x, p x * ∑ y, W x y * log (W x y)) -
    ∑ y, out p W y * log (out p W y)

private lemma information_entropy {p : X → ℝ} {W : X → Y → ℝ}
    (hp : Prob p) (rows : ∀ x, Prob (W x)) :
    information p W = entropyExpression W p := by
  have h := center_supported hp rows (fun _ => 1) (by intro y hz; norm_num at hz)
  exact (eq_sub_of_add_eq h).trans (by simp [rowD, entropyExpression])

private lemma entropyExpression_continuous (W : X → Y → ℝ) :
    Continuous (entropyExpression W) := by
  have ho (y : Y) : Continuous (fun p : X → ℝ => out p W y) := by
    unfold out
    exact continuous_finsetSum _ (fun x _ => (continuous_apply x).mul continuous_const)
  unfold entropyExpression
  apply Continuous.sub
  · exact continuous_finsetSum _ (fun x _ => (continuous_apply x).mul continuous_const)
  exact continuous_finsetSum _ (fun y _ => (ho y).mul_log)

/-- The supremum defining capacity is attained by an actual probability prior
for every finite stochastic channel. Continuity is established through the
entropy expression, so zero transitions and zero output masses are included. -/
theorem capacity_attained [Nonempty X] [Nonempty Y] (W : X → Y → ℝ)
    (rows : ∀ x, Prob (W x)) :
    ∃ p : X → ℝ, Prob p ∧ information p W = capacity W := by
  have compact : IsCompact {p : X → ℝ | Prob p} :=
    isCompact_stdSimplex ℝ X
  have nonempty : Set.Nonempty {p : X → ℝ | Prob p} := ⟨uniformPrior X, uniform_prob⟩
  obtain ⟨p, hp, maximum⟩ := compact.exists_isMaxOn nonempty
    (entropyExpression_continuous W).continuousOn
  let : Nonempty {p : X → ℝ // Prob p} := ⟨⟨p, hp⟩⟩
  have upper (r : {p : X → ℝ // Prob p}) : information r.val W ≤ information p W := by
    rw [information_entropy r.property rows, information_entropy hp rows]
    exact maximum r.property
  refine ⟨p, hp, le_antisymm (Endpoints.information_le W rows hp) ?_⟩
  exact ciSup_le upper

/-- Every finite channel has exactly one capacity-achieving output law. The
input maximizer need not be unique. This includes output coordinates that are
identically unused; their value is zero. -/
theorem optimal_output_exists_unique [Nonempty X] [Nonempty Y] (W : X → Y → ℝ)
    (rows : ∀ x, Prob (W x)) :
    ∃! q : Y → ℝ, ∃ p : X → ℝ, Prob p ∧ information p W = capacity W ∧ out p W = q := by
  obtain ⟨p, hp, opt⟩ := capacity_attained W rows
  refine ⟨out p W, ⟨p, hp, opt, rfl⟩, ?_⟩
  rintro q ⟨r, hr, ropt, rout⟩
  exact rout.symm.trans (optimal_output_unique W rows r p hr hp ropt opt)

/-- At zero capacity a rational channel has one rational output law, for all
real input priors. All priors are optimal and their information variance is
zero. This is the actual-channel endpoint excluded from the positive-capacity
number-field construction. -/
theorem rational_zero_capacity [Nonempty X] [Nonempty Y] (W : X → Y → ℚ)
    (rows : ∀ x, Prob (Endpoints.castW W x))
    (zero : capacity (Endpoints.castW W) = 0) :
    ∃! q : Y → ℚ, Prob (Endpoints.lift q) ∧ (∀ x, W x = q) ∧
      ∀ p : X → ℝ, Prob p →
        information p (Endpoints.castW W) = 0 ∧
        out p (Endpoints.castW W) = Endpoints.lift q ∧
        joint p (Endpoints.castW W) = 0 := by
  let x : X := Classical.choice (inferInstance : Nonempty X)
  have same := (capacity_zero_iff (Endpoints.castW W) rows).mp zero
  refine ⟨W x, ?_, ?_⟩
  · refine ⟨rows x, ?_, ?_⟩
    · intro z
      funext y
      have h := congrFun (same z x) y
      change (W z y : ℝ) = (W x y : ℝ) at h
      exact_mod_cast h
    intro p hp
    have opt := zero_capacity_priors (Endpoints.castW W) rows zero p hp x
    have iz := opt.1.trans zero
    exact ⟨iz, opt.2, zero_information_variance hp rows iz⟩
  intro q hq
  exact (hq.2.1 x).symm

private lemma prob_nonempty {p : X → ℝ} (hp : Prob p) : Nonempty X := by
  classical
  by_cases hn : Nonempty X
  · exact hn
  let : IsEmpty X := ⟨fun x => hn ⟨x⟩⟩
  have h := hp.2
  simp at h

/-- Complete endpoint of the existing rational-channel variance-interval
classification: at exponentiated capacity one, the interval is exactly {0},
both with zero transitions allowed and with every transition strictly positive. -/
theorem zero_capacity_interval (u v : ℝ) (ordered : u ≤ v) (positive : Bool) :
    Endpoints.Realizes 1 u v positive ↔ u = 0 ∧ v = 0 := by
  constructor
  · rintro ⟨S, T, hs, ht, hn, W, q, rows, _, _, cap, _, interval⟩
    let : Fintype S := hs
    let : Fintype T := ht
    let : Nonempty T := hn
    have low := (interval u).mpr ⟨le_rfl, ordered⟩
    have high := (interval v).mpr ⟨ordered, le_rfl⟩
    have ns : Nonempty S := by
      obtain ⟨p, hp, _, _⟩ := low
      exact prob_nonempty hp
    let : Nonempty S := ns
    have zero : capacity (Endpoints.castW W) = 0 := by simpa using cap
    exact ⟨(zero_capacity_possible_iff _ rows zero u).mp low,
      (zero_capacity_possible_iff _ rows zero v).mp high⟩
  · rintro ⟨rfl, rfl⟩
    let W : Unit → Unit → ℚ := fun _ _ => 1
    have rows : ∀ x, Prob (Endpoints.castW W x) := by
      intro x
      constructor
      · intro y
        norm_num [Endpoints.castW, W]
      simp [Endpoints.castW, W]
    have zero : capacity (Endpoints.castW W) = 0 :=
      (capacity_zero_iff _ rows).mpr (by intro x z; rfl)
    refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, W,
      fun _ => 1, rows, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ x y
      norm_num [Endpoints.castW, W]
    · intro y
      norm_num
    · simpa using zero
    · intro p hp _
      exact (zero_capacity_priors _ rows zero p hp ()).2
    intro w
    rw [zero_capacity_possible_iff _ rows zero w]
    constructor
    · rintro rfl
      exact ⟨le_rfl, le_rfl⟩
    intro hw
    exact le_antisymm hw.2 hw.1

end
end Extensions.CapacityZero
