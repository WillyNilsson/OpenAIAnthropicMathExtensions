import Extensions.PositiveFloor
import Extensions.ChannelPolytope
import Mathlib.Algebra.Order.Floor.Semiring

/-! Rational constructions for the sharp variance floor.

This continues the analytic checkpoint in `Extensions.PositiveFloor`.
The grid construction is the one stated in `notes/laws.tex`: adjacent
centered two-point laws are mixed to achieve an exact rational exponential
moment. Four atom indices retain the two copies of the shared lower node;
there are at most three distinct likelihood-ratio values.

Mathematical and technical work: ChatGPT. Research direction and orchestration:
Willy Nilsson.
-/

namespace Extensions.PositiveFloorRealization
open Finset Real Laws
noncomputable section

/-- Exact rational exponential moment at a logarithmic grid point. -/
def gridMoment (k m : ℕ) (r : ℚ) : ℚ :=
  ((m : ℚ) * r ^ k + (k : ℚ) / r ^ m) / ((k : ℚ) + m)

/-- Weight of the lower of two adjacent grid laws. -/
def gridWeight (k m : ℕ) (r B : ℚ) : ℚ :=
  (gridMoment k (m + 1) r - B) /
    (gridMoment k (m + 1) r - gridMoment k m r)

private def nodeMass (k m : ℕ) : Bool → ℚ
  | true => (m : ℚ) / ((k : ℚ) + m)
  | false => (k : ℚ) / ((k : ℚ) + m)

private def nodeRatio (B r : ℚ) (k m : ℕ) : Bool → ℚ
  | true => B / r ^ k
  | false => B * r ^ m

private def layer (m : ℕ) : Bool → ℕ
  | true => m
  | false => m + 1

private def mixing (θ : ℚ) : Bool → ℚ
  | true => θ
  | false => 1 - θ

private theorem node_unit (k m : ℕ) (hk : 0 < k) :
    (∑ b, nodeMass k m b) = 1 := by
  have hd : (0 : ℚ) < (k : ℚ) + m := by positivity
  calc
    _ = ((k : ℚ) + m) / ((k : ℚ) + m) := by
      simp only [Fintype.sum_bool, nodeMass]
      ring
    _ = 1 := div_self hd.ne'

private theorem node_nonneg (k m : ℕ) (hk : 0 < k) (b : Bool) :
    0 ≤ nodeMass k m b := by
  cases b <;> dsimp [nodeMass] <;> positivity

private theorem node_positive (B r : ℚ) (k m : ℕ)
    (hB : 0 < B) (hr : 0 < r) (b : Bool) :
    0 < nodeRatio B r k m b := by
  cases b <;> dsimp [nodeRatio] <;> positivity

private theorem node_reciprocal (B r : ℚ) (k m : ℕ)
    (hB : 0 < B) (hr : 0 < r) (hk : 0 < k) :
    (∑ b, nodeMass k m b / nodeRatio B r k m b) = gridMoment k m r / B := by
  have hd : (0 : ℚ) < (k : ℚ) + m := by positivity
  simp only [Fintype.sum_bool, nodeMass, nodeRatio, gridMoment]
  field_simp [hB.ne', hr.ne', hd.ne']

private theorem node_log (B r : ℚ) (k m : ℕ)
    (hB : 0 < B) (hr : 0 < r) (b : Bool) :
    log (nodeRatio B r k m b : ℝ) - log (B : ℝ) =
      if b then -(k : ℝ) * log (r : ℝ) else (m : ℝ) * log (r : ℝ) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  cases b
  · simp only [nodeRatio, Bool.false_eq_true, if_false, Rat.cast_mul, Rat.cast_pow]
    rw [log_mul hBr.ne' (pow_ne_zero _ hrr.ne'), log_pow]
    ring
  · simp only [nodeRatio, if_true, Rat.cast_div, Rat.cast_pow]
    rw [log_div hBr.ne' (pow_ne_zero _ hrr.ne'), log_pow]
    ring

private theorem node_moments (B r : ℚ) (k m : ℕ)
    (hB : 0 < B) (hr : 0 < r) (hk : 0 < k) :
    (∑ b, (nodeMass k m b : ℝ) * log (nodeRatio B r k m b : ℝ)) = log (B : ℝ) ∧
    (∑ b, (nodeMass k m b : ℝ) *
      (log (nodeRatio B r k m b : ℝ) - log (B : ℝ)) ^ 2) =
      (k : ℝ) * m * log (r : ℝ) ^ 2 := by
  have hd : (0 : ℝ) < (k : ℝ) + m := by positivity
  have hlog (b : Bool) : log (nodeRatio B r k m b : ℝ) = log (B : ℝ) +
      (if b then -(k : ℝ) * log (r : ℝ) else (m : ℝ) * log (r : ℝ)) := by
    linarith [node_log B r k m hB hr b]
  constructor
  · simp only [hlog, Fintype.sum_bool, nodeMass, Bool.false_eq_true, if_false, if_true]
    push_cast
    field_simp [hd.ne']
    ring
  · simp only [node_log B r k m hB hr, Fintype.sum_bool, nodeMass,
      Bool.false_eq_true, if_false, if_true]
    push_cast
    field_simp [hd.ne']

private theorem weight_properties (B r : ℚ) (k m : ℕ)
    (hlow : gridMoment k m r ≤ B) (hhigh : B ≤ gridMoment k (m + 1) r)
    (hgap : gridMoment k m r < gridMoment k (m + 1) r) :
    0 ≤ gridWeight k m r B ∧ gridWeight k m r B ≤ 1 ∧
      gridWeight k m r B * gridMoment k m r +
        (1 - gridWeight k m r B) * gridMoment k (m + 1) r = B := by
  have hd := sub_pos.mpr hgap
  refine ⟨div_nonneg (sub_nonneg.mpr hhigh) hd.le, ?_, ?_⟩
  · exact (div_le_one hd).mpr (by linarith)
  · unfold gridWeight
    field_simp [hd.ne']
    ring

private def rawMass (k m : ℕ) (θ : ℚ) (z : Bool × Bool) : ℚ :=
  mixing θ z.1 * nodeMass k (layer m z.1) z.2

private def rawRatio (B r : ℚ) (k m : ℕ) (z : Bool × Bool) : ℚ :=
  nodeRatio B r k (layer m z.1) z.2

private theorem raw_unit (k m : ℕ) (θ : ℚ) (hk : 0 < k) :
    (∑ z, rawMass k m θ z) = 1 := by
  simp only [rawMass, Fintype.sum_prod_type, ← mul_sum, node_unit k _ hk,
    mul_one, Fintype.sum_bool, mixing]
  ring

private theorem raw_full (B r : ℚ) (k m : ℕ) (θ : ℚ)
    (hB : 0 < B) (hr : 0 < r) (hk : 0 < k)
    (hmean : θ * gridMoment k m r + (1 - θ) * gridMoment k (m + 1) r = B) :
    (∑ z, rawMass k m θ z / rawRatio B r k m z) = 1 := by
  simp only [rawMass, rawRatio, Fintype.sum_prod_type, mul_div_assoc, ← mul_sum,
    node_reciprocal B r k _ hB hr hk, Fintype.sum_bool, layer, mixing]
  calc
    _ = (θ * gridMoment k m r + (1 - θ) * gridMoment k (m + 1) r) / B := by ring
    _ = 1 := by rw [hmean, div_self hB.ne']

private def gridLaw (B r : ℚ) (k m : ℕ) (hB : 0 < B) (hr : 0 < r) (hk : 0 < k)
    (hlow : gridMoment k m r ≤ B) (hhigh : B ≤ gridMoment k (m + 1) r)
    (hgap : gridMoment k m r < gridMoment k (m + 1) r) : Law (Bool × Bool) where
  p := rawMass k m (gridWeight k m r B)
  r := rawRatio B r k m
  nonneg := by
    intro z
    have hθ := weight_properties B r k m hlow hhigh hgap
    apply mul_nonneg _ (node_nonneg k _ hk z.2)
    cases z.1
    · exact sub_nonneg.mpr hθ.2.1
    · exact hθ.1
  unit := raw_unit k m _ hk
  pos := fun z => node_positive B r k _ hB hr z.2
  fit := (raw_full B r k m _ hB hr hk
    (weight_properties B r k m hlow hhigh hgap).2.2).le

private theorem raw_moments (B r : ℚ) (k m : ℕ) (θ : ℚ)
    (hB : 0 < B) (hr : 0 < r) (hk : 0 < k) :
    (∑ z, (rawMass k m θ z : ℝ) * log (rawRatio B r k m z : ℝ)) = log (B : ℝ) ∧
    (∑ z, (rawMass k m θ z : ℝ) *
      (log (rawRatio B r k m z : ℝ) - log (B : ℝ)) ^ 2) =
      (k : ℝ) * log (r : ℝ) ^ 2 *
        ((θ : ℝ) * m + (1 - θ) * ((m : ℝ) + 1)) := by
  have hm := fun n => node_moments B r k n hB hr hk
  constructor
  · simp only [rawMass, rawRatio, Fintype.sum_prod_type, Rat.cast_mul, mul_assoc,
      ← mul_sum, fun n => (hm n).1, Fintype.sum_bool, mixing]
    push_cast
    ring
  · simp only [rawMass, rawRatio, Fintype.sum_prod_type, Rat.cast_mul, mul_assoc,
      ← mul_sum, fun n => (hm n).2, Fintype.sum_bool, mixing, layer]
    push_cast
    ring

private theorem raw_upper (B r : ℚ) (k m : ℕ) (hB : 0 < B) (hr : 1 < r)
    (z : Bool × Bool) :
    log (B : ℝ) - log (rawRatio B r k m z : ℝ) ≤ (k : ℝ) * log (r : ℝ) := by
  have hrr : (1 : ℝ) < r := by exact_mod_cast hr
  have hδ := log_pos hrr
  have h := node_log B r k (layer m z.1) hB (zero_lt_one.trans hr) z.2
  change log (B : ℝ) - log (nodeRatio B r k (layer m z.1) z.2 : ℝ) ≤ _
  cases hb : z.2
  · simp only [hb, Bool.false_eq_true, if_false] at h
    have hnon := mul_nonneg (Nat.cast_nonneg (layer m z.1) : (0 : ℝ) ≤ _) hδ.le
    have hk := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ _) hδ.le
    linarith
  · simp only [hb, if_true] at h
    linarith

/-- Exact rational interpolation of two adjacent logarithmic grid laws.
The hypotheses are explicit rational bracketing inequalities. The conclusion
constructs the law, proves its exact log mean and reciprocal normalization,
and bounds its variance between the adjacent grid variances. It includes the
boundary case `m = 0`. Selection of arbitrarily fine grids and realization by
actual positive rational channels are separate obligations. -/
theorem grid_law (B r : ℚ) (k m : ℕ) (hB : 1 < B) (hr : 1 < r) (hk : 0 < k)
    (hlow : gridMoment k m r ≤ B) (hhigh : B ≤ gridMoment k (m + 1) r)
    (hgap : gridMoment k m r < gridMoment k (m + 1) r) :
    ∃ ℓ : Law (Bool × Bool),
      ℓ.mean = log (B : ℝ) ∧ (∑ i, ℓ.p i / ℓ.r i) = 1 ∧
      (k : ℝ) * m * log (r : ℝ) ^ 2 ≤ Prescribe.variance ℓ (log (B : ℝ)) ∧
      Prescribe.variance ℓ (log (B : ℝ)) ≤
        (k : ℝ) * ((m : ℝ) + 1) * log (r : ℝ) ^ 2 ∧
      ∀ i, log (B : ℝ) - log (ℓ.r i : ℝ) ≤ (k : ℝ) * log (r : ℝ) := by
  have hBp := zero_lt_one.trans hB
  have hrp := zero_lt_one.trans hr
  let θ := gridWeight k m r B
  have hθ := weight_properties B r k m hlow hhigh hgap
  have hθ0 : (0 : ℝ) ≤ θ := by exact_mod_cast hθ.1
  have hθ1 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ.2.1
  let ℓ := gridLaw B r k m hBp hrp hk hlow hhigh hgap
  have hm := raw_moments B r k m θ hBp hrp hk
  have hv : Prescribe.variance ℓ (log (B : ℝ)) =
      (k : ℝ) * log (r : ℝ) ^ 2 *
        ((θ : ℝ) * m + (1 - θ) * ((m : ℝ) + 1)) := hm.2
  have hn : (0 : ℝ) ≤ (k : ℝ) * log (r : ℝ) ^ 2 := by positivity
  refine ⟨ℓ, hm.1, raw_full B r k m θ hBp hrp hk hθ.2.2, ?_, ?_, ?_⟩
  · rw [hv]
    have hb : (m : ℝ) ≤ (θ : ℝ) * m + (1 - θ) * ((m : ℝ) + 1) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hb hn]
  · rw [hv]
    have hb : (θ : ℝ) * m + (1 - θ) * ((m : ℝ) + 1) ≤ (m : ℝ) + 1 := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hb hn]
  · exact raw_upper B r k m hBp hr

/-- A full rational likelihood law is carried by an actual strictly positive
cyclic channel, with its capacity, optimal prior and rational uniform output
all explicit. Every real likelihood statistic is preserved. -/
theorem realize_full_law {I : Type} [Fintype I] (ℓ : Law I) (C : ℝ)
    (hmean : ℓ.mean = C) (hfull : (∑ i, ℓ.p i / ℓ.r i) = 1) :
    ∃ (n : ℕ) (_hn : NeZero n) (w : Unit → Fin n → ℚ) (p : Unit × Fin n → ℝ),
      (∀ x, Prob (Law.channel w x)) ∧ (∀ x y, 0 < Law.channel w x y) ∧
      Prob p ∧ capacity (Law.channel w) = C ∧
      information p (Law.channel w) = C ∧ out p (Law.channel w) = Law.uniform n ∧
      ∀ g : ℝ → ℝ, ChannelPolytope.statistic (Law.channel w) p g =
        ∑ i, (ℓ.p i : ℝ) * g (ℓ.r i : ℝ) := by
  obtain ⟨n, hn, w, carry, hcap, centered, mixtures⟩ :=
    Law.realization (fun _ : Unit => ℓ) (fun _ => hmean)
  let : NeZero n := hn
  let u : Unit → ℝ := fun _ => 1
  have hu : Prob u := by constructor <;> simp [u]
  obtain ⟨hp, hopt, hmix⟩ := mixtures u hu
  let p := Law.prior n u
  have hmixed : Law.mixed p = u := hmix
  have hout : out p (Law.channel w) = Law.uniform n := (centered p hp).mp hopt
  have rows : ∀ x, Prob (Law.channel w x) := by
    intro x
    refine ⟨fun y => (carry x.1).prob.1 (y + x.2), ?_⟩
    exact (Fintype.sum_equiv (Equiv.addRight x.2) _ (fun j => (w x.1 j : ℝ))
      (fun _ => rfl)).trans (carry x.1).prob.2
  refine ⟨n, hn, w, p, rows, ?_, hp, hcap, hopt, hout, ?_⟩
  · intro x y
    unfold Law.channel
    exact_mod_cast Prescribe.full_row (carry x.1) hfull (y + x.2)
  · intro g
    have htest := Law.mixture carry p g
    unfold ChannelPolytope.statistic
    rw [hout]
    simpa only [Law.uniform, one_div, div_inv_eq_mul, mul_comm (n : ℝ), hmixed,
      Fintype.sum_unique, u, one_mul] using htest

private theorem support_from_statistics {X Y I : Type}
    [Fintype X] [Fintype Y] [Fintype I]
    (p : X → ℝ) (W : X → Y → ℝ) (ℓ : Law I) (C U : ℝ)
    (hp : Prob p) (hW : ∀ x y, 0 < W x y)
    (htest : ∀ g : ℝ → ℝ, ChannelPolytope.statistic W p g =
      ∑ i, (ℓ.p i : ℝ) * g (ℓ.r i : ℝ))
    (hbound : ∀ i, C - log (ℓ.r i : ℝ) ≤ U) :
    ∀ x y, 0 < p x → C - log (W x y / out p W y) ≤ U := by
  classical
  let g : ℝ → ℝ := fun r => if C - log r ≤ U then 0 else 1
  have hg (r : ℝ) : 0 ≤ g r := by unfold g; split <;> norm_num
  have hz : ChannelPolytope.statistic W p g = 0 := by
    rw [htest]
    apply sum_eq_zero
    intro i _
    dsimp [g]
    rw [if_pos (hbound i), mul_zero]
  intro x y hx
  by_contra hn
  have hcell : 0 < W x y * g (W x y / out p W y) := by
    simp only [g, if_neg hn, mul_one]
    exact hW x y
  have hrow : 0 < ∑ j, W x j * g (W x j / out p W j) :=
    hcell.trans_le (single_le_sum
      (fun j _ => mul_nonneg (hW x j).le (hg (W x j / out p W j))) (mem_univ y))
  have htotal : 0 < ChannelPolytope.statistic W p g :=
    (mul_pos hx hrow).trans_le (single_le_sum (fun i _ => mul_nonneg (hp.1 i)
      (sum_nonneg (fun j _ => mul_nonneg (hW i j).le (hg (W i j / out p W j)))))
        (mem_univ x))
  rw [hz] at htotal
  exact lt_irrefl _ htotal

/-- The exact rational grid mixture is carried by an actual strictly positive
finite rational channel at capacity `log B`. Its actual output is the rational
uniform distribution, and its actual information variance and support obey
the grid bounds. This theorem still takes the exact bracketing inequalities
as hypotheses; arbitrarily fine grid selection is a separate step. -/
theorem grid_channel (B r : ℚ) (k m : ℕ) (hB : 1 < B) (hr : 1 < r) (hk : 0 < k)
    (hlow : gridMoment k m r ≤ B) (hhigh : B ≤ gridMoment k (m + 1) r)
    (hgap : gridMoment k m r < gridMoment k (m + 1) r) :
    ∃ (n : ℕ) (_hn : NeZero n) (w : Unit → Fin n → ℚ) (p : Unit × Fin n → ℝ),
      (∀ x, Prob (Law.channel w x)) ∧ (∀ x y, 0 < Law.channel w x y) ∧
      Prob p ∧ capacity (Law.channel w) = log (B : ℝ) ∧
      information p (Law.channel w) = capacity (Law.channel w) ∧
      out p (Law.channel w) = Law.uniform n ∧
      (k : ℝ) * m * log (r : ℝ) ^ 2 ≤ Prescribe.joint p (Law.channel w) ∧
      Prescribe.joint p (Law.channel w) ≤ (k : ℝ) * ((m : ℝ) + 1) * log (r : ℝ) ^ 2 ∧
      ∀ x y, 0 < p x →
        log (B : ℝ) - log (Law.channel w x y / out p (Law.channel w) y) ≤
          (k : ℝ) * log (r : ℝ) := by
  obtain ⟨ℓ, hm, hf, hlo, hhi, hu⟩ := grid_law B r k m hB hr hk hlow hhigh hgap
  obtain ⟨n, hn, w, p, rows, positive, hp, hcap, hopt, hout, htest⟩ :=
    realize_full_law ℓ (log (B : ℝ)) hm hf
  let : NeZero n := hn
  have hv : Prescribe.joint p (Law.channel w) = Prescribe.variance ℓ (log (B : ℝ)) := by
    unfold Prescribe.joint
    rw [hopt]
    exact htest (fun r => (log r - log (B : ℝ)) ^ 2)
  refine ⟨n, hn, w, p, rows, positive, hp, hcap, hopt.trans hcap.symm, hout, ?_, ?_, ?_⟩
  · rwa [hv]
  · rwa [hv]
  · exact support_from_statistics p (Law.channel w) ℓ (log (B : ℝ))
      ((k : ℝ) * log (r : ℝ)) hp positive htest hu

private theorem grid_moment_eq_envelope (r : ℚ) (k m : ℕ) (hr : 1 < r) (hk : 0 < k) :
    (gridMoment k m r : ℝ) =
      PositiveFloor.envelope ((k : ℝ) * log (r : ℝ)) ((m : ℝ) * log (r : ℝ)) := by
  have hrR : (1 : ℝ) < r := by exact_mod_cast hr
  have hrp : (0 : ℝ) < r := zero_lt_one.trans hrR
  have hδ : 0 < log (r : ℝ) := log_pos hrR
  have hd : (0 : ℝ) < (k : ℝ) + m := by positivity
  unfold gridMoment PositiveFloor.envelope
  push_cast
  rw [exp_nat_mul, exp_log hrp, exp_neg, exp_nat_mul, exp_log hrp]
  field_simp [hrp.ne', hδ.ne', hd.ne']

private theorem envelope_continuous_left (L t : ℝ) (hden : L + t ≠ 0) :
    ContinuousAt (fun u : ℝ => PositiveFloor.envelope u t) L := by
  unfold PositiveFloor.envelope
  exact (((continuous_const.mul Real.continuous_exp).add
    (continuous_id.mul continuous_const)).continuousAt).div
      (continuous_id.add continuous_const).continuousAt hden

private theorem joint_eq_centered_spectral {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (W : X → Y → ℝ) (hopt : information p W = capacity W) :
    (∑ z, PositiveFloor.jointMass p W z * PositiveFloor.negativeInformation p W z ^ 2) =
      Prescribe.joint p W := by
  unfold Prescribe.joint
  rw [hopt]
  simp only [PositiveFloor.jointMass, PositiveFloor.negativeInformation,
    Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

/-- End-to-end rational-channel sharpness. For every positive tolerance,
construct an actual strictly positive rational finite channel at capacity
`log B`, with rational uniform optimal output, obeying the prescribed
likelihood-loss cutoff and having actual variance in `[L*v,L*v+ε)`.
The positive root is the one appearing in the analytic floor. No rationality
of its exponentials or of `v/L` is needed for approximation. -/
theorem sharp_rational_approximation (B : ℚ) (L v ε : ℝ)
    (hB : 1 < B) (hL : log (B : ℝ) < L) (hv : 0 < v)
    (hroot : PositiveFloor.envelope L v = (B : ℝ)) (hε : 0 < ε) :
    ∃ (n : ℕ) (_hn : NeZero n) (w : Unit → Fin n → ℚ) (p : Unit × Fin n → ℝ),
      (∀ x, Prob (Law.channel w x)) ∧ (∀ x y, 0 < Law.channel w x y) ∧
      Prob p ∧ capacity (Law.channel w) = log (B : ℝ) ∧
      information p (Law.channel w) = capacity (Law.channel w) ∧
      out p (Law.channel w) = Law.uniform n ∧
      L * v ≤ Prescribe.joint p (Law.channel w) ∧
      Prescribe.joint p (Law.channel w) < L * v + ε ∧
      ∀ x y, 0 < p x →
        log (B : ℝ) - log (Law.channel w x y / out p (Law.channel w) y) ≤ L := by
  have hBR : (1 : ℝ) < B := by exact_mod_cast hB
  have hBp : (0 : ℝ) < B := zero_lt_one.trans hBR
  have hlogB : 0 < log (B : ℝ) := log_pos hBR
  have hLp : 0 < L := hlogB.trans hL
  let η := ε / (4 * L)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηeq : L * η = ε / 4 := by dsimp [η]; field_simp [hLp.ne']
  have hright : (B : ℝ) < PositiveFloor.envelope L (v + η) := by
    rw [← hroot]
    exact PositiveFloor.envelope_strictMono hLp hv.le
      (by positivity : 0 ≤ v + η) (by linarith)
  have hcont := envelope_continuous_left L (v + η) (by positivity)
  obtain ⟨d, hd, hnear⟩ := Metric.eventually_nhds_iff.mp
    (continuousAt_const.eventually_lt hcont hright)
  let κ := min (d / 2) ((L - log (B : ℝ)) / 2)
  have hκ : 0 < κ := lt_min (half_pos hd) (half_pos (sub_pos.mpr hL))
  have hκd : κ < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hκL : κ < L - log (B : ℝ) :=
    (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hL))
  obtain ⟨k, hkbig⟩ := exists_nat_gt (L / η)
  have hkR : (0 : ℝ) < k := (div_pos hLp hη).trans hkbig
  have hk : 0 < k := by exact_mod_cast hkR
  have hmesh : L / k < η := by
    apply (div_lt_iff₀ hkR).mpr
    have h := (div_lt_iff₀ hη).mp hkbig
    nlinarith
  have hinterval : exp ((L - κ) / k) < exp (L / k) :=
    exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hkR)
  obtain ⟨r, hrlo, hrhi⟩ := exists_rat_btwn hinterval
  have hrR : (1 : ℝ) < r :=
    (one_lt_exp_iff.mpr (div_pos (by linarith) hkR)).trans hrlo
  have hr : (1 : ℚ) < r := by exact_mod_cast hrR
  have hrp : (0 : ℝ) < r := zero_lt_one.trans hrR
  let δ := log (r : ℝ)
  let u := (k : ℝ) * δ
  have hδ : 0 < δ := log_pos hrR
  have hδlo : (L - κ) / k < δ := (lt_log_iff_exp_lt hrp).mpr hrlo
  have hδhi : δ < L / k := (log_lt_iff_lt_exp hrp).mpr hrhi
  have hδsmall : δ < η := hδhi.trans hmesh
  have hulow : L - κ < u := by
    have h := mul_lt_mul_of_pos_left hδlo hkR
    simpa only [mul_div_cancel₀ _ hkR.ne'] using h
  have huL : u < L := by
    have h := mul_lt_mul_of_pos_left hδhi hkR
    simpa only [mul_div_cancel₀ _ hkR.ne'] using h
  have huB : log (B : ℝ) < u := by linarith
  have hup : 0 < u := hlogB.trans huB
  have hdist : dist u L < d := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr huL)]
    linarith
  have hright_u : (B : ℝ) < PositiveFloor.envelope u (v + η) := hnear hdist
  obtain ⟨v_u, ⟨hvu, huroot⟩, _⟩ := PositiveFloor.root_exists_unique u (B : ℝ) hup hBR
    ((log_lt_iff_lt_exp hBp).mp huB)
  have hvu_upper : v_u < v + η := by
    by_contra hn
    have h := (PositiveFloor.envelope_strictMono hup).monotoneOn
      (by positivity : 0 ≤ v + η) hvu.le (le_of_not_gt hn)
    rw [huroot] at h
    exact (not_le_of_gt hright_u) h
  let m := ⌊v_u / δ⌋₊
  have hmlo : (m : ℝ) * δ ≤ v_u := by
    have h := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hvu.le hδ.le)) hδ.le
    simpa only [div_mul_cancel₀ _ hδ.ne'] using h
  have hmhi : v_u < ((m : ℝ) + 1) * δ := by
    have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (v_u / δ)) hδ
    simpa only [div_mul_cancel₀ _ hδ.ne'] using h
  have helo : (gridMoment k m r : ℝ) = PositiveFloor.envelope u ((m : ℝ) * δ) :=
    grid_moment_eq_envelope r k m hr hk
  have hehi : (gridMoment k (m + 1) r : ℝ) =
      PositiveFloor.envelope u (((m : ℝ) + 1) * δ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using grid_moment_eq_envelope r k (m + 1) hr hk
  have hloR : (gridMoment k m r : ℝ) ≤ B := by
    rw [helo, ← huroot]
    exact (PositiveFloor.envelope_strictMono hup).monotoneOn
      (by positivity : 0 ≤ (m : ℝ) * δ) hvu.le hmlo
  have hhiR : (B : ℝ) < gridMoment k (m + 1) r := by
    rw [hehi, ← huroot]
    exact PositiveFloor.envelope_strictMono hup hvu.le
      (by positivity : 0 ≤ ((m : ℝ) + 1) * δ) hmhi
  have hloQ : gridMoment k m r ≤ B := by exact_mod_cast hloR
  have hhiQ : B ≤ gridMoment k (m + 1) r := by exact_mod_cast hhiR.le
  have hgapQ : gridMoment k m r < gridMoment k (m + 1) r := by
    exact_mod_cast hloR.trans_lt hhiR
  obtain ⟨n, hn, w, p, rows, positive, hp, hcap, hopt, hout, _, hvariance, hcut⟩ :=
    grid_channel B r k m hB hr hk hloQ hhiQ hgapQ
  let : NeZero n := hn
  have hcutL : ∀ x y, 0 < p x →
      log (B : ℝ) - log (Law.channel w x y / out p (Law.channel w) y) ≤ L := by
    intro x y hx
    exact (hcut x y hx).trans huL.le
  have hupper : Prescribe.joint p (Law.channel w) < L * v + ε := by
    calc
      _ ≤ u * (((m : ℝ) + 1) * δ) := by
        convert hvariance using 1
        dsimp [u, δ]
        ring
      _ ≤ u * (v_u + δ) := mul_le_mul_of_nonneg_left (by linarith) hup.le
      _ < u * (v + η + δ) := mul_lt_mul_of_pos_left (by linarith) hup
      _ ≤ L * (v + η + δ) := mul_le_mul_of_nonneg_right huL.le (by positivity)
      _ < _ := by nlinarith [mul_lt_mul_of_pos_left hδsmall hLp]
  obtain ⟨_, v₀, hv₀, _⟩ := PositiveFloor.channel_floor p (Law.channel w) L hp rows hopt
    (by rw [hcap]; exact hlogB) (fun x _ y => positive x y) (by
      intro x y hx
      rw [hcap]
      exact hcutL x y hx)
  have hroot₀ := hv₀.2.1
  rw [hcap, exp_log hBp] at hroot₀
  have heq : v₀ = v := (PositiveFloor.envelope_strictMono hLp).injOn hv₀.1.le hv.le
    (hroot₀.trans hroot.symm)
  have hlower := hv₀.2.2.1
  rw [heq, joint_eq_centered_spectral p (Law.channel w) hopt] at hlower
  exact ⟨n, hn, w, p, rows, positive, hp, hcap, hopt, hout, hlower, hupper, hcutL⟩

end
end Extensions.PositiveFloorRealization
