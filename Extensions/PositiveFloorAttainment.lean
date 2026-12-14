import Extensions.PositiveFloorRealization

/-! Exact arithmetic attainment of the positive-capacity variance floor.

Necessity uses a single active optimal row, so the optimizing input need not
be rational. Sufficiency realizes an exact full two-point rational likelihood
law as an actual strictly positive cyclic channel with rational output.

Mathematical and technical work: ChatGPT. Research direction and orchestration:
Willy Nilsson.
-/

namespace Extensions.PositiveFloorAttainment
open Finset Real Laws
noncomputable section

/-- The rational data required for exact equality in the sharp floor. -/
def Arithmetic (L v : ℝ) : Prop :=
  ∃ a b t : ℚ, (a : ℝ) = exp L ∧ (b : ℝ) = exp v ∧ (t : ℝ) = v / L

/-- Entrywise real interpretation of an explicitly rational channel. -/
def realChannel {X Y : Type*} (W : X → Y → ℚ) : X → Y → ℝ :=
  fun x y => (W x y : ℝ)

/-- Actual stochastic-channel equality, with the optimizing prior allowed
to be real and its actual output explicitly rational. -/
def ChannelAttains {X Y : Type*} [Fintype X] [Fintype Y]
    (B : ℚ) (L v : ℝ) (W : X → Y → ℚ) (p : X → ℝ) (q : Y → ℚ) : Prop :=
  (∀ x, Prob (realChannel W x)) ∧ (∀ x y, 0 < W x y) ∧ Prob p ∧
  out p (realChannel W) = (fun y => (q y : ℝ)) ∧
  capacity (realChannel W) = log (B : ℝ) ∧
  information p (realChannel W) = capacity (realChannel W) ∧
  (∀ x y, 0 < p x → PositiveFloor.negativeInformation p (realChannel W) (x, y) ≤ L) ∧
  Prescribe.joint p (realChannel W) = L * v

/-- Existence of a finite strictly positive rational channel attaining the
floor, with a real optimal prior and a rational optimal output. -/
def Attained (B : ℚ) (L v : ℝ) : Prop :=
  ∃ (X Y : Type) (fX : Fintype X) (fY : Fintype Y) (_ : Nonempty Y)
    (W : X → Y → ℚ) (p : X → ℝ) (q : Y → ℚ),
    @ChannelAttains X Y fX fY B L v W p q

private theorem row_arithmetic {Y : Type*} [Fintype Y]
    (B : ℚ) (L v : ℝ) (a r : Y → ℚ) (hB : 0 < B) (hL : 0 < L) (hv : 0 < v)
    (ha : Prob (fun y => (a y : ℝ))) (hr : ∀ y, 0 < r y)
    (hm : (∑ y, (a y : ℝ) * (log (B : ℝ) - log (r y : ℝ))) = 0)
    (hs : ∀ y, log (B : ℝ) - log (r y : ℝ) = L ∨
      log (B : ℝ) - log (r y : ℝ) = -v) : Arithmetic L v := by
  classical
  let d : Y → ℝ := fun y => log (B : ℝ) - log (r y : ℝ)
  let α : ℚ := ∑ y, if d y = L then a y else 0
  have hcast : (α : ℝ) = ∑ y, if d y = L then (a y : ℝ) else 0 := by
    simp only [α, Rat.cast_sum]
    apply sum_congr rfl
    intro y _
    split <;> simp_all
  have hid (y : Y) : (a y : ℝ) * d y =
      (L + v) * (if d y = L then (a y : ℝ) else 0) - v * (a y : ℝ) := by
    by_cases h : d y = L
    · rw [h, if_pos rfl]
      ring
    · have hy : d y = -v := (hs y).resolve_left h
      rw [if_neg h, hy]
      ring
  have hbalance : (L + v) * (α : ℝ) = v := by
    have hz : (∑ y, (a y : ℝ) * d y) = 0 := hm
    simp only [hid, sum_sub_distrib, ← mul_sum] at hz
    rw [← hcast, ha.2] at hz
    linarith
  have hα : (α : ℝ) = v / (L + v) :=
    (eq_div_iff (by positivity : L + v ≠ 0)).mpr (by nlinarith [hbalance])
  have hαpos : 0 < (α : ℝ) := by rw [hα]; positivity
  have hαlt : (α : ℝ) < 1 := by
    rw [hα]
    exact (div_lt_one (by positivity : 0 < L + v)).mpr (by linarith)
  obtain ⟨yL, hyL⟩ : ∃ y, d y = L := by
    by_contra hn
    push Not at hn
    have hz : (α : ℝ) = 0 := by
      rw [hcast]
      exact sum_eq_zero (fun y _ => if_neg (hn y))
    linarith
  obtain ⟨yv, hyv⟩ : ∃ y, d y = -v := by
    by_contra hn
    push Not at hn
    have hall : ∀ y, d y = L := fun y => (hs y).resolve_right (hn y)
    have ho : (α : ℝ) = 1 := by
      rw [hcast]
      simpa only [hall, if_true] using ha.2
    linarith
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hrr (y : Y) : (0 : ℝ) < r y := by exact_mod_cast hr y
  refine ⟨B / r yL, r yv / B, α / (1 - α), ?_, ?_, ?_⟩
  · push_cast
    rw [← exp_log hBr, ← exp_log (hrr yL), ← exp_sub]
    exact congrArg exp hyL
  · push_cast
    rw [← exp_log (hrr yv), ← exp_log hBr, ← exp_sub]
    apply congrArg exp
    change log (B : ℝ) - log (r yv : ℝ) = -v at hyv
    linarith
  · push_cast
    apply (div_eq_div_iff (sub_pos.mpr hαlt).ne' hL.ne').mpr
    nlinarith [hbalance]

private theorem joint_variance {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (W : X → Y → ℝ) (hopt : information p W = capacity W) :
    (∑ z, PositiveFloor.jointMass p W z *
      PositiveFloor.negativeInformation p W z ^ 2) = Prescribe.joint p W := by
  simp only [PositiveFloor.jointMass, PositiveFloor.negativeInformation,
    Fintype.sum_prod_type, Prescribe.joint, hopt, mul_sum, mul_assoc]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

/-- Exact equality for an actual strictly positive rational channel with
rational optimal output forces all three arithmetic conditions. The prior
is an arbitrary real probability vector. -/
theorem channel_necessity {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (B : ℚ) (L v : ℝ) (hB : 1 < B) (hL : log (B : ℝ) < L) (hv : 0 < v)
    (hroot : PositiveFloor.envelope L v = (B : ℝ))
    (W : X → Y → ℚ) (p : X → ℝ) (q : Y → ℚ)
    (h : ChannelAttains B L v W p q) : Arithmetic L v := by
  classical
  obtain ⟨rows, positive, hp, hout, hcap, hopt, hupper, hvariance⟩ := h
  let V := realChannel W
  have hcapV : capacity V = log (B : ℝ) := hcap
  have houtV : out p V = fun y => (q y : ℝ) := hout
  have hBr : (1 : ℝ) < B := by exact_mod_cast hB
  have hBp : (0 : ℝ) < B := zero_lt_one.trans hBr
  have hC := log_pos hBr
  have hLp : 0 < L := hC.trans hL
  have hpos (x : X) (y : Y) : 0 < V x y := by
    dsimp [V, realChannel]
    exact_mod_cast positive x y
  have floor := PositiveFloor.channel_floor p V L hp rows hopt
    (by rw [hcap]; exact hC) (fun x _ y => hpos x y) hupper
  obtain ⟨u, hu, _⟩ := floor.2
  have heq : PositiveFloor.envelope L u = (B : ℝ) := by
    simpa only [hcapV, exp_log hBp] using hu.2.1
  have huv : u = v := (PositiveFloor.envelope_strictMono hLp).injOn
    hu.1.le hv.le (heq.trans hroot.symm)
  subst u
  have hsupport := hu.2.2.2.2.1.mp
    ((joint_variance p V hopt).trans hvariance)
  obtain ⟨x, hx⟩ : ∃ x, 0 < p x := by
    by_contra hn
    push Not at hn
    have hs := sum_nonpos (fun x (_ : x ∈ (univ : Finset X)) => hn x)
    rw [hp.2] at hs
    linarith
  have hq (y : Y) : (0 : ℝ) < q y := by
    have hq' : 0 < out p V y :=
      (mul_pos hx (hpos x y)).trans_le
        (single_le_sum (fun j _ => mul_nonneg (hp.1 j) ((rows j).1 y)) (mem_univ x))
    simpa only [houtV] using hq'
  let r : Y → ℚ := fun y => W x y / q y
  have hr (y : Y) : 0 < r y := by
    exact div_pos (positive x y) (by exact_mod_cast hq y)
  have hratio (y : Y) : (r y : ℝ) = V x y / out p V y := by
    simp only [r, Rat.cast_div, hout, V, realChannel]
  have hrow : rowD (out p V) (V x) = log (B : ℝ) := by
    have hcert := ChannelBoundary.optimality V rows p hp hopt
    exact (((hcert.2.2 p hp).mp hopt).2 x hx).trans hcap
  apply row_arithmetic B L v (W x) r (zero_lt_one.trans hB) hLp hv (rows x) hr
  · simp only [hratio, mul_sub, sum_sub_distrib, ← sum_mul]
    have hunit : (∑ y, (W x y : ℝ)) = 1 := (rows x).2
    rw [hunit, one_mul]
    change log (B : ℝ) - rowD (out p V) (V x) = 0
    exact sub_eq_zero.mpr hrow.symm
  · intro y
    have hs := hsupport (x, y) (mul_pos hx (hpos x y))
    simp only [PositiveFloor.negativeInformation, hcapV, ← hratio] at hs
    exact hs.symm

private def atomMass (t : ℚ) : Bool → ℚ
  | true => t / (1 + t)
  | false => 1 / (1 + t)

private def atomRatio (B a b : ℚ) : Bool → ℚ
  | true => B / a
  | false => B * b

/-- The arithmetic conditions construct an exact full rational likelihood
law with the extremal two nodes, mean `log B`, and variance `L * v`. -/
theorem two_atom_law (B : ℚ) (L v : ℝ) (hB : 0 < B) (hL : 0 < L) (hv : 0 < v)
    (hroot : PositiveFloor.envelope L v = (B : ℝ)) (harith : Arithmetic L v) :
    ∃ ℓ : Law Bool, ℓ.mean = log (B : ℝ) ∧ (∑ i, ℓ.p i / ℓ.r i) = 1 ∧
      Prescribe.variance ℓ (log (B : ℝ)) = L * v ∧
      ∀ i, log (B : ℝ) - log (ℓ.r i : ℝ) ≤ L := by
  obtain ⟨a, b, t, ha, hb, ht⟩ := harith
  have hap : 0 < a := by exact_mod_cast (ha.symm ▸ exp_pos L)
  have hbp : 0 < b := by exact_mod_cast (hb.symm ▸ exp_pos v)
  have htp : 0 < t := by
    have : (0 : ℝ) < t := by rw [ht]; exact div_pos hv hL
    exact_mod_cast this
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have htr : (0 : ℝ) < t := by exact_mod_cast htp
  have hLv : 0 < L + v := add_pos hL hv
  have hden : (0 : ℚ) < 1 + t := by positivity
  have hunit : (∑ i, atomMass t i) = 1 := by
    simp only [Fintype.sum_bool, atomMass]
    field_simp [hden.ne']
    ring
  have hmass (i : Bool) : (atomMass t i : ℝ) =
      if i then v / (L + v) else L / (L + v) := by
    cases i <;> simp only [atomMass, Bool.false_eq_true, if_false, if_true]
    · push_cast
      apply (div_eq_div_iff (by positivity : (1 : ℝ) + t ≠ 0) hLv.ne').mpr
      rw [ht]
      field_simp [hL.ne']
    · push_cast
      apply (div_eq_div_iff (by positivity : (1 : ℝ) + t ≠ 0) hLv.ne').mpr
      rw [ht]
      field_simp [hL.ne']
  have hratio (i : Bool) : 0 < atomRatio B a b i := by
    cases i <;> dsimp [atomRatio] <;> positivity
  have hlog (i : Bool) : log (atomRatio B a b i : ℝ) =
      log (B : ℝ) + (if i then -L else v) := by
    cases i
    · simp only [atomRatio, Bool.false_eq_true, if_false, Rat.cast_mul, hb]
      rw [log_mul hBr.ne' (exp_ne_zero _), log_exp]
    · simp only [atomRatio, if_true, Rat.cast_div, ha]
      rw [log_div hBr.ne' (exp_ne_zero _), log_exp]
      ring
  have heq : v * exp L + L * exp (-v) = (B : ℝ) * (L + v) :=
    (div_eq_iff hLv.ne').mp hroot
  have hfullReal : (∑ i, (atomMass t i : ℝ) / (atomRatio B a b i : ℝ)) = 1 := by
    calc
      _ = (v * exp L + L * exp (-v)) / ((L + v) * (B : ℝ)) := by
        simp only [Fintype.sum_bool, hmass, Bool.false_eq_true, if_false, if_true,
          atomRatio, Rat.cast_mul, Rat.cast_div, ha, hb, exp_neg]
        field_simp [hBr.ne', hLv.ne', exp_ne_zero]
      _ = 1 := by rw [heq]; field_simp [hBr.ne', hLv.ne']
  have hfull : (∑ i, atomMass t i / atomRatio B a b i) = 1 := by
    exact_mod_cast hfullReal
  let ℓ : Law Bool :=
    { p := atomMass t
      r := atomRatio B a b
      nonneg := by intro i; cases i <;> dsimp [atomMass] <;> positivity
      unit := hunit
      pos := hratio
      fit := hfull.le }
  refine ⟨ℓ, ?_, hfull, ?_, ?_⟩
  · change (∑ i, (atomMass t i : ℝ) * log (atomRatio B a b i : ℝ)) = _
    simp only [hlog, hmass, Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
    field_simp [hLv.ne']
    ring
  · change (∑ i, (atomMass t i : ℝ) *
        (log (atomRatio B a b i : ℝ) - log (B : ℝ)) ^ 2) = _
    simp only [hlog, hmass, Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
    field_simp [hLv.ne']
    ring
  · intro i
    change log (B : ℝ) - log (atomRatio B a b i : ℝ) ≤ L
    rw [hlog]
    cases i <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith

-- The indicator argument is adapted from the checked private helper in
-- PositiveFloorRealization at source 4e85b6f. It transfers pointwise support
-- from the full test-function identity, rather than from finitely many moments.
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

/-- The arithmetic conditions produce an actual finite strictly positive
rational channel attaining the sharp floor, with rational uniform output. -/
theorem channel_sufficiency (B : ℚ) (L v : ℝ) (hB : 1 < B)
    (hL : log (B : ℝ) < L) (hv : 0 < v)
    (hroot : PositiveFloor.envelope L v = (B : ℝ))
    (harith : Arithmetic L v) : Attained B L v := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast hB
  have hLp : 0 < L := (log_pos hBr).trans hL
  obtain ⟨ℓ, hm, hf, hvv, hu⟩ :=
    two_atom_law B L v (zero_lt_one.trans hB) hLp hv hroot harith
  obtain ⟨n, hn, w, p, rows, positive, hp, hcap, hopt, hout, htest⟩ :=
    PositiveFloorRealization.realize_full_law ℓ (log (B : ℝ)) hm hf
  let : NeZero n := hn
  let W : (Unit × Fin n) → Fin n → ℚ := fun x y => w x.1 (y + x.2)
  let q : Fin n → ℚ := fun _ => 1 / n
  have hW : realChannel W = Law.channel w := rfl
  have hq : (fun y => (q y : ℝ)) = Law.uniform n := by
    funext y
    simp only [q, Law.uniform, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  have hvariance : Prescribe.joint p (Law.channel w) = L * v := by
    unfold Prescribe.joint
    rw [hopt]
    exact (htest (fun r => (log r - log (B : ℝ)) ^ 2)).trans hvv
  refine ⟨Unit × Fin n, Fin n, inferInstance, inferInstance, inferInstance,
    W, p, q, ?_⟩
  unfold ChannelAttains
  rw [hW]
  refine ⟨rows, ?_, hp, hout.trans hq.symm, hcap, hopt.trans hcap.symm, ?_, hvariance⟩
  · intro x y
    have hpositive := positive x y
    change (0 : ℝ) < (w x.1 (y + x.2) : ℝ) at hpositive
    exact_mod_cast hpositive
  · intro x y hx
    change capacity (Law.channel w) - log (Law.channel w x y / out p (Law.channel w) y) ≤ L
    rw [hcap]
    exact support_from_statistics p (Law.channel w) ℓ (log (B : ℝ)) L hp positive htest hu x y hx

/-- Exact sharp-floor attainment by finite strictly positive rational
channels with rational optimal output is equivalent to the three rationality
conditions. The optimizing prior in `Attained` is unrestricted over real
probability vectors. -/
theorem attained_iff (B : ℚ) (L v : ℝ) (hB : 1 < B) (hL : log (B : ℝ) < L)
    (hv : 0 < v) (hroot : PositiveFloor.envelope L v = (B : ℝ)) :
    Attained B L v ↔ Arithmetic L v := by
  constructor
  · rintro ⟨X, Y, fX, fY, nY, W, p, q, h⟩
    let := fX
    let := fY
    let := nY
    exact channel_necessity B L v hB hL hv hroot W p q h
  · exact channel_sufficiency B L v hB hL hv hroot

end
end Extensions.PositiveFloorAttainment
