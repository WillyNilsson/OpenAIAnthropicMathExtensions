import Extensions.Laws
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp

/-! The sharp finite-law variance floor from `notes/laws.tex`.

The private integral kernel and strict comparison are adapted from
`research/entropy-fluctuation-rigidity/formal/EntropyFluctuation/SharpScalar.lean`
and `SharpnessStrictness.lean` at commit
`ab3509bccf6494ba9f5da2e7687f85bdf7db9542`.  The former credits the scalar
source `InformationUnification/SharpScalar.lean` at commit
`9c85e817994522f61e912f7466e802c373ce39f5`.  Only their narrow scalar proofs
are used here; this module does not import the quantum spectrum closure.

The finite probability, support, centering and exponential-moment conditions
are explicit.  These results do not assert the rational-grid approximation or
the arithmetic characterization of exact rational-channel attainment.

Mathematical and technical work: ChatGPT. Research direction and orchestration:
Willy Nilsson.
-/

namespace Extensions.PositiveFloor
open Finset MeasureTheory Real
noncomputable section

/-- Exponential moment of the centered law on `{-t,L}`. -/
def envelope (L t : ℝ) : ℝ :=
  (t * exp L + L * exp (-t)) / (L + t)

private def fallingKernel (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s) * exp (-x * s)

private theorem integrand_continuous (x : ℝ) :
    Continuous (fun s : ℝ => (1 - s) * exp (-x * s)) := by fun_prop

private theorem primitive_derivative (x s : ℝ) :
    HasDerivAt (fun t : ℝ => (1 + x * (t - 1)) * exp (-x * t))
      (x ^ 2 * ((1 - s) * exp (-x * s))) s := by
  convert ((((hasDerivAt_id s).sub_const 1).const_mul x).const_add 1).mul
    (((hasDerivAt_id s).const_mul (-x)).exp) using 1
  all_goals first | rfl | (dsimp; ring)

private theorem falling_remainder (x : ℝ) :
    exp (-x) - 1 + x = x ^ 2 * fallingKernel x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => primitive_derivative x s)
    ((continuous_const.mul (integrand_continuous x)).intervalIntegrable (0 : ℝ) 1)
  rw [intervalIntegral.integral_const_mul] at h
  have h' : x ^ 2 * fallingKernel x = exp (-x) - (1 - x) := by
    simpa [fallingKernel, sub_eq_add_neg] using h
  linarith

private theorem fallingKernel_strictAnti : StrictAnti fallingKernel := by
  intro x y hxy
  unfold fallingKernel
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1)
    (show Continuous (fun s : ℝ => (1 - s) * exp (-y * s)) by fun_prop).continuousOn
    (show Continuous (fun s : ℝ => (1 - s) * exp (-x * s)) by fun_prop).continuousOn
  · intro s hs
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.2)
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) hs.1.le]
  · refine ⟨1 / 2, by norm_num, ?_⟩
    apply mul_lt_mul_of_pos_left _ (by norm_num : (0 : ℝ) < 1 - 1 / 2)
    apply exp_lt_exp.mpr
    linarith

private def kernel (x : ℝ) : ℝ := fallingKernel (-x)

private theorem kernel_strictMono : StrictMono kernel := by
  intro x y hxy
  exact fallingKernel_strictAnti (neg_lt_neg hxy)

private theorem exp_identity (x : ℝ) :
    exp x = 1 + x + x ^ 2 * kernel x := by
  have h := falling_remainder (-x)
  simp only [neg_neg, neg_sq] at h
  change exp x - 1 + -x = x ^ 2 * kernel x at h
  linarith

private def quadratic (L t y : ℝ) : ℝ :=
  exp (-t) * (1 + (y + t) + kernel (L + t) * (y + t) ^ 2)

private theorem quadratic_gap (L t y : ℝ) :
    quadratic L t y - exp y =
      exp (-t) * (kernel (L + t) - kernel (y + t)) * (y + t) ^ 2 := by
  have he : exp (-t) * exp (y + t) = exp y := by
    rw [← exp_add]
    congr 1
    ring
  rw [exp_identity (y + t)] at he
  unfold quadratic
  rw [← he]
  ring

private theorem quadratic_majorizes (L t y : ℝ) (hy : y ≤ L) :
    exp y ≤ quadratic L t y := by
  apply sub_nonneg.mp
  rw [quadratic_gap]
  exact mul_nonneg
    (mul_nonneg (exp_pos _).le
      (sub_nonneg.mpr (kernel_strictMono.monotone (by linarith))))
    (sq_nonneg _)

private theorem quadratic_equality (L t y : ℝ) :
    exp y = quadratic L t y ↔ y = -t ∨ y = L := by
  have hz : exp y = quadratic L t y ↔
      kernel (L + t) = kernel (y + t) ∨ y + t = 0 := by
    rw [eq_comm, ← sub_eq_zero, quadratic_gap]
    simp only [mul_eq_zero, exp_ne_zero, false_or, sub_eq_zero, sq_eq_zero_iff]
  rw [hz]
  constructor
  · rintro (h | h)
    · right
      have he := kernel_strictMono.injective h
      linarith
    · left
      linarith
  · rintro (h | h)
    · right
      linarith
    · left
      rw [h]

private theorem quadratic_average {I : Type*} [Fintype I]
    (w Y : I → ℝ) (L t : ℝ) (hunit : ∑ i, w i = 1)
    (hmean : ∑ i, w i * Y i = 0) (hsecond : ∑ i, w i * Y i ^ 2 = L * t)
    (hden : L + t ≠ 0) :
    (∑ i, w i * quadratic L t (Y i)) = envelope L t := by
  have h1 : (∑ i, w i * (Y i + t)) = t := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hmean, hunit]
    ring
  have h2 : (∑ i, w i * (Y i + t) ^ 2) = L * t + t ^ 2 := by
    calc
      _ = ∑ i, (w i * Y i ^ 2 + 2 * t * (w i * Y i) + w i * t ^ 2) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_mul,
          hsecond, hmean, hunit]
        ring
  have hq : (∑ i, w i * quadratic L t (Y i)) =
      exp (-t) * (1 + t + kernel (L + t) * (L * t + t ^ 2)) := by
    calc
      _ = exp (-t) * ((∑ i, w i) + (∑ i, w i * (Y i + t)) +
          kernel (L + t) * ∑ i, w i * (Y i + t) ^ 2) := by
        simp only [mul_add, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        unfold quadratic
        ring
      _ = _ := by rw [hunit, h1, h2]
  rw [hq]
  unfold envelope
  apply (eq_div_iff hden).mpr
  have hk : (L + t) ^ 2 * kernel (L + t) = exp (L + t) - 1 - (L + t) := by
    linarith [exp_identity (L + t)]
  have he : exp (-t) * exp (L + t) = exp L := by
    rw [← exp_add]
    congr 1
    ring
  calc
    _ = exp (-t) * (t * ((L + t) ^ 2 * kernel (L + t)) + L +
        t * (1 + (L + t))) := by ring
    _ = exp (-t) * (t * (exp (L + t) - 1 - (L + t)) + L +
        t * (1 + (L + t))) := by rw [hk]
    _ = t * (exp (-t) * exp (L + t)) + L * exp (-t) := by ring
    _ = _ := by rw [he]

/-- Exact exponential-moment envelope with its equality support. Zero-weight
atoms need not satisfy the endpoint bound. This is the finite-law bridge for
the Hermite majorant argument, with all moments explicitly supplied. -/
theorem moment_envelope {I : Type*} [Fintype I]
    (w Y : I → ℝ) (L t : ℝ) (hw : Laws.Prob w) (hL : 0 < L) (ht : 0 ≤ t)
    (hmean : ∑ i, w i * Y i = 0) (hsecond : ∑ i, w i * Y i ^ 2 = L * t)
    (hupper : ∀ i, 0 < w i → Y i ≤ L) :
    (∑ i, w i * exp (Y i)) ≤ envelope L t ∧
      ((∑ i, w i * exp (Y i)) = envelope L t ↔
        ∀ i, 0 < w i → Y i = -t ∨ Y i = L) := by
  have hq := quadratic_average w Y L t hw.2 hmean hsecond (by linarith)
  have hnon (i : I) : 0 ≤ w i * (quadratic L t (Y i) - exp (Y i)) := by
    by_cases hz : w i = 0
    · simp [hz]
    exact mul_nonneg (hw.1 i) (sub_nonneg.mpr
      (quadratic_majorizes L t (Y i) (hupper i (lt_of_le_of_ne (hw.1 i) (Ne.symm hz)))))
  have hgap : (∑ i, w i * (quadratic L t (Y i) - exp (Y i))) =
      envelope L t - ∑ i, w i * exp (Y i) := by
    simp only [mul_sub, sum_sub_distrib, hq]
  constructor
  · have hs := sum_nonneg (fun i (_ : i ∈ (univ : Finset I)) => hnon i)
    rw [hgap] at hs
    linarith
  constructor
  · intro he i hi
    have hs : (∑ i, w i * (quadratic L t (Y i) - exp (Y i))) = 0 := by
      rw [hgap, he, sub_self]
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (univ : Finset I)) => hnon j)).mp hs i (mem_univ i)
    have heq : quadratic L t (Y i) = exp (Y i) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi.ne')
    exact (quadratic_equality L t (Y i)).mp heq.symm
  · intro hs
    have hz : (∑ i, w i * (quadratic L t (Y i) - exp (Y i))) = 0 := by
      apply sum_eq_zero
      intro i _
      by_cases hi : w i = 0
      · simp [hi]
      have he := (quadratic_equality L t (Y i)).mpr
        (hs i (lt_of_le_of_ne (hw.1 i) (Ne.symm hi)))
      rw [← he, sub_self, mul_zero]
    rw [hgap] at hz
    linarith

private theorem envelope_zero {L : ℝ} (hL : L ≠ 0) : envelope L 0 = 1 := by
  simp [envelope, hL]

/-- Reusable monotonicity interface for selecting logarithmic rational grids. -/
theorem envelope_strictMono {L : ℝ} (hL : 0 < L) :
    StrictMonoOn (envelope L) (Set.Ici 0) := by
  intro s hs t ht hst
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  have ha : 0 < L + s := by linarith [hs]
  have hd : 0 < t - s := sub_pos.mpr hst
  have he := add_one_lt_exp ha.ne'
  have hf := add_one_le_exp (-(t - s))
  have hg : 0 < (t - s) * exp (L + s) +
      (L + s) * exp (-(t - s)) - (L + t) := by
    have h1 := mul_lt_mul_of_pos_left he hd
    have h2 := mul_le_mul_of_nonneg_left hf ha.le
    nlinarith
  have e1 : exp L = exp (-s) * exp (L + s) := by
    rw [← exp_add]
    congr 1
    ring
  have e2 : exp (-t) = exp (-s) * exp (-(t - s)) := by
    rw [← exp_add]
    congr 1
    ring
  unfold envelope
  apply (div_lt_div_iff₀ (by linarith [hs] : 0 < L + s)
    (by linarith [ht] : 0 < L + t)).mpr
  have hp := mul_pos (mul_pos hL (exp_pos (-s))) hg
  rw [e1, e2]
  nlinarith only [hp]

/-- The envelope has one positive root whenever its target lies strictly
between one and the endpoint exponential. No probability law is assumed. -/
theorem root_exists_unique (L B : ℝ) (hL : 0 < L)
    (hB : 1 < B) (hBL : B < exp L) :
    ∃! v : ℝ, 0 < v ∧ envelope L v = B := by
  let T := (B * L + 1) / (exp L - B)
  have hd : 0 < exp L - B := sub_pos.mpr hBL
  have hBp : 0 < B := by linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hmul : T * (exp L - B) = B * L + 1 := by
    dsimp [T]
    exact div_mul_cancel₀ _ hd.ne'
  have hb : B < envelope L T := by
    unfold envelope
    apply (lt_div_iff₀ (add_pos hL hT)).mpr
    have hpos := mul_pos hL (exp_pos (-T))
    nlinarith
  have hc : ContinuousOn (envelope L) (Set.Icc 0 T) := by
    unfold envelope
    apply ContinuousOn.div
    · exact ((continuous_id.mul continuous_const).add
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).continuousOn
    · exact (continuous_const.add continuous_id).continuousOn
    · intro t ht
      linarith [ht.1]
  have hz := envelope_zero hL.ne'
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc hT.le hc
    (show B ∈ Set.Icc (envelope L 0) (envelope L T) from ⟨by linarith, hb.le⟩)
  have hvp : 0 < v := by
    by_contra hn
    have hvz : v = 0 := le_antisymm (le_of_not_gt hn) hv.1
    rw [hvz, hz] at he
    linarith
  refine ⟨v, ⟨hvp, he⟩, ?_⟩
  intro u hu
  exact (envelope_strictMono hL).injOn hu.1.le hvp.le (hu.2.trans he.symm)

private theorem exponential_endpoint {I : Type*} [Fintype I]
    (w Y : I → ℝ) (L B : ℝ) (hw : Laws.Prob w)
    (hmean : ∑ i, w i * Y i = 0) (hexp : ∑ i, w i * exp (Y i) = B)
    (hB : 1 < B) (hupper : ∀ i, 0 < w i → Y i ≤ L) :
    0 < L ∧ B < exp L := by
  have hle : B ≤ exp L := by
    rw [← hexp, ← one_mul (exp L), ← hw.2, sum_mul]
    apply sum_le_sum
    intro i _
    by_cases hi : w i = 0
    · simp [hi]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (hupper i (lt_of_le_of_ne (hw.1 i) (Ne.symm hi)))) (hw.1 i)
  have hL : 0 < L := by
    apply exp_lt_exp.mp
    rw [exp_zero]
    exact hB.trans_le hle
  have hsome : ∃ i, 0 < w i ∧ Y i < L := by
    by_contra hn
    push Not at hn
    have hi (i : I) : w i * Y i = w i * L := by
      by_cases hz : w i = 0
      · simp [hz]
      have hp := lt_of_le_of_ne (hw.1 i) (Ne.symm hz)
      rw [le_antisymm (hupper i hp) (hn i hp)]
    have hm : (∑ i, w i * Y i) = L := by
      simp only [hi, ← sum_mul, hw.2, one_mul]
    linarith
  refine ⟨hL, ?_⟩
  rw [← hexp, ← one_mul (exp L), ← hw.2, sum_mul]
  apply sum_lt_sum
  · intro i _
    by_cases hi : w i = 0
    · simp [hi]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (hupper i (lt_of_le_of_ne (hw.1 i) (Ne.symm hi)))) (hw.1 i)
  · obtain ⟨i, hi, hy⟩ := hsome
    exact ⟨i, mem_univ i, mul_lt_mul_of_pos_left (exp_lt_exp.mpr hy) hi⟩

private theorem simple_strict_floor (L v B : ℝ) (hL : 0 < L) (hv : 0 < v)
    (hroot : envelope L v = B) :
    (B - 1) * L ^ 2 / (exp L - 1 - L) < L * v := by
  have hk : kernel (-v) < kernel L := kernel_strictMono (by linarith)
  have hgap : 0 < L * v ^ 2 * (kernel L - kernel (-v)) :=
    mul_pos (mul_pos hL (sq_pos_of_pos hv)) (sub_pos.mpr hk)
  have hb : B < 1 + kernel L * (L * v) := by
    rw [← hroot]
    unfold envelope
    apply (div_lt_iff₀ (add_pos hL hv)).mpr
    have he : v * exp L + L * exp (-v) =
        (L + v) * (1 + kernel L * (L * v)) -
          L * v ^ 2 * (kernel L - kernel (-v)) := by
      rw [exp_identity L, exp_identity (-v)]
      ring
    rw [he]
    nlinarith only [hgap]
  have hd : 0 < exp L - 1 - L := by linarith [add_one_lt_exp hL.ne']
  apply (div_lt_iff₀ hd).mpr
  calc
    (B - 1) * L ^ 2 < (kernel L * (L * v)) * L ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hL)
    _ = (L * v) * (exp L - 1 - L) := by rw [exp_identity L]; ring

private theorem two_node_statistics {I : Type*} [Fintype I]
    (w Y : I → ℝ) (L v : ℝ) (hw : Laws.Prob w)
    (hmean : ∑ i, w i * Y i = 0) (hden : L + v ≠ 0)
    (hnodes : ∀ i, 0 < w i → Y i = -v ∨ Y i = L) (g : ℝ → ℝ) :
    (∑ i, w i * g (Y i)) = (v * g L + L * g (-v)) / (L + v) := by
  apply (eq_div_iff hden).mpr
  have hi (i : I) : (w i * g (Y i)) * (L + v) =
      (w i * Y i + w i * v) * g L + (w i * L - w i * Y i) * g (-v) := by
    by_cases hz : w i = 0
    · simp [hz]
    rcases hnodes i (lt_of_le_of_ne (hw.1 i) (Ne.symm hz)) with h | h <;>
      rw [h] <;> ring
  rw [sum_mul]
  simp only [hi, sum_add_distrib, sum_sub_distrib, ← sum_mul, hmean, hw.2]
  ring

/-- The complete finite-law sharp lower envelope, including existence and
uniqueness of its positive root, the strict simpler estimate, and equality
as an exact law against every real test function. Here `Y = -X` in the
manuscript, so the equality law of `X` is supported on `{-L,v}`.

This theorem does not assume rational weights. Rational-channel density and
arithmetic attainability are separate conclusions and are not asserted here. -/
theorem sharp_floor {I : Type*} [Fintype I]
    (w Y : I → ℝ) (L B : ℝ) (hw : Laws.Prob w)
    (hmean : ∑ i, w i * Y i = 0) (hexp : ∑ i, w i * exp (Y i) = B)
    (hB : 1 < B) (hupper : ∀ i, 0 < w i → Y i ≤ L) :
    log B < L ∧ ∃! v : ℝ,
      0 < v ∧ envelope L v = B ∧
      L * v ≤ (∑ i, w i * Y i ^ 2) ∧
      (B - 1) * L ^ 2 / (exp L - 1 - L) < L * v ∧
      ((∑ i, w i * Y i ^ 2) = L * v ↔
        ∀ i, 0 < w i → Y i = -v ∨ Y i = L) ∧
      ((∑ i, w i * Y i ^ 2) = L * v ↔ ∀ g : ℝ → ℝ,
        (∑ i, w i * g (Y i)) = (v * g L + L * g (-v)) / (L + v)) := by
  obtain ⟨hL, hBL⟩ := exponential_endpoint w Y L B hw hmean hexp hB hupper
  refine ⟨(log_lt_iff_lt_exp (by linarith : 0 < B)).mpr hBL, ?_⟩
  obtain ⟨v, ⟨hv, hroot⟩, hunique⟩ := root_exists_unique L B hL hB hBL
  let V := ∑ i, w i * Y i ^ 2
  let t := V / L
  have hV : 0 ≤ V := sum_nonneg (fun i _ => mul_nonneg (hw.1 i) (sq_nonneg _))
  have ht : 0 ≤ t := div_nonneg hV hL.le
  have hsecond : (∑ i, w i * Y i ^ 2) = L * t := by
    dsimp [t, V]
    rw [mul_div_cancel₀ _ hL.ne']
  have hmoment := moment_envelope w Y L t hw hL ht hmean hsecond hupper
  have hvt : v ≤ t := by
    by_contra hn
    have hstrict := envelope_strictMono hL ht hv.le (lt_of_not_ge hn)
    rw [hroot, ← hexp] at hstrict
    exact (not_lt_of_ge hmoment.1) hstrict
  have hlower : L * v ≤ ∑ i, w i * Y i ^ 2 := by
    rw [hsecond]
    exact mul_le_mul_of_nonneg_left hvt hL.le
  have heq : (∑ i, w i * Y i ^ 2) = L * v ↔
      ∀ i, 0 < w i → Y i = -v ∨ Y i = L := by
    constructor
    · intro he
      exact (moment_envelope w Y L v hw hL hv.le hmean he hupper).2.mp
        (hexp.trans hroot.symm)
    · intro hn
      have hs := two_node_statistics w Y L v hw hmean (add_pos hL hv).ne' hn
        (fun y => y ^ 2)
      rw [hs]
      apply (div_eq_iff (add_pos hL hv).ne').mpr
      ring
  refine ⟨v, ⟨hv, hroot, hlower, simple_strict_floor L v B hL hv hroot, heq, ?_⟩, ?_⟩
  · constructor
    · intro he
      exact two_node_statistics w Y L v hw hmean (add_pos hL hv).ne' (heq.mp he)
    · intro hg
      rw [hg (fun y => y ^ 2)]
      apply (div_eq_iff (add_pos hL hv).ne').mpr
      ring
  · intro u hu
    exact hunique u ⟨hu.1, hu.2.1⟩

/-- Joint mass of an actual finite stochastic channel and its input prior. -/
def jointMass {X Y : Type*} (p : X → ℝ) (W : X → Y → ℝ) (z : X × Y) : ℝ :=
  p z.1 * W z.1 z.2

/-- The negative centered information density, in natural logarithms. -/
def negativeInformation {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (W : X → Y → ℝ) (z : X × Y) : ℝ :=
  Laws.capacity W - log (W z.1 z.2 / Laws.out p W z.2)

private theorem actual_channel_moments {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (W : X → Y → ℝ) (hp : Laws.Prob p) (hw : ∀ x, Laws.Prob (W x))
    (hoptimal : Laws.information p W = Laws.capacity W)
    (hpositive : ∀ x, 0 < p x → ∀ y, 0 < W x y) :
    Laws.Prob (jointMass p W) ∧
      (∑ z, jointMass p W z * negativeInformation p W z) = 0 ∧
      (∑ z, jointMass p W z * exp (negativeInformation p W z)) =
        exp (Laws.capacity W) := by
  have hj : Laws.Prob (jointMass p W) := by
    constructor
    · intro z
      exact mul_nonneg (hp.1 z.1) ((hw z.1).1 z.2)
    · simp only [jointMass, Fintype.sum_prod_type, ← mul_sum, fun x => (hw x).2,
        mul_one, hp.2]
  have hq := Laws.out_prob hp hw
  have hqp : ∀ y, 0 < Laws.out p W y := by
    obtain ⟨x, hx⟩ : ∃ x, 0 < p x := by
      by_contra hn
      push Not at hn
      have hs := sum_nonpos (fun x (_ : x ∈ (univ : Finset X)) => hn x)
      rw [hp.2] at hs
      linarith
    intro y
    exact lt_of_lt_of_le (mul_pos hx (hpositive x hx y))
      (single_le_sum (fun j _ => mul_nonneg (hp.1 j) ((hw j).1 y)) (mem_univ x))
  have hi : (∑ z : X × Y, jointMass p W z *
      log (W z.1 z.2 / Laws.out p W z.2)) = Laws.information p W := by
    simp only [jointMass, Fintype.sum_prod_type, Laws.information, Laws.rowD, mul_sum,
      mul_assoc]
  have hm : (∑ z, jointMass p W z * negativeInformation p W z) = 0 := by
    simp only [negativeInformation, mul_sub, sum_sub_distrib]
    rw [← sum_mul, hj.2, one_mul, hi, hoptimal, sub_self]
  have hc (z : X × Y) :
      jointMass p W z * exp (negativeInformation p W z) =
        exp (Laws.capacity W) * p z.1 * Laws.out p W z.2 := by
    by_cases hz : p z.1 = 0
    · simp [jointMass, hz]
    have hpz := lt_of_le_of_ne (hp.1 z.1) (Ne.symm hz)
    have hwz := hpositive z.1 hpz z.2
    unfold jointMass negativeInformation
    rw [exp_sub, exp_log (div_pos hwz (hqp z.2))]
    field_simp [hwz.ne', (hqp z.2).ne']
  refine ⟨hj, hm, ?_⟩
  simp only [hc, Fintype.sum_prod_type, ← mul_sum, hq.2, mul_one, hp.2]

/-- Sharp floor for the actual information density of a capacity-achieving
input. Positivity is required only for rows carrying positive prior mass;
inactive rows may contain zero transitions. All law identities are taken
under the actual joint mass `p(x) W(x,y)`.

The theorem establishes the analytic portion of the manuscript's sharp-floor
claim for arbitrary real finite channels. It does not assert rational-channel
approximation or the arithmetic criterion for exact attainment. -/
theorem channel_floor {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (W : X → Y → ℝ) (L : ℝ)
    (hp : Laws.Prob p) (hw : ∀ x, Laws.Prob (W x))
    (hoptimal : Laws.information p W = Laws.capacity W) (hcap : 0 < Laws.capacity W)
    (hpositive : ∀ x, 0 < p x → ∀ y, 0 < W x y)
    (hupper : ∀ x y, 0 < p x →
      Laws.capacity W - log (W x y / Laws.out p W y) ≤ L) :
    Laws.capacity W < L ∧ ∃! v : ℝ,
      0 < v ∧ envelope L v = exp (Laws.capacity W) ∧
      L * v ≤ (∑ z, jointMass p W z * negativeInformation p W z ^ 2) ∧
      (exp (Laws.capacity W) - 1) * L ^ 2 / (exp L - 1 - L) < L * v ∧
      ((∑ z, jointMass p W z * negativeInformation p W z ^ 2) = L * v ↔
        ∀ z, 0 < jointMass p W z → negativeInformation p W z = -v ∨
          negativeInformation p W z = L) ∧
      ((∑ z, jointMass p W z * negativeInformation p W z ^ 2) = L * v ↔
        ∀ g : ℝ → ℝ, (∑ z, jointMass p W z * g (negativeInformation p W z)) =
          (v * g L + L * g (-v)) / (L + v)) := by
  obtain ⟨hj, hm, he⟩ := actual_channel_moments p W hp hw hoptimal hpositive
  have hs := sharp_floor (jointMass p W) (negativeInformation p W) L
    (exp (Laws.capacity W)) hj hm he (one_lt_exp_iff.mpr hcap) (by
      intro z hz
      exact hupper z.1 z.2
        (pos_of_mul_pos_left hz ((hw z.1).1 z.2)))
  simpa only [log_exp] using hs

end
end Extensions.PositiveFloor
