import Extensions.BellAsymptotic
import Extensions.BellMeanConstraint
import Extensions.BellBlockLaws
import Extensions.BellBlockConcentration
import Extensions.BellFilteringProtocol
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# All-length mean-to-product preparation

The accuracy parameter is an integer `a ≥ 2`. At total length `N` the
frequency and minimum reserve are `N / a + 1`; the actual reserve absorbs
the remainder after repeating the fixed block. This gives a construction
at every sufficiently large integer length, with rate overhead tending
to zero as `a` increases.
-/

noncomputable section

namespace Extensions.BellMeanSufficiency

open Finset Filter BellWalsh BellAsymptotic BellBlockLaws
open BellFourierFilter BellCountCoupling BellBlockConcentration BellFilteringProtocol
open scoped Topology

def frequency (a N : ℕ) : ℕ := N / a + 1

def blocks (a m N : ℕ) : ℕ := (N-frequency a N) / m

def mainLength (a m N : ℕ) : ℕ := blocks a m N * m

def reserveLength (a m N : ℕ) : ℕ := N-mainLength a m N

theorem frequency_pos (a N : ℕ) : 0 < frequency a N := by
  exact Nat.zero_lt_succ _

theorem frequency_le {a N : ℕ} (ha : 2 ≤ a) (hN : 1 ≤ N) : frequency a N ≤ N := by
  exact Nat.succ_le_of_lt (Nat.div_lt_self (by omega) (by omega))

theorem mainLength_le (a m N : ℕ) : mainLength a m N ≤ N := by
  exact (Nat.div_mul_le_self (N-frequency a N) m).trans (Nat.sub_le _ _)

theorem main_add_reserve (a m N : ℕ) : mainLength a m N + reserveLength a m N = N :=
  Nat.add_sub_of_le (mainLength_le a m N)

theorem reserve_ge_frequency {a N : ℕ} (m : ℕ) (ha : 2 ≤ a) (hN : 1 ≤ N) :
    frequency a N ≤ reserveLength a m N := by
  have hq := frequency_le ha hN
  have hk := Nat.div_mul_le_self (N-frequency a N) m
  unfold reserveLength mainLength blocks
  omega

theorem reserve_lt_frequency_add {a m N : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m)
    (hN : 1 ≤ N) : reserveLength a m N < frequency a N + m := by
  have hq := frequency_le ha hN
  have hk := Nat.lt_mul_div_succ (N-frequency a N) (by omega : 0 < m)
  have hk' : N-frequency a N < mainLength a m N + m := by
    simpa [mainLength, blocks, Nat.mul_add, Nat.mul_comm] using hk
  unfold reserveLength
  omega

theorem frequency_lower {a : ℕ} (ha : 1 ≤ a) (N : ℕ) :
    (N : ℝ) ≤ (a : ℝ) * frequency a N := by
  exact_mod_cast (Nat.lt_mul_div_succ N (by omega : 0 < a)).le

theorem frequency_upper (a N : ℕ) :
    (frequency a N : ℝ) ≤ (N : ℝ)/(a : ℝ)+1 := by
  simp only [frequency, Nat.cast_add, Nat.cast_one]
  linarith [Nat.cast_div_le (α := ℝ) (m := N) (n := a)]

theorem reserve_upper {a m N : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    (reserveLength a m N : ℝ) ≤ (N : ℝ)/(a : ℝ)+(m : ℝ)+1 := by
  have h := reserve_lt_frequency_add ha hm hN
  have hc : (reserveLength a m N : ℝ) ≤ (frequency a N : ℝ)+(m : ℝ) := by
    exact_mod_cast h.le
  linarith [frequency_upper a N]

def window (N : ℕ) : ℝ := Real.sqrt (Real.sqrt N)

theorem window_pos {N : ℕ} (hN : 1 ≤ N) : 0 < window N := by
  unfold window
  positivity

theorem window_pow_four (N : ℕ) : window N ^ 4 = N := by
  have hs := Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hss := Real.sq_sqrt (Real.sqrt_nonneg (N : ℝ))
  change (Real.sqrt (Real.sqrt (N : ℝ)))^4 = _
  nlinarith [sq_nonneg (Real.sqrt (Real.sqrt (N : ℝ))) ]

theorem window_pow_eight (N : ℕ) : window N ^ 8 = (N : ℝ)^2 := by
  rw [show (8 : ℕ) = 4*2 by norm_num, pow_mul, window_pow_four]

theorem length_tendsto :
    Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop := by
  exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

theorem window_tendsto : Tendsto (fun n => window (n+1)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp length_tendsto)

def errorEnvelope (a : ℕ) (p : ℝ) (N : ℕ) : ℝ :=
  (p*(1-p)/(min p (1-p)/(2*a))^2) / N +
    2*(a : ℝ)^8*(1/(N : ℝ)+(1/(N : ℝ))^2) +
    (1/(2*Real.sqrt (p*(1-p)))) / window N

theorem errorEnvelope_tendsto (a : ℕ) (p : ℝ) :
    Tendsto (fun n => errorEnvelope a p (n+1)) atTop (𝓝 0) := by
  have hi := length_tendsto.const_div_atTop (1 : ℝ)
  have hfirst := length_tendsto.const_div_atTop
    (p*(1-p)/(min p (1-p)/(2*a))^2)
  have htail := ((hi.add (hi.pow 2)).const_mul (2*(a : ℝ)^8))
  have hshift := window_tendsto.const_div_atTop (1/(2*Real.sqrt (p*(1-p))))
  simpa only [errorEnvelope, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_zero] using
    (hfirst.add htail).add hshift

def rateRemainder (m N : ℕ) : ℝ :=
  (((m : ℝ)+1)*Real.log 2 + 2*Real.pi + Real.log (2*((N : ℝ)+1))) / N

theorem rateRemainder_tendsto (m : ℕ) :
    Tendsto (fun n => rateRemainder m (n+1)) atTop (𝓝 0) := by
  have hc := length_tendsto.const_div_atTop
    (((m : ℝ)+1)*Real.log 2 + 2*Real.pi + Real.log 2)
  have hlog := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop 1 length_tendsto)
  have heq : ∀ n : ℕ, rateRemainder m (n+1) =
      (((m : ℝ)+1)*Real.log 2 + 2*Real.pi + Real.log 2) / ((n+1 : ℕ) : ℝ) +
        Real.log (((n+1 : ℕ) : ℝ)+1) / ((n+1 : ℕ) : ℝ) := by
    intro n
    unfold rateRemainder
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
    ring
  simp only [Function.comp_def, one_mul, pow_one, add_neg_cancel_right] at hlog
  simpa only [heq, add_zero] using hc.add hlog

theorem normalizer_reciprocal {N : ℕ} {Z : ℝ}
    (hZ : 1/(2*((N : ℝ)+1)) ≤ Z) : 0 < Z ∧ 1/Z ≤ 2*((N : ℝ)+1) := by
  have hK : 0 < 2*((N : ℝ)+1) := by positivity
  have hZpos : 0 < Z := (one_div_pos.mpr hK).trans_le hZ
  refine ⟨hZpos, (div_le_iff₀ hZpos).mpr ?_⟩
  have h := (div_le_iff₀ hK).mp hZ
  nlinarith

theorem filterTail_le_envelope {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N)
    {Z : ℝ} (hZ : 1/(2*((N : ℝ)+1)) ≤ Z) :
    ((N : ℝ)/((frequency a N : ℝ)*window N))^8 / Z ≤
      2*(a : ℝ)^8*(1/(N : ℝ)+(1/(N : ℝ))^2) := by
  have hW := window_pos hN
  have hq : (0 : ℝ) < frequency a N := Nat.cast_pos.mpr (frequency_pos a N)
  have hNr : (0 : ℝ) < N := by positivity
  have hfrac : (N : ℝ)/((frequency a N : ℝ)*window N) ≤ (a : ℝ)/window N := by
    apply (div_le_div_iff₀ (mul_pos hq hW) hW).mpr
    have h := mul_le_mul_of_nonneg_right (frequency_lower ha N) hW.le
    nlinarith
  have hp := pow_le_pow_left₀ (by positivity) hfrac 8
  obtain ⟨hZpos, hZi⟩ := normalizer_reciprocal hZ
  calc
    ((N : ℝ)/((frequency a N : ℝ)*window N))^8 / Z ≤
        ((a : ℝ)/window N)^8 / Z := div_le_div_of_nonneg_right hp hZpos.le
    _ ≤ ((a : ℝ)/window N)^8 * (2*((N : ℝ)+1)) := by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hZi (by positivity : 0 ≤ ((a : ℝ)/window N)^8)
    _ = _ := by
      rw [div_pow, window_pow_eight]
      field_simp

theorem shiftError_le_envelope {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    window N / (2*Real.sqrt (((N+1 : ℕ) : ℝ)*p*(1-p))) ≤
      (1/(2*Real.sqrt (p*(1-p)))) / window N := by
  have hv : 0 < p*(1-p) := mul_pos hp (by linarith)
  have hW := window_pos hN
  have hs : 0 < Real.sqrt (p*(1-p)) := Real.sqrt_pos.mpr hv
  have hD : 0 < Real.sqrt (((N+1 : ℕ) : ℝ)*p*(1-p)) := by positivity
  have hWs : window N ^ 2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hden : window N ^ 2 * Real.sqrt (p*(1-p)) ≤
      Real.sqrt (((N+1 : ℕ) : ℝ)*p*(1-p)) := by
    rw [hWs, mul_assoc, Real.sqrt_mul (Nat.cast_nonneg (N+1))]
    apply mul_le_mul_of_nonneg_right _ hs.le
    apply Real.sqrt_le_sqrt
    norm_cast
    omega
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity : 0 < 2*Real.sqrt (((N+1 : ℕ) : ℝ)*p*(1-p)))
    (by positivity : 0 < 2*Real.sqrt (p*(1-p))*window N)).mpr
  nlinarith

theorem finiteError_le_envelope {a N : ℕ} (ha : 2 ≤ a) (hN : 1 ≤ N)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {Z : ℝ}
    (hZ : 1/(2*((N : ℝ)+1)) ≤ Z) :
    (N : ℝ)*p*(1-p)/((min p (1-p)/(2*a))*(N : ℝ))^2 +
      ((N : ℝ)/((frequency a N : ℝ)*window N))^8/Z +
      window N/(2*Real.sqrt (((N+1 : ℕ) : ℝ)*p*(1-p))) ≤ errorEnvelope a p N := by
  have hcl : (N : ℝ)*p*(1-p)/((min p (1-p)/(2*a))*(N : ℝ))^2 =
      (p*(1-p)/(min p (1-p)/(2*a))^2)/(N : ℝ) := by
    field_simp
  rw [hcl, errorEnvelope]
  exact add_le_add (add_le_add le_rfl (filterTail_le_envelope (by omega) hN hZ))
    (shiftError_le_envelope hp hp1 hN)

theorem centerVariance_eventually {a : ℕ} (ha : 2 ≤ a) (m : ℕ)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop,
      (blocks a m (n+1) : ℝ)*(m : ℝ)^2/4 ≤
        ((min p (1-p)/(4*a))*((n+1 : ℕ) : ℝ))^2/2 := by
  let c : ℝ := min p (1-p)/(4*a)
  have hc : 0 < c := by dsimp [c]; positivity
  have hlarge := length_tendsto.eventually (eventually_ge_atTop ((m : ℝ)/(2*c^2)))
  filter_upwards [hlarge] with n hn
  have hk : (blocks a m (n+1) : ℝ)*(m : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by
    exact_mod_cast mainLength_le a m (n+1)
  have hm : (m : ℝ) ≤ 2*c^2*((n+1 : ℕ) : ℝ) := by
    have h := (div_le_iff₀ (by positivity : 0 < 2*c^2)).mp hn
    nlinarith
  have hN : (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have h2 := mul_le_mul_of_nonneg_right hm hN
  change _ ≤ (c*((n+1 : ℕ) : ℝ))^2/2
  nlinarith

theorem clipping_margins {a m N : ℕ} (ha : 2 ≤ a) (hN : 1 ≤ N)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {j : ℝ}
    (hj : |j-(mainLength a m N : ℝ)*p| < (min p (1-p)/(4*a))*(N : ℝ)) :
    j + (min p (1-p)/(2*a))*(N : ℝ) ≤ (N : ℝ)*p ∧
      (N : ℝ)*p + (min p (1-p)/(2*a))*(N : ℝ) ≤
        j+(reserveLength a m N : ℝ) := by
  have har : (0 : ℝ) < a := by positivity
  have hmin : 0 < min p (1-p) := lt_min hp (by linarith)
  have hmain : (mainLength a m N : ℝ)+(reserveLength a m N : ℝ) = N := by
    exact_mod_cast main_add_reserve a m N
  have hl : (N : ℝ)/(a : ℝ) ≤ reserveLength a m N := by
    apply (div_le_iff₀ har).mpr
    have hq : (frequency a N : ℝ) ≤ reserveLength a m N := by
      exact_mod_cast reserve_ge_frequency m ha hN
    have hh := mul_le_mul_of_nonneg_left hq har.le
    nlinarith [frequency_lower (by omega : 1 ≤ a) N]
  have hlmin := mul_le_mul_of_nonneg_right hl hmin.le
  have hlp := mul_le_mul_of_nonneg_left (min_le_left p (1-p))
    (Nat.cast_nonneg (reserveLength a m N) : (0 : ℝ) ≤ reserveLength a m N)
  have hlq := mul_le_mul_of_nonneg_left (min_le_right p (1-p))
    (Nat.cast_nonneg (reserveLength a m N) : (0 : ℝ) ≤ reserveLength a m N)
  have heq : (N : ℝ)/(a : ℝ)*min p (1-p) =
      4*((min p (1-p)/(4*a))*(N : ℝ)) := by field_simp
  have heq2 : (min p (1-p)/(2*a))*(N : ℝ) =
      2*((min p (1-p)/(4*a))*(N : ℝ)) := by field_simp; norm_num
  rw [heq] at hlmin
  rw [heq2]
  rcases abs_lt.mp hj with ⟨hlo, hhi⟩
  constructor <;> nlinarith

theorem finiteRate_le_envelope {a m N : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m) (hN : 1 ≤ N)
    {B C Z : ℝ} (hB : 1 ≤ B) (hC : 0 < C) (hZ : 1/(2*((N : ℝ)+1)) ≤ Z)
    (hbudget : C ≤ Real.exp (2*Real.pi*(frequency a N : ℝ)) *
      B^(blocks a m N)/Z * 2^(reserveLength a m N)) :
    Real.log C/(N : ℝ) ≤ Real.log B/(m : ℝ) + (Real.log 2+2*Real.pi)/(a : ℝ) +
      rateRemainder m N := by
  have hNr : (0 : ℝ) < N := by positivity
  have hmr : (0 : ℝ) < m := by positivity
  have har : (0 : ℝ) < a := by positivity
  have hBp : 0 < B := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  obtain ⟨hZp, hZi⟩ := normalizer_reciprocal hZ
  have hnum : 0 ≤ Real.exp (2*Real.pi*(frequency a N : ℝ))*B^(blocks a m N) := by
    positivity
  have hscale := mul_le_mul_of_nonneg_left hZi hnum
  have hscaled : C ≤ (2*((N : ℝ)+1)) * Real.exp (2*Real.pi*(frequency a N : ℝ)) *
      B^(blocks a m N) * 2^(reserveLength a m N) := by
    have h := mul_le_mul_of_nonneg_right hscale (by positivity : (0 : ℝ) ≤ 2^(reserveLength a m N))
    have heq : Real.exp (2*Real.pi*(frequency a N : ℝ))*B^(blocks a m N)*(1/Z) *
        2^(reserveLength a m N) =
        Real.exp (2*Real.pi*(frequency a N : ℝ))*B^(blocks a m N)/Z *
          2^(reserveLength a m N) := by ring
    rw [heq] at h
    exact hbudget.trans (by nlinarith [h])
  have hlog := Real.log_le_log hC hscaled
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_pow, Real.log_pow] at hlog
  have hk : (blocks a m N : ℝ) ≤ (N : ℝ)/(m : ℝ) := by
    apply (le_div_iff₀ hmr).mpr
    exact_mod_cast mainLength_le a m N
  have hklog := mul_le_mul_of_nonneg_right hk hlogB
  have hq := mul_le_mul_of_nonneg_left (frequency_upper a N) (by positivity : 0 ≤ 2*Real.pi)
  have hl := mul_le_mul_of_nonneg_right (reserve_upper ha hm hN) hlog2
  apply (div_le_iff₀ hNr).mpr
  unfold rateRemainder
  have heq : (Real.log B/(m : ℝ) + (Real.log 2+2*Real.pi)/(a : ℝ) +
      (((m : ℝ)+1)*Real.log 2 + 2*Real.pi + Real.log (2*((N : ℝ)+1)))/(N : ℝ))*(N : ℝ) =
      ((N : ℝ)/(m : ℝ))*Real.log B +
        2*Real.pi*((N : ℝ)/(a : ℝ)+1) +
        ((N : ℝ)/(a : ℝ)+(m : ℝ)+1)*Real.log 2 + Real.log (2*((N : ℝ)+1)) := by
    field_simp
    ring
  rw [heq]
  linarith

theorem fourierCost_le_of_eventual_approximation (P : LawSequence)
    (hP : ∀ n, IsLaw (P n)) (R : ℝ) (e b : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hstep : ∀ᶠ n : ℕ in atTop, ∃ ν : Word (n+1) → ℝ,
      IsLaw ν ∧ totalVariation (P n) ν ≤ e n ∧
        Real.log (fourierBudget ν)/((n+1 : ℕ) : ℝ) ≤ R+b n) :
    fourierCost P ≤ (R : EReal) := by
  classical
  let Good (n : ℕ) (ν : Word (n+1) → ℝ) : Prop :=
    IsLaw ν ∧ totalVariation (P n) ν ≤ e n ∧
      Real.log (fourierBudget ν)/((n+1 : ℕ) : ℝ) ≤ R+b n
  let Q : LawSequence := fun n => if h : ∃ ν, Good n ν then Classical.choose h else P n
  have hQlaw : ∀ n, IsLaw (Q n) := by
    intro n
    dsimp [Q]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact hP n
  have hQgood : ∀ᶠ n in atTop, Good n (Q n) := by
    filter_upwards [hstep] with n hn
    have hg : ∃ ν, Good n ν := hn
    simpa only [Q, dif_pos hg] using Classical.choose_spec hg
  let S : FourierApproximation P := {
    law := Q
    probability := hQlaw
    vanishing := squeeze_zero'
      (Eventually.of_forall fun n => totalVariation_nonneg (P n) (Q n))
      (hQgood.mono fun _ h => h.2.1) he
  }
  apply (fourierCost_le_rate S).trans
  have hrate : S.rate ≤ limsup (fun _ : ℕ => (R : EReal)) atTop := by
    apply limsup_le_of_vanishing_add hb
    filter_upwards [hQgood] with n hn
    simpa only [S, Nat.cast_add, Nat.cast_one] using hn.2.2
  simpa only [limsup_const] using hrate

theorem fixed_accuracy_law {a m N : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m) (hN : 1 ≤ N)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (μ : Word m → ℝ) (hμ : IsLaw μ)
    (hmean : ∑ s, μ s*(plusCount s : ℝ) = (m : ℝ)*p)
    (hscale : (blocks a m N : ℝ)*(m : ℝ)^2/4 ≤
      ((min p (1-p)/(4*a))*(N : ℝ))^2/2) :
    ∃ ν : Word N → ℝ, IsLaw ν ∧
      totalVariation (BellTensorPower.productLaw p N) ν ≤ errorEnvelope a p N ∧
      Real.log (fourierBudget ν)/(N : ℝ) ≤
        Real.log (fourierBudget μ)/(m : ℝ) + (Real.log 2+2*Real.pi)/(a : ℝ) +
          rateRemainder m N := by
  let k := blocks a m N
  let l := reserveLength a m N
  let q := frequency a N
  have hlen : k*m+l = N := main_add_reserve a m N
  have hq : 0 < q := frequency_pos a N
  have hrep : IsLaw (repeatLaw μ k) :=
    ⟨repeatLaw_nonneg hμ.1 k, repeatLaw_normalized hμ.2 k⟩
  have hcenterRadius : 0 < (min p (1-p)/(4*a))*(N : ℝ) := by positivity
  obtain ⟨j, hj, hjmass⟩ := exists_repeatLaw_center_atom μ k p
    ((min p (1-p)/(4*a))*(N : ℝ)) hμ.1 hμ.2 hmean hcenterRadius hscale
  have hjmain : |(j.val : ℝ)-(mainLength a m N : ℝ)*p| <
      (min p (1-p)/(4*a))*(N : ℝ) := by
    simpa only [mainLength, Nat.cast_mul] using hj
  let Z := filterNormalizer (repeatLaw μ k) (sourceFilter q 4 (N : ℝ) (j.val : ℤ))
  have hZmain : 1/(2*((k*m : ℕ)+1 : ℝ)) ≤ Z :=
    hjmass.trans (sourceFilterNormalizer_ge_plusMass (repeatLaw μ k) hrep.1 hq 4 N j)
  have hZ : 1/(2*((N : ℝ)+1)) ≤ Z := by
    refine le_trans ?_ hZmain
    apply one_div_le_one_div_of_le (by positivity)
    have hml : ((k*m : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast mainLength_le a m N
    linarith
  have hZpos := (normalizer_reciprocal hZ).1
  have hmargins := clipping_margins ha hN hp hp1 hjmain
  have hd : 0 < (min p (1-p)/(2*a))*(N : ℝ) := by positivity
  have hjlo : (0 : ℤ) ≤ (j.val : ℤ) := by omega
  have hjhi : (j.val : ℤ) ≤ ((k*m : ℕ) : ℤ) := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  have hproto := finite_iid_protocol (l := l) (repeatLaw μ k) hrep hp hp1 hq 4
    (j.val : ℤ) hjlo hjhi (by omega : 0 < k*m+l) (window N)
    ((min p (1-p)/(2*a))*(N : ℝ)) (window_pos hN) hd
    (by simpa only [hlen, Int.cast_natCast] using hmargins.1)
    (by simpa only [hlen, Int.cast_natCast] using hmargins.2)
    (by simpa only [hlen] using hZpos)
  rw [hlen] at hproto
  obtain ⟨ν, hν, he, hb⟩ := hproto
  refine ⟨ν, hν, ?_, ?_⟩
  · exact he.trans (finiteError_le_envelope ha hN hp hp1 hZ)
  · have hB := BellAsymptotic.fourierBudget_ge_one hμ.2
    have hC := lt_of_lt_of_le zero_lt_one (BellAsymptotic.fourierBudget_ge_one hν.2)
    apply finiteRate_le_envelope ha hm hN hB hC hZ
    have hexp : Real.pi*(4 : ℝ)*(q : ℝ)/2 = 2*Real.pi*(q : ℝ) := by ring
    simpa only [Nat.cast_ofNat, budget_repeatLaw, hexp] using hb

/-- For every fixed accuracy parameter, the actual construction gives a
normalized approximation at all lengths and the stated rate overhead. -/
theorem fixed_accuracy_cost {a m : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (μ : Word m → ℝ) (hμ : IsLaw μ)
    (hmean : ∑ s, μ s*(plusCount s : ℝ) = (m : ℝ)*p) :
    fourierCost (fun n => BellTensorPower.productLaw p (n+1)) ≤
      ((Real.log (fourierBudget μ)/(m : ℝ) + (Real.log 2+2*Real.pi)/(a : ℝ) : ℝ) : EReal) := by
  apply fourierCost_le_of_eventual_approximation _
    (fun n => ⟨BellTensorPower.productLaw_nonneg hp.le hp1.le _,
      BellTensorPower.productLaw_sum p _⟩) _
    (fun n => errorEnvelope a p (n+1)) (fun n => rateRemainder m (n+1))
    (errorEnvelope_tendsto a p) (rateRemainder_tendsto m)
  filter_upwards [centerVariance_eventually ha m hp hp1] with n hn
  exact fixed_accuracy_law ha hm (by omega) hp hp1 μ hμ hmean hn

/-- A correct mean of one finite block suffices for the actual product
approximation cost. All integer target lengths are covered. -/
theorem mean_block_sufficient {m : ℕ} (hm : 1 ≤ m)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (μ : Word m → ℝ) (hμ : IsLaw μ)
    (hmean : ∑ s, μ s*(plusCount s : ℝ) = (m : ℝ)*p) :
    fourierCost (fun n => BellTensorPower.productLaw p (n+1)) ≤
      ((Real.log (fourierBudget μ)/(m : ℝ) : ℝ) : EReal) := by
  have hlim : Tendsto (fun a : ℕ =>
      ((Real.log (fourierBudget μ)/(m : ℝ) + (Real.log 2+2*Real.pi)/(a : ℝ) : ℝ) : EReal))
      atTop (𝓝 ((Real.log (fourierBudget μ)/(m : ℝ) : ℝ) : EReal)) := by
    have hreal := (tendsto_const_nhds (x := Real.log (fourierBudget μ)/(m : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2+2*Real.pi))
    simpa only [Function.comp_def, add_zero] using
      continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with a ha
  exact fixed_accuracy_cost ha hm hp hp1 μ hμ hmean

end Extensions.BellMeanSufficiency
