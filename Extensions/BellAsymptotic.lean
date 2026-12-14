import Extensions.BellFormationOptimum
import Extensions.BellTensorPower
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Asymptotic operational Fourier formulation for Bell-sign mixtures

All target sequences in this module live on `n+1` signs. Rates use natural
logarithms and the actual extended-real limsup, including unbounded resource
sequences. The operational definition quantifies over actual completely
positive trace-preserving maps whose partial-transpose conjugates are
completely positive. The final equivalence specializes the finite theorem;
its scalar normalization and integer-rounding overheads vanish per sign.
-/

noncomputable section

namespace Extensions.BellAsymptotic

open Finset Filter BellWalsh BellTraceNorm BellFormationOptimum
open BellProgramCompactness (feasible error)
open BellChannelRepresentation (CompletelyPositive transposeConjugate)
open scoped Topology

variable {n : ℕ}

def IsLaw (p : Word n → ℝ) : Prop :=
  (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1

def mass (q : Word n → ℝ) : ℝ := ∑ s, q s

def totalVariation (p q : Word n → ℝ) : ℝ :=
  (∑ s, |p s - q s|) / 2

def normalize (p q : Word n → ℝ) : Word n → ℝ :=
  if 0 < mass q then (fun s => q s / mass q) else p

theorem totalVariation_nonneg (p q : Word n → ℝ) :
    0 ≤ totalVariation p q := by
  unfold totalVariation
  positivity

theorem totalVariation_self (p : Word n → ℝ) : totalVariation p p = 0 := by
  simp [totalVariation]

theorem error_eq_totalVariation {p q : Word n → ℝ} (hq : mass q = 1) :
    error p q = totalVariation p q := by
  have hsum : ∑ s, q s = 1 := hq
  simp [error, totalVariation, hsum]

theorem error_nonneg {p q : Word n → ℝ} (hq : mass q ≤ 1) : 0 ≤ error p q := by
  have h : 0 ≤ ∑ s, |p s - q s| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold error
  dsimp [mass] at hq
  linarith

theorem mass_defect_le_twice_error (p q : Word n → ℝ) :
    1 - mass q ≤ 2 * error p q := by
  have h : 0 ≤ ∑ s, |p s - q s| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold error mass
  linarith

theorem fourierBudget_ge_one {p : Word n → ℝ} (hp : mass p = 1) :
    1 ≤ fourierBudget p := by
  have h := Finset.single_le_sum (fun u (_ : u ∈ (univ : Finset (Word n))) =>
    abs_nonneg (transform p u)) (Finset.mem_univ (zeroWord n))
  have hsum : ∑ s, p s = 1 := hp
  simpa only [transform_zero, hsum, abs_one, fourierBudget] using h

theorem fourierBudget_div (q : Word n → ℝ) (c : ℝ) :
    fourierBudget (fun s => q s / c) = fourierBudget q / |c| := by
  unfold fourierBudget transform
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, abs_div]

theorem fourierBudget_le_dimension {p : Word n → ℝ} (hp : IsLaw p) :
    fourierBudget p ≤ (2 : ℝ) ^ n := by
  have htransform (u : Word n) : |transform p u| ≤ 1 := by
    calc
      |transform p u| ≤ ∑ s, |p s * character s u| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s, p s := by
        apply Finset.sum_congr rfl
        intro s _
        rw [abs_mul, abs_of_nonneg (hp.1 s), character_abs, mul_one]
      _ = 1 := hp.2
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset (Word n))) => htransform u
  simpa [fourierBudget, card_word] using hsum

theorem normalize_isLaw {p q : Word n → ℝ} (hp : IsLaw p)
    (hq : ∀ s, 0 ≤ q s) : IsLaw (normalize p q) := by
  by_cases hm : 0 < mass q
  · refine ⟨fun s => ?_, ?_⟩
    · simpa only [normalize, if_pos hm] using div_nonneg (hq s) hm.le
    · simp only [normalize, if_pos hm, ← Finset.sum_div]
      exact div_self hm.ne'
  · simpa only [normalize, if_neg hm] using hp

theorem totalVariation_div_le_error {p q : Word n → ℝ}
    (hq : ∀ s, 0 ≤ q s) (hm : 0 < mass q) (hmle : mass q ≤ 1) :
    totalVariation p (fun s => q s / mass q) ≤ error p q := by
  have hpoint (s : Word n) :
      |p s - q s / mass q| ≤ |p s - q s| + (q s / mass q - q s) := by
    have hqm : q s ≤ q s / mass q := by
      apply (le_div_iff₀ hm).mpr
      exact mul_le_of_le_one_right (hq s) hmle
    calc
      |p s - q s / mass q| = |(p s - q s) + (q s - q s / mass q)| := by
        congr 1
        ring
      _ ≤ |p s - q s| + |q s - q s / mass q| := abs_add_le _ _
      _ = |p s - q s| + (q s / mass q - q s) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hqm)]
        ring
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ (univ : Finset (Word n))) => hpoint s
  have hdiv : (∑ s, q s) / mass q = 1 := div_self hm.ne'
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, hdiv] at hsum
  unfold totalVariation error
  linarith

theorem totalVariation_normalize_le_error {p q : Word n → ℝ}
    (hq : ∀ s, 0 ≤ q s) (hmle : mass q ≤ 1) :
    totalVariation p (normalize p q) ≤ error p q := by
  by_cases hm : 0 < mass q
  · simpa only [normalize, if_pos hm] using totalVariation_div_le_error (p := p) hq hm hmle
  · simpa only [normalize, if_neg hm, totalVariation_self] using
      (error_nonneg (p := p) hmle)

theorem fourierBudget_normalize {p q : Word n → ℝ} (hm : 0 < mass q) :
    fourierBudget (normalize p q) = fourierBudget q / mass q := by
  simpa only [normalize, if_pos hm, abs_of_pos hm] using fourierBudget_div q (mass q)

theorem fourierBudget_normalize_le {p q : Word n → ℝ} {M : ℝ}
    (hm : 0 < mass q) (hB : fourierBudget q ≤ M) :
    fourierBudget (normalize p q) ≤ M / mass q := by
  rw [fourierBudget_normalize hm]
  exact div_le_div_of_nonneg_right hB hm.le

theorem fourierBudget_normalize_le_twice {p q : Word n → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hm : (1 / 2 : ℝ) ≤ mass q) (hB : fourierBudget q ≤ M) :
    fourierBudget (normalize p q) ≤ 2 * M := by
  have hmpos : 0 < mass q := by linarith
  rw [fourierBudget_normalize hmpos]
  apply (div_le_iff₀ hmpos).mpr
  have hprod := mul_le_mul_of_nonneg_left hm hM
  nlinarith

theorem ceil_budget_pos {p : Word n → ℝ} (hp : mass p = 1) :
    1 ≤ ⌈fourierBudget p⌉₊ := by
  apply Nat.one_le_ceil_iff.mpr
  exact lt_of_lt_of_le zero_lt_one (fourierBudget_ge_one hp)

theorem ceil_budget_le_twice {p : Word n → ℝ} (hp : mass p = 1) :
    (⌈fourierBudget p⌉₊ : ℝ) ≤ 2 * fourierBudget p := by
  have hB := fourierBudget_ge_one hp
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ fourierBudget p by linarith)
  linarith

abbrev LawSequence := (n : ℕ) → Word (n + 1) → ℝ

abbrev TargetSequence := (n : ℕ) → Mat (Word (n + 1) × Word (n + 1))

abbrev QuantumMap (n M : ℕ) :=
  Mat (Fin M × Fin M) →ₗ[ℂ] Mat (Word (n + 1) × Word (n + 1))

def IsPPTMap {n M : ℕ} (F : QuantumMap n M) : Prop :=
  CompletelyPositive F ∧ (∀ rho, (F rho).trace = rho.trace) ∧
    CompletelyPositive (transposeConjugate F)

/-- Actual CP/TP/PPT preparation maps, integer resource ranks, and global
trace-distance convergence to the supplied matrices. -/
structure QuantumApproximation (rho : TargetSequence) where
  rank : ℕ → ℕ
  rank_pos : ∀ n, 1 ≤ rank n
  channel : (n : ℕ) → QuantumMap n (rank n)
  admissible : ∀ n, IsPPTMap (channel n)
  vanishing : Tendsto (fun n =>
    traceDistance (rho n) (channel n BellChannelInput.bell)) atTop (𝓝 0)

/-- Genuine probability laws converging to the target in total variation. -/
structure FourierApproximation (P : LawSequence) where
  law : LawSequence
  probability : ∀ n, IsLaw (law n)
  vanishing : Tendsto (fun n => totalVariation (P n) (law n)) atTop (𝓝 0)

/-- Natural-log rate, with the extended-real limsup retaining infinite rates. -/
def upperRate (a : ℕ → ℝ) : EReal :=
  limsup (fun n => ((Real.log (a n) / ((n : ℝ) + 1) : ℝ) : EReal)) atTop

def QuantumApproximation.rate {rho : TargetSequence} (S : QuantumApproximation rho) : EReal :=
  upperRate (fun n => (S.rank n : ℝ))

def FourierApproximation.rate {P : LawSequence} (S : FourierApproximation P) : EReal :=
  upperRate (fun n => fourierBudget (S.law n))

theorem limsup_le_of_vanishing_add {a b e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (hab : ∀ᶠ n in atTop, a n ≤ b n + e n) :
    limsup (fun n => (a n : EReal)) atTop ≤
      limsup (fun n => (b n : EReal)) atTop := by
  have he' : Tendsto (fun n => (e n : EReal)) atTop (𝓝 (0 : EReal)) := by
    simpa only [Function.comp_def, EReal.coe_zero] using
      continuous_coe_real_ereal.continuousAt.tendsto.comp he
  have helim : limsup (fun n => (e n : EReal)) atTop = 0 := he'.limsup_eq
  calc
    limsup (fun n => (a n : EReal)) atTop ≤
        limsup (fun n => (b n : EReal) + (e n : EReal)) atTop := by
      refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
      filter_upwards [hab] with n hn
      simpa only [← EReal.coe_add, EReal.coe_le_coe_iff] using hn
    _ ≤ limsup (fun n => (b n : EReal)) atTop +
        limsup (fun n => (e n : EReal)) atTop := by
      exact EReal.limsup_add_le (Or.inr (by simp [helim])) (Or.inr (by simp [helim]))
    _ = limsup (fun n => (b n : EReal)) atTop := by rw [helim, add_zero]

theorem log_two_over_length_tendsto :
    Tendsto (fun n : ℕ => Real.log 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [mul_zero, mul_one_div] using
    (tendsto_const_nhds (x := Real.log 2)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem upperRate_le_of_eventually_le_twice {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hab : ∀ᶠ n in atTop, a n ≤ 2 * b n) : upperRate a ≤ upperRate b := by
  apply limsup_le_of_vanishing_add log_two_over_length_tendsto
  filter_upwards [hab] with n hn
  have hlog := Real.log_le_log (ha n) hn
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (hb n).ne'] at hlog
  calc
    Real.log (a n) / ((n : ℝ) + 1) ≤
        (Real.log 2 + Real.log (b n)) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by positivity)
    _ = Real.log (b n) / ((n : ℝ) + 1) + Real.log 2 / ((n : ℝ) + 1) := by ring

theorem upperRate_nonneg {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ a n) : 0 ≤ upperRate a := by
  have h : limsup (fun _ : ℕ => (0 : EReal)) atTop ≤ upperRate a := by
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    exact Filter.Eventually.of_forall fun n => by
      apply EReal.coe_le_coe_iff.mpr
      exact div_nonneg (Real.log_nonneg (ha n)) (by positivity)
  simpa only [limsup_const] using h

theorem FourierApproximation.rate_nonneg {P : LawSequence} (S : FourierApproximation P) :
    0 ≤ S.rate := upperRate_nonneg fun n => fourierBudget_ge_one (S.probability n).2

theorem QuantumApproximation.rate_nonneg {rho : TargetSequence}
    (S : QuantumApproximation rho) : 0 ≤ S.rate := by
  apply upperRate_nonneg
  intro n
  exact_mod_cast S.rank_pos n

theorem FourierApproximation.rate_le_log_two {P : LawSequence} (S : FourierApproximation P) :
    S.rate ≤ (Real.log 2 : EReal) := by
  have hpoint (n : ℕ) :
      Real.log (fourierBudget (S.law n)) / ((n : ℝ) + 1) ≤ Real.log 2 := by
    have hpos : 0 < fourierBudget (S.law n) :=
      lt_of_lt_of_le zero_lt_one (fourierBudget_ge_one (S.probability n).2)
    have hlog := Real.log_le_log hpos (fourierBudget_le_dimension (S.probability n))
    rw [Real.log_pow] at hlog
    calc
      Real.log (fourierBudget (S.law n)) / ((n : ℝ) + 1) ≤
          ((n + 1 : ℕ) : ℝ) * Real.log 2 / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right hlog (by positivity)
      _ = Real.log 2 := by
        rw [Nat.cast_add, Nat.cast_one]
        field_simp
  have h : S.rate ≤ limsup (fun _ : ℕ => (Real.log 2 : EReal)) atTop := by
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    exact Filter.Eventually.of_forall fun n => EReal.coe_le_coe_iff.mpr (hpoint n)
  simpa only [limsup_const] using h

theorem mass_tendsto_one_of_error {P q : LawSequence}
    (hm : ∀ n, mass (q n) ≤ 1)
    (he : Tendsto (fun n => error (P n) (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => mass (q n)) atTop (𝓝 1) := by
  have hdefect : Tendsto (fun n => 1 - mass (q n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sub_nonneg.mpr (hm n))
      (fun n => mass_defect_le_twice_error (P n) (q n))
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul he
  simpa only [sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hdefect

theorem operational_born_feasible (n M : ℕ) (hM : 1 ≤ M)
    (F : QuantumMap n M) (hF : IsPPTMap F) :
    feasible (M : ℝ) (born (F BellChannelInput.bell)) := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨L, hL⟩ := BellChannelRepresentation.operational_channel F hF.1 hF.2.1 hF.2.2
  simpa only [Fintype.card_fin, hL] using channel_born_feasible L

theorem operational_born_error_lower (n M : ℕ) (hM : 1 ≤ M)
    (p : Word (n + 1) → ℝ) (hp : IsLaw p)
    (F : QuantumMap n M) (hF : IsPPTMap F) :
    error p (born (F BellChannelInput.bell)) ≤
      traceDistance (mixture p) (F BellChannelInput.bell) := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨L, hL⟩ := BellChannelRepresentation.operational_channel F hF.1 hF.2.1 hF.2.2
  simpa only [hL] using channel_error_lower p hp.1 hp.2 L

def QuantumApproximation.measured {rho : TargetSequence} (S : QuantumApproximation rho) :
    LawSequence := fun n => born (S.channel n BellChannelInput.bell)

theorem QuantumApproximation.measured_feasible {rho : TargetSequence}
    (S : QuantumApproximation rho) (n : ℕ) : feasible (S.rank n : ℝ) (S.measured n) :=
  operational_born_feasible n (S.rank n) (S.rank_pos n) (S.channel n) (S.admissible n)

theorem QuantumApproximation.measured_error_lower {P : LawSequence}
    (S : QuantumApproximation (fun n => mixture (P n))) (hP : ∀ n, IsLaw (P n)) (n : ℕ) :
    error (P n) (S.measured n) ≤
      traceDistance (mixture (P n)) (S.channel n BellChannelInput.bell) :=
  operational_born_error_lower n (S.rank n) (S.rank_pos n) (P n) (hP n)
    (S.channel n) (S.admissible n)

theorem QuantumApproximation.measured_mass_tendsto {P : LawSequence}
    (S : QuantumApproximation (fun n => mixture (P n))) (hP : ∀ n, IsLaw (P n)) :
    Tendsto (fun n => mass (S.measured n)) atTop (𝓝 1) := by
  apply mass_tendsto_one_of_error (P := P) (fun n => (S.measured_feasible n).2.1)
  exact squeeze_zero (fun n => error_nonneg (S.measured_feasible n).2.1)
    (S.measured_error_lower hP) S.vanishing

/-- Normalize the actual Bell measurement of every output. Zero-mass
initial terms are replaced by the normalized target itself. -/
def QuantumApproximation.toFourier {P : LawSequence}
    (S : QuantumApproximation (fun n => mixture (P n))) (hP : ∀ n, IsLaw (P n)) :
    FourierApproximation P where
  law n := normalize (P n) (S.measured n)
  probability n := normalize_isLaw (hP n) (S.measured_feasible n).1
  vanishing := squeeze_zero
    (fun n => totalVariation_nonneg (P n) (normalize (P n) (S.measured n)))
    (fun n => (totalVariation_normalize_le_error
      (S.measured_feasible n).1 (S.measured_feasible n).2.1).trans
        (S.measured_error_lower hP n)) S.vanishing

theorem QuantumApproximation.toFourier_rate_le {P : LawSequence}
    (S : QuantumApproximation (fun n => mixture (P n))) (hP : ∀ n, IsLaw (P n)) :
    (S.toFourier hP).rate ≤ S.rate := by
  apply upperRate_le_of_eventually_le_twice
  · intro n
    exact lt_of_lt_of_le zero_lt_one
      (fourierBudget_ge_one ((S.toFourier hP).probability n).2)
  · intro n
    exact lt_of_lt_of_le zero_lt_one (by exact_mod_cast S.rank_pos n)
  · have hm : ∀ᶠ n in atTop, (1 / 2 : ℝ) < mass (S.measured n) :=
      (tendsto_order.1 (S.measured_mass_tendsto hP)).1 (1 / 2) (by norm_num)
    filter_upwards [hm] with n hn
    exact fourierBudget_normalize_le_twice (Nat.cast_nonneg _) hn.le
      (S.measured_feasible n).2.2

/-- Every normalized Fourier approximation produces actual channels using
the integer ceiling of its literal Fourier budget at every length. -/
def FourierApproximation.toQuantum {P : LawSequence}
    (S : FourierApproximation P) (hP : ∀ n, IsLaw (P n)) :
    QuantumApproximation (fun n => mixture (P n)) := by
  classical
  let M : ℕ → ℕ := fun n => ⌈fourierBudget (S.law n)⌉₊
  have hM : ∀ n, 1 ≤ M n := fun n => ceil_budget_pos (S.probability n).2
  have hstep (n : ℕ) : ∃ F : QuantumMap n (M n), IsPPTMap F ∧
      traceDistance (mixture (P n)) (F BellChannelInput.bell) ≤
        totalVariation (P n) (S.law n) := by
    have hfeas : feasible (M n : ℝ) (S.law n) :=
      ⟨(S.probability n).1, (S.probability n).2.le, Nat.le_ceil _⟩
    have herr : error (P n) (S.law n) ≤ totalVariation (P n) (S.law n) :=
      (error_eq_totalVariation (S.probability n).2).le
    obtain ⟨F, hcp, htp, hppt, he⟩ :=
      (operational_finite_error_iff (Nat.zero_lt_succ n) (M n) (hM n)
        (P n) (hP n).1 (hP n).2 (totalVariation (P n) (S.law n))).mpr
          ⟨S.law n, hfeas, herr⟩
    exact ⟨F, ⟨hcp, htp, hppt⟩, he⟩
  choose F hF herror using hstep
  exact {
    rank := M
    rank_pos := hM
    channel := F
    admissible := hF
    vanishing := squeeze_zero (fun n => traceDistance_nonneg _ _) herror S.vanishing
  }

theorem FourierApproximation.toQuantum_rank {P : LawSequence}
    (S : FourierApproximation P) (hP : ∀ n, IsLaw (P n)) (n : ℕ) :
    (S.toQuantum hP).rank n = ⌈fourierBudget (S.law n)⌉₊ := rfl

theorem FourierApproximation.toQuantum_rate_le {P : LawSequence}
    (S : FourierApproximation P) (hP : ∀ n, IsLaw (P n)) :
    (S.toQuantum hP).rate ≤ S.rate := by
  apply upperRate_le_of_eventually_le_twice
  · intro n
    exact lt_of_lt_of_le zero_lt_one (by exact_mod_cast (S.toQuantum hP).rank_pos n)
  · intro n
    exact lt_of_lt_of_le zero_lt_one (fourierBudget_ge_one (S.probability n).2)
  · exact Filter.Eventually.of_forall fun n => ceil_budget_le_twice (S.probability n).2

def QuantumAchievable (rho : TargetSequence) (R : EReal) : Prop :=
  ∃ S : QuantumApproximation rho, S.rate ≤ R

def FourierAchievable (P : LawSequence) (R : EReal) : Prop :=
  ∃ S : FourierApproximation P, S.rate ≤ R

/-- Equality of achievable upper-rate sets, with actual channels and actual
extended-real limsup rates on both sides. -/
theorem achievable_iff (P : LawSequence) (hP : ∀ n, IsLaw (P n)) (R : EReal) :
    QuantumAchievable (fun n => mixture (P n)) R ↔ FourierAchievable P R := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S.toFourier hP, (S.toFourier_rate_le hP).trans hS⟩
  · rintro ⟨S, hS⟩
    exact ⟨S.toQuantum hP, (S.toQuantum_rate_le hP).trans hS⟩

theorem achievable_sets_eq (P : LawSequence) (hP : ∀ n, IsLaw (P n)) :
    {R | QuantumAchievable (fun n => mixture (P n)) R} =
      {R | FourierAchievable P R} := by
  ext R
  exact achievable_iff P hP R

/-- Infimum of the actual limsup resource rates of all vanishing-error
operational preparations. An empty set has value `⊤`. -/
def quantumCost (rho : TargetSequence) : EReal :=
  sInf (Set.range (QuantumApproximation.rate (rho := rho)))

/-- Infimum of actual limsup Fourier rates of normalized approximations. -/
def fourierCost (P : LawSequence) : EReal :=
  sInf (Set.range (FourierApproximation.rate (P := P)))

theorem quantumCost_le_rate {rho : TargetSequence} (S : QuantumApproximation rho) :
    quantumCost rho ≤ S.rate := sInf_le ⟨S, rfl⟩

theorem fourierCost_le_rate {P : LawSequence} (S : FourierApproximation P) :
    fourierCost P ≤ S.rate := sInf_le ⟨S, rfl⟩

theorem quantumCost_nonneg (rho : TargetSequence) : 0 ≤ quantumCost rho := by
  apply le_sInf
  rintro r ⟨S, rfl⟩
  exact S.rate_nonneg

theorem fourierCost_nonneg (P : LawSequence) : 0 ≤ fourierCost P := by
  apply le_sInf
  rintro r ⟨S, rfl⟩
  exact S.rate_nonneg

def FourierApproximation.self (P : LawSequence) (hP : ∀ n, IsLaw (P n)) :
    FourierApproximation P where
  law := P
  probability := hP
  vanishing := by
    simpa only [totalVariation_self] using (tendsto_const_nhds (x := (0 : ℝ)))

theorem fourierCost_le_log_two (P : LawSequence) (hP : ∀ n, IsLaw (P n)) :
    fourierCost P ≤ (Real.log 2 : EReal) :=
  (fourierCost_le_rate (FourierApproximation.self P hP)).trans
    (FourierApproximation.self P hP).rate_le_log_two

/-- Asymptotic Fourier formulation for arbitrary normalized target laws.
No asymptotic operational bridge or normalization premise is supplied. -/
theorem asymptotic_fourier_cost (P : LawSequence) (hP : ∀ n, IsLaw (P n)) :
    quantumCost (fun n => mixture (P n)) = fourierCost P := by
  apply le_antisymm
  · apply le_sInf
    rintro r ⟨S, rfl⟩
    exact (quantumCost_le_rate (S.toQuantum hP)).trans (S.toQuantum_rate_le hP)
  · apply le_sInf
    rintro r ⟨S, rfl⟩
    exact (fourierCost_le_rate (S.toFourier hP)).trans (S.toFourier_rate_le hP)

theorem quantumCost_bounds (P : LawSequence) (hP : ∀ n, IsLaw (P n)) :
    0 ≤ quantumCost (fun n => mixture (P n)) ∧
      quantumCost (fun n => mixture (P n)) ≤ (Real.log 2 : EReal) := by
  rw [asymptotic_fourier_cost P hP]
  exact ⟨fourierCost_nonneg P, fourierCost_le_log_two P hP⟩

/-- The same rate-set equivalence for literal i.i.d. tensor-power targets,
under the explicit local-factor regrouping proved in `BellTensorPower`. -/
theorem iid_achievable_iff (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (R : EReal) :
    QuantumAchievable (fun n => BellTensorPower.groupedTensor p (n + 1)) R ↔
      FourierAchievable (fun n => BellTensorPower.productLaw p (n + 1)) R := by
  simpa only [BellTensorPower.groupedTensor_eq_mixture] using
    achievable_iff (fun n => BellTensorPower.productLaw p (n + 1))
      (fun n => ⟨BellTensorPower.productLaw_nonneg hp hp1 (n + 1),
        BellTensorPower.productLaw_sum p (n + 1)⟩) R

/-- The manuscript's asymptotic Fourier cost identity for actual i.i.d.
Bell states, in natural-log units, including all endpoint probabilities. -/
theorem iid_asymptotic_fourier_cost (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    quantumCost (fun n => BellTensorPower.groupedTensor p (n + 1)) =
      fourierCost (fun n => BellTensorPower.productLaw p (n + 1)) := by
  simpa only [BellTensorPower.groupedTensor_eq_mixture] using
    asymptotic_fourier_cost (fun n => BellTensorPower.productLaw p (n + 1))
      (fun n => ⟨BellTensorPower.productLaw_nonneg hp hp1 (n + 1),
        BellTensorPower.productLaw_sum p (n + 1)⟩)

end Extensions.BellAsymptotic
