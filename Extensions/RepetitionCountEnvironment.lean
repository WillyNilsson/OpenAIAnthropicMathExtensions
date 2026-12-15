import Extensions.RepetitionCountLatent
import Extensions.RepetitionIidMoments

/-!
# Concentration of the actual diagonal/residual pair environment

All random variables are functions of the literal finite iid environment.
Exact one-site centering and the product second-moment identity yield a good
environment of probability at least one half.
-/

noncomputable section
namespace Extensions.RepetitionCountEnvironment

open Finset RepetitionClassical RepetitionCountLaw RepetitionIidMoments
open scoped Classical

variable {A P : Type*} [Fintype A] [Fintype P] [DecidableEq P]

omit [Fintype A] [DecidableEq P] in
theorem diagonalSites_card (e : P → Option (A × A)) :
    Fintype.card (diagonalSites e) = count e none := by
  convert! Fintype.card_subtype (fun i => e i = none)
  unfold count
  congr 1
  ext i
  simp

omit [Fintype A] [DecidableEq P] in
theorem diagonalSites_card_eq_sum (e : P → Option (A × A)) :
    Fintype.card (diagonalSites e) = ∑ i, if e i = none then 1 else 0 := by
  rw [diagonalSites_card]
  unfold count
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  split_ifs <;> rfl

omit [DecidableEq P] in
/-- The literal residual count plus the diagonal contribution uses exactly two sites per pair. -/
theorem sum_residualCount (e : P → Option (A × A)) :
    (∑ a, residualCount e a) + 2 * Fintype.card (diagonalSites e) = 2 * Fintype.card P := by
  unfold residualCount
  rw [Finset.sum_comm, diagonalSites_card_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have he (i : P) :
      (∑ a : A, match e i with
        | none => (0:ℕ)
        | some z => (if z.1 = a then 1 else 0) + (if z.2 = a then 1 else 0)) +
      2 * (if e i = none then 1 else 0) = 2 := by
    cases h : e i with
    | none => simp
    | some z => simp [sum_add_distrib]
  calc
    _ = ∑ _ : P, (2:ℕ) := sum_congr rfl (fun i _ => he i)
    _ = _ := by simp [mul_comm]

/-- Centered residual contribution from one environment letter. -/
def residualCentered (r : A → ℝ) (a : A) : Option (A × A) → ℝ
  | none => 0
  | some z => (if z.1 = a then 1 else 0) + (if z.2 = a then 1 else 0) - 2*r a

omit [Fintype A] [DecidableEq P] in
theorem residual_centered_sum (r : A → ℝ) (a : A) (e : P → Option (A × A)) :
    (∑ i, residualCentered r a (e i)) =
      (residualCount e a : ℝ) -
        2*((Fintype.card P : ℝ) - Fintype.card (diagonalSites e))*r a := by
  let b (i : P) : ℕ := match e i with
        | none => (0:ℕ)
        | some z => (if z.1 = a then 1 else 0) + (if z.2 = a then 1 else 0)
  have he (i : P) : residualCentered r a (e i) = (b i : ℝ) +
      2*r a*(if e i = none then (1:ℝ) else 0) - 2*r a := by
    cases h : e i with
    | none => simp [residualCentered, b, h]
    | some z => simp only [residualCentered, b, h, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, Option.some_ne_none, if_false, mul_zero, add_zero]
  have hm : (∑ i, if e i = none then (1:ℝ) else 0) = Fintype.card (diagonalSites e) := by
    exact_mod_cast (diagonalSites_card_eq_sum e).symm
  have hb : (∑ i, (b i : ℝ)) = (residualCount e a : ℝ) := by
    rw [← Nat.cast_sum]
    rfl
  simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, hb, hm]
  ring

omit [Fintype P] [DecidableEq P] in
theorem pair_indicator_first (ν : A × A → ℝ) (a : A) :
    expectation ν (fun z => if z.1 = a then 1 else 0) = ∑ b, ν (a,b) := by
  simp only [expectation, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    ]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, if_true]

omit [Fintype P] [DecidableEq P] in
theorem pair_indicator_second (ν : A × A → ℝ) (a : A) :
    expectation ν (fun z => if z.2 = a then 1 else 0) = ∑ b, ν (b,a) := by
  simp only [expectation, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, if_true]

omit [Fintype P] [DecidableEq P] in
theorem residualCentered_mean (c : ℝ) (ν : A × A → ℝ) (r : A → ℝ)
    (hν : IsProb ν) (hrow : ∀ a, ∑ b, ν (a,b) = r a)
    (hcol : ∀ a, ∑ b, ν (b,a) = r a) (a : A) :
    expectation (environment c ν) (residualCentered r a) = 0 := by
  have hm : expectation ν (fun z =>
      (if z.1 = a then 1 else 0) + (if z.2 = a then 1 else 0) - 2*r a) = 0 := by
    rw [expectation_sub, expectation_add, pair_indicator_first, pair_indicator_second,
      expectation_const ν hν, hrow, hcol]
    ring
  simp only [expectation, Fintype.sum_option, environment, residualCentered,
    mul_zero, zero_add, mul_assoc, ← mul_sum]
  change (1-c) * expectation ν (fun z =>
    (if z.1 = a then 1 else 0) + (if z.2 = a then 1 else 0) - 2*r a) = 0
  rw [hm, mul_zero]

omit [Fintype P] [DecidableEq P] in
theorem residualCentered_sq_le (r : A → ℝ) (hr : IsProb r) (a : A)
    (z : Option (A × A)) : (residualCentered r a z)^2 ≤ 4 := by
  have hra := hr.1 a
  have hra1 : r a ≤ 1 :=
    (single_le_sum (fun b (_ : b ∈ univ) => hr.1 b) (mem_univ a)).trans_eq hr.2
  cases z with
  | none => norm_num [residualCentered]
  | some z =>
    dsimp only [residualCentered]
    split_ifs <;> nlinarith [sq_nonneg (r a), mul_nonneg hra (sub_nonneg.mpr hra1)]

omit [Fintype P] [DecidableEq P] in
theorem residualCentered_second_le (c : ℝ) (ν : A × A → ℝ) (r : A → ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hν : IsProb ν) (hr : IsProb r) (a : A) :
    expectation (environment c ν) (fun z => (residualCentered r a z)^2) ≤ 4 := by
  have hp := environment_isProb c ν hc hc1 hν
  exact (expectation_mono _ _ (fun _ => 4) hp.1 (residualCentered_sq_le r hr a)).trans_eq
    (expectation_const _ hp 4)

/-- Sum of squared diagonal-count and centered residual-count deviations. -/
def environmentEnergy (c : ℝ) (r : A → ℝ) (e : P → Option (A × A)) : ℝ :=
  ((Fintype.card (diagonalSites e) : ℝ) - c*Fintype.card P)^2 +
    ∑ a, ((residualCount e a : ℝ) -
      2*((Fintype.card P : ℝ) - Fintype.card (diagonalSites e))*r a)^2

omit [DecidableEq P] in
theorem environmentEnergy_nonneg (c : ℝ) (r : A → ℝ) (e : P → Option (A × A)) :
    0 ≤ environmentEnergy c r e :=
  add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq P] in
theorem energy_diagonal_le (c : ℝ) (r : A → ℝ) (e : P → Option (A × A)) :
    ((Fintype.card (diagonalSites e) : ℝ) - c*Fintype.card P)^2 ≤ environmentEnergy c r e :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq P] in
theorem energy_residual_le (c : ℝ) (r : A → ℝ) (e : P → Option (A × A)) (a : A) :
    ((residualCount e a : ℝ) -
      2*((Fintype.card P : ℝ) - Fintype.card (diagonalSites e))*r a)^2 ≤
      environmentEnergy c r e := by
  have h := single_le_sum (fun b (_ : b ∈ univ) => sq_nonneg
    ((residualCount e b : ℝ) -
      2*((Fintype.card P : ℝ) - Fintype.card (diagonalSites e))*r b)) (mem_univ a)
  exact h.trans (le_add_of_nonneg_left (sq_nonneg _))

theorem diagonal_variance_le (c : ℝ) (ν : A × A → ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hν : IsProb ν) :
    expectation (iid (I := P) (environment c ν))
      (fun e => ((Fintype.card (diagonalSites e) : ℝ) - c*Fintype.card P)^2) ≤ Fintype.card P := by
  have h := iid_count_variance (I := P) (environment c ν)
    (environment_isProb c ν hc hc1 hν) none
  simp only [environment] at h
  have he : (fun e : P → Option (A × A) =>
      ((Fintype.card (diagonalSites e) : ℝ) - c*Fintype.card P)^2) =
      fun e => ((count e none : ℝ) - (Fintype.card P : ℝ)*c)^2 := by
    funext e
    rw [diagonalSites_card, mul_comm c]
  rw [he, h]
  have hn : (0 : ℝ) ≤ Fintype.card P := Nat.cast_nonneg _
  nlinarith [sq_nonneg c, mul_nonneg hn (sq_nonneg c)]

theorem residual_variance_le (c : ℝ) (ν : A × A → ℝ) (r : A → ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hν : IsProb ν) (hr : IsProb r)
    (hrow : ∀ a, ∑ b, ν (a,b) = r a) (hcol : ∀ a, ∑ b, ν (b,a) = r a) (a : A) :
    expectation (iid (I := P) (environment c ν))
      (fun e => ((residualCount e a : ℝ) -
        2*((Fintype.card P : ℝ) - Fintype.card (diagonalSites e))*r a)^2) ≤
      4*Fintype.card P := by
  have h := expectation_sum_sq_le (fun _ : P => environment c ν)
    (fun _ : P => residualCentered r a)
    (fun _ => environment_isProb c ν hc hc1 hν)
    (fun _ => residualCentered_mean c ν r hν hrow hcol a)
    (fun _ => 4) (fun _ => residualCentered_second_le c ν r hc hc1 hν hr a)
  simpa only [iid, residual_centered_sum, sum_const, card_univ, nsmul_eq_mul, mul_comm _ (4:ℝ)] using h

theorem environmentEnergy_expectation_le (c : ℝ) (ν : A × A → ℝ) (r : A → ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hν : IsProb ν) (hr : IsProb r)
    (hrow : ∀ a, ∑ b, ν (a,b) = r a) (hcol : ∀ a, ∑ b, ν (b,a) = r a) :
    expectation (iid (I := P) (environment c ν)) (environmentEnergy c r) ≤
      (1+4*Fintype.card A)*Fintype.card P := by
  unfold environmentEnergy
  rw [expectation_add, expectation_sum]
  have hdiag := diagonal_variance_le (P := P) c ν hc hc1 hν
  have hres := sum_le_sum (fun a (_ : a ∈ univ) =>
    residual_variance_le (P := P) c ν r hc hc1 hν hr hrow hcol a)
  have h := add_le_add hdiag hres
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  nlinarith

def goodEnvironment (c : ℝ) (r : A → ℝ) (e : P → Option (A × A)) : Prop :=
  environmentEnergy c r e ≤ 2*(1+4*Fintype.card A)*Fintype.card P

/-- At least half the actual iid environment law satisfies the joint quadratic bound. -/
theorem goodEnvironment_mass_ge_half (c : ℝ) (ν : A × A → ℝ) (r : A → ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hν : IsProb ν) (hr : IsProb r)
    (hrow : ∀ a, ∑ b, ν (a,b) = r a) (hcol : ∀ a, ∑ b, ν (b,a) = r a)
    (hN : 0 < Fintype.card P) :
    1/2 ≤ ∑ e : P → Option (A × A) with goodEnvironment c r e, iid (environment c ν) e := by
  let V : ℝ := (1+4*Fintype.card A)*Fintype.card P
  have hV : 0 < V := by
    have hn : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr hN
    dsimp only [V]
    positivity
  let p := iid (I := P) (environment c ν)
  have hp : IsProb p := iid_isProb _ (environment_isProb c ν hc hc1 hν)
  have htail := tailMass_le p (environmentEnergy c r) hp.1 (environmentEnergy_nonneg c r)
    (2*V) (by positivity) V
    (environmentEnergy_expectation_le c ν r hc hc1 hν hr hrow hcol)
  have hratio : V/(2*V) = (1:ℝ)/2 := by field_simp
  rw [hratio] at htail
  have hsplit := sum_filter_add_sum_filter_not univ
    (fun e : P → Option (A × A) => 2*V ≤ environmentEnergy c r e) p
  rw [hp.2] at hsplit
  have hsub : (∑ e : P → Option (A × A) with ¬2*V ≤ environmentEnergy c r e, p e) ≤
      ∑ e : P → Option (A × A) with goodEnvironment c r e, p e := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro e he
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      have h := (not_le.mp (mem_filter.mp he).2).le
      simpa only [goodEnvironment, V, mul_assoc] using h
    · exact fun e _ _ => hp.1 e
  dsimp only [tailMass] at htail
  change 1/2 ≤ ∑ e : P → Option (A × A) with goodEnvironment c r e, p e
  linarith

#print axioms environmentEnergy_expectation_le
#print axioms goodEnvironment_mass_ge_half

end Extensions.RepetitionCountEnvironment
