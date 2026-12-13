import FluctuationExtensions.Scalar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-!
# Actual finite conditional tables with bounded rectangular log odds

The definitions below start from positive entries, construct their marginals,
and prove the conditional-likelihood endpoint and exponential normalization.
The resulting variance bound invokes the previously verified scalar comparison.
There is no lower bound on entries and no bound on separate local fields.

The rectangular averaging argument is the written proof in
`LARGE_SYSTEMS_AND_LOCAL_INTERACTIONS.md`, Section 3. This file does not
formalize the separate limiting construction proving optimality within actual
tables; it proves the bound with the exact coefficient from `Scalar`.
-/

namespace FluctuationExtensions.ClassicalInteraction

open Finset
noncomputable section

variable {A C B : Type*} [Fintype A] [Fintype C] [Fintype B]

def row (P : A → C → ℝ) (a : A) : ℝ := ∑ c, P a c
def column (P : A → C → ℝ) (c : C) : ℝ := ∑ a, P a c
def mass (P : A → C → ℝ) : ℝ := ∑ a, row P a

/-- The conditional likelihood ratio; the slice need not have mass one. -/
def likelihood (P : A → C → ℝ) (a : A) (c : C) : ℝ :=
  P a c * mass P / (row P a * column P c)

def information (P : A → C → ℝ) (a : A) (c : C) : ℝ :=
  Real.log (likelihood P a c)

def rectangle (P : A → C → ℝ) (a a' : A) (c c' : C) : ℝ :=
  P a c * P a' c' / (P a c' * P a' c)

omit [Fintype A] in
theorem row_positive [Nonempty C] (P : A → C → ℝ)
    (hP : ∀ a c, 0 < P a c) (a : A) : 0 < row P a := by
  classical
  exact Finset.sum_pos (fun c _ => hP a c) Finset.univ_nonempty

omit [Fintype C] in
theorem column_positive [Nonempty A] (P : A → C → ℝ)
    (hP : ∀ a c, 0 < P a c) (c : C) : 0 < column P c := by
  classical
  exact Finset.sum_pos (fun a _ => hP a c) Finset.univ_nonempty

theorem mass_positive [Nonempty A] [Nonempty C] (P : A → C → ℝ)
    (hP : ∀ a c, 0 < P a c) : 0 < mass P := by
  classical
  exact Finset.sum_pos (fun a _ => row_positive P hP a) Finset.univ_nonempty

theorem likelihood_positive [Nonempty A] [Nonempty C] (P : A → C → ℝ)
    (hP : ∀ a c, 0 < P a c) (a : A) (c : C) : 0 < likelihood P a c :=
  div_pos (mul_pos (hP a c) (mass_positive P hP))
    (mul_pos (row_positive P hP a) (column_positive P hP c))

omit [Fintype A] [Fintype C] in
theorem rectangle_positive (P : A → C → ℝ)
    (hP : ∀ a c, 0 < P a c) (a a' : A) (c c' : C) :
    0 < rectangle P a a' c c' :=
  div_pos (mul_pos (hP a c) (hP a' c')) (mul_pos (hP a c') (hP a' c))

theorem sum_column (P : A → C → ℝ) : ∑ c, column P c = mass P := by
  unfold column mass row
  exact Finset.sum_comm

/-- Reciprocal likelihood is an average of reciprocal rectangular odds under
the actual conditional slice distribution. -/
theorem reciprocal_likelihood_average [Nonempty A] [Nonempty C]
    (P : A → C → ℝ) (hP : ∀ a c, 0 < P a c) (a : A) (c : C) :
    (likelihood P a c)⁻¹ =
      ∑ a', ∑ c', P a' c' / mass P * (rectangle P a a' c c')⁻¹ := by
  classical
  have hm := ne_of_gt (mass_positive P hP)
  have hp := ne_of_gt (hP a c)
  have hterm (a' : A) (c' : C) :
      P a' c' / mass P * (rectangle P a a' c c')⁻¹ =
        (P a c' * P a' c) / (P a c * mass P) := by
    unfold rectangle
    have hp' := ne_of_gt (hP a' c')
    have hpc' := ne_of_gt (hP a c')
    have hpa' := ne_of_gt (hP a' c)
    field_simp
  simp_rw [hterm, ← Finset.sum_div]
  unfold likelihood
  rw [inv_div]
  congr 1
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  unfold row column
  ring

/-- A rectangular likelihood upper bound propagates to the true marginal
likelihood by summing the crossed products. -/
theorem likelihood_le_of_rectangles [Nonempty A] [Nonempty C]
    (P : A → C → ℝ) (hP : ∀ a c, 0 < P a c) (G : ℝ)
    (hrect : ∀ a a' c c', rectangle P a a' c c' ≤ Real.exp G)
    (a : A) (c : C) : likelihood P a c ≤ Real.exp G := by
  classical
  have hprod (a' : A) (c' : C) :
      P a c * P a' c' ≤ Real.exp G * (P a c' * P a' c) := by
    exact (div_le_iff₀ (mul_pos (hP a c') (hP a' c))).mp (hrect a a' c c')
  have hs := Finset.sum_le_sum (s := (univ : Finset A)) (fun a' _ =>
    Finset.sum_le_sum (s := (univ : Finset C)) (fun c' _ => hprod a' c'))
  have hl : (∑ a', ∑ c', P a c * P a' c') = P a c * mass P := by
    simp only [mass, row, Finset.mul_sum]
  have hr : (∑ a', ∑ c', Real.exp G * (P a c' * P a' c)) =
      Real.exp G * (row P a * column P c) := by
    simp only [row, column, Finset.mul_sum, Finset.sum_mul]
  rw [hl, hr] at hs
  exact (div_le_iff₀ (mul_pos (row_positive P hP a)
    (column_positive P hP c))).mpr hs

/-- Bounded rectangular log odds imply the actual conditional information
upper endpoint. -/
theorem information_le_of_log_rectangles [Nonempty A] [Nonempty C]
    (P : A → C → ℝ) (hP : ∀ a c, 0 < P a c) (G : ℝ)
    (hrect : ∀ a a' c c', Real.log (rectangle P a a' c c') ≤ G)
    (a : A) (c : C) : information P a c ≤ G := by
  apply (Real.log_le_iff_le_exp (likelihood_positive P hP a c)).mpr
  apply likelihood_le_of_rectangles P hP G
  intro a₀ a' c₀ c'
  exact (Real.log_le_iff_le_exp (rectangle_positive P hP a₀ a' c₀ c')).mp
    (hrect a₀ a' c₀ c')

/-- Both endpoints hold: the lower endpoint follows from the actual
conditional average of reciprocal rectangular odds. -/
theorem information_abs_le_of_log_rectangles [Nonempty A] [Nonempty C]
    (P : A → C → ℝ) (hP : ∀ a c, 0 < P a c) (G : ℝ)
    (hrect : ∀ a a' c c', |Real.log (rectangle P a a' c c')| ≤ G)
    (a : A) (c : C) : |information P a c| ≤ G := by
  classical
  have hm := ne_of_gt (mass_positive P hP)
  have hnorm : (∑ a', ∑ c', P a' c' / mass P) = 1 := by
    simp_rw [← Finset.sum_div]
    change mass P / mass P = 1
    exact div_self hm
  have hentry (a' : A) (c' : C) : (rectangle P a a' c c')⁻¹ ≤ Real.exp G := by
    apply (Real.log_le_iff_le_exp (inv_pos.mpr (rectangle_positive P hP a a' c c'))).mp
    rw [Real.log_inv]
    exact (neg_le_abs _).trans (hrect a a' c c')
  have havg : (likelihood P a c)⁻¹ ≤ Real.exp G := by
    rw [reciprocal_likelihood_average P hP a c]
    calc
      _ ≤ ∑ a', ∑ c', P a' c' / mass P * Real.exp G := by
        apply Finset.sum_le_sum
        intro a' _
        apply Finset.sum_le_sum
        intro c' _
        exact mul_le_mul_of_nonneg_left (hentry a' c')
          (div_nonneg (hP a' c').le (mass_positive P hP).le)
      _ = Real.exp G := by
        simp_rw [← Finset.sum_mul]
        rw [hnorm, one_mul]
  have hlow : - information P a c ≤ G := by
    have h := (Real.log_le_iff_le_exp (inv_pos.mpr (likelihood_positive P hP a c))).mpr havg
    simpa [Real.log_inv, information] using h
  apply abs_le.mpr
  constructor
  · linarith
  · apply information_le_of_log_rectangles P hP G
    intro a₀ a' c₀ c'
    exact (le_abs_self _).trans (hrect a₀ a' c₀ c')

/-- The exponential information law is normalized by the actual slice mass. -/
theorem laplace_mass [Nonempty A] [Nonempty C]
    (P : A → C → ℝ) (hP : ∀ a c, 0 < P a c) :
    (∑ a, ∑ c, P a c * Real.exp (-information P a c)) = mass P := by
  classical
  have hm := ne_of_gt (mass_positive P hP)
  have hterm (a : A) (c : C) :
      P a c * Real.exp (-information P a c) = row P a * column P c / mass P := by
    rw [information, Real.exp_neg, Real.exp_log (likelihood_positive P hP a c)]
    unfold likelihood
    have hp := ne_of_gt (hP a c)
    have hr := ne_of_gt (row_positive P hP a)
    have hc := ne_of_gt (column_positive P hP c)
    field_simp
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
  rw [sum_column, ← Finset.sum_mul]
  change mass P * mass P / mass P = mass P
  exact mul_div_cancel_right₀ (mass P) hm

def conditionalMean (P : B → A → C → ℝ) : ℝ :=
  ∑ b, ∑ a, ∑ c, P b a c * information (P b) a c

def conditionalSecondMoment (P : B → A → C → ℝ) : ℝ :=
  ∑ b, ∑ a, ∑ c, P b a c * information (P b) a c ^ 2

def conditionalVariance (P : B → A → C → ℝ) : ℝ :=
  ∑ b, ∑ a, ∑ c, P b a c * (information (P b) a c - conditionalMean P) ^ 2

/-- From actual positive joint probabilities and rectangular log-odds bounds
to the sharp conditional-information second-moment inequality. -/
theorem conditional_second_moment_bound [Nonempty A] [Nonempty C]
    (P : B → A → C → ℝ) (hP : ∀ b a c, 0 < P b a c)
    (hunit : ∑ b, mass (P b) = 1) (G : ℝ)
    (hrect : ∀ b a a' c c', |Real.log (rectangle (P b) a a' c c')| ≤ G) :
    conditionalSecondMoment P ≤ Scalar.coefficient G * conditionalMean P := by
  classical
  let w : B × A × C → ℝ := fun x => P x.1 x.2.1 x.2.2
  let U : B × A × C → ℝ := fun x => information (P x.1) x.2.1 x.2.2
  have hw (x : B × A × C) : 0 ≤ w x := (hP x.1 x.2.1 x.2.2).le
  have hn : ∑ x, w x = 1 := by
    simpa [w, Fintype.sum_prod_type, mass, row] using hunit
  have hl : ∑ x, w x * Real.exp (-U x) ≤ 1 := by
    simp only [w, U, Fintype.sum_prod_type]
    simp_rw [laplace_mass _ (hP _)]
    exact hunit.le
  have hu (x : B × A × C) : U x ≤ G := by
    apply information_le_of_log_rectangles (P x.1) (hP x.1) G
    intro a a' c c'
    exact (le_abs_self _).trans (hrect x.1 a a' c c')
  have h := Scalar.sharp_second_moment_bound w U G hw hn hl hu
  simpa [w, U, conditionalSecondMoment, conditionalMean, Fintype.sum_prod_type] using h

/-- The corresponding centered variance inequality starts from the same
actual marginal table and does not assume a variance-to-mean relation. -/
theorem conditional_variance_bound [Nonempty A] [Nonempty C]
    (P : B → A → C → ℝ) (hP : ∀ b a c, 0 < P b a c)
    (hunit : ∑ b, mass (P b) = 1) (G : ℝ)
    (hrect : ∀ b a a' c c', |Real.log (rectangle (P b) a a' c c')| ≤ G) :
    conditionalVariance P ≤
      Scalar.coefficient G * conditionalMean P - conditionalMean P ^ 2 := by
  classical
  let w : B × A × C → ℝ := fun x => P x.1 x.2.1 x.2.2
  let U : B × A × C → ℝ := fun x => information (P x.1) x.2.1 x.2.2
  have hn : ∑ x, w x = 1 := by
    simpa [w, Fintype.sum_prod_type, mass, row] using hunit
  have hi := Scalar.variance_identity w U hn
  have hi' : conditionalVariance P = conditionalSecondMoment P - conditionalMean P ^ 2 := by
    simpa [w, U, conditionalVariance, conditionalSecondMoment, conditionalMean,
      Fintype.sum_prod_type] using hi
  rw [hi']
  exact sub_le_sub_right (conditional_second_moment_bound P hP hunit G hrect) _

omit [Fintype A] [Fintype C] in
/-- A rectangular log odds is the alternating sum of the four actual log
entries. This identity is used to cancel local Gibbs fields. -/
theorem log_rectangle (P : A → C → ℝ) (hP : ∀ a c, 0 < P a c)
    (a a' : A) (c c' : C) :
    Real.log (rectangle P a a' c c') =
      Real.log (P a c) + Real.log (P a' c') - Real.log (P a c') - Real.log (P a' c) := by
  unfold rectangle
  rw [Real.log_div (ne_of_gt (mul_pos (hP a c) (hP a' c')))
      (ne_of_gt (mul_pos (hP a c') (hP a' c))),
    Real.log_mul (ne_of_gt (hP a c)) (ne_of_gt (hP a' c')),
    Real.log_mul (ne_of_gt (hP a c')) (ne_of_gt (hP a' c))]
  ring

def gibbsWeight (β : ℝ) (f : B → A → ℝ) (g : B → C → ℝ)
    (W : B → A → C → ℝ) (b : B) (a : A) (c : C) : ℝ :=
  Real.exp (-β * (f b a + g b c + W b a c))

def partitionFunction (β : ℝ) (f : B → A → ℝ) (g : B → C → ℝ)
    (W : B → A → C → ℝ) : ℝ := ∑ b, mass (gibbsWeight β f g W b)

/-- The actual globally normalized finite Gibbs joint distribution. -/
def gibbsDistribution (β : ℝ) (f : B → A → ℝ) (g : B → C → ℝ)
    (W : B → A → C → ℝ) (b : B) (a : A) (c : C) : ℝ :=
  gibbsWeight β f g W b a c / partitionFunction β f g W

theorem partitionFunction_positive [Nonempty A] [Nonempty B] [Nonempty C]
    (β : ℝ) (f : B → A → ℝ) (g : B → C → ℝ) (W : B → A → C → ℝ) :
    0 < partitionFunction β f g W := by
  classical
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro b _
  exact mass_positive _ (fun a c => Real.exp_pos _)

theorem gibbsDistribution_positive [Nonempty A] [Nonempty B] [Nonempty C]
    (β : ℝ) (f : B → A → ℝ) (g : B → C → ℝ) (W : B → A → C → ℝ)
    (b : B) (a : A) (c : C) : 0 < gibbsDistribution β f g W b a c :=
  div_pos (Real.exp_pos _) (partitionFunction_positive β f g W)

theorem gibbsDistribution_normalized [Nonempty A] [Nonempty B] [Nonempty C]
    (β : ℝ) (f : B → A → ℝ) (g : B → C → ℝ) (W : B → A → C → ℝ) :
    ∑ b, mass (gibbsDistribution β f g W b) = 1 := by
  classical
  unfold mass row gibbsDistribution
  simp_rw [← Finset.sum_div]
  change partitionFunction β f g W / partitionFunction β f g W = 1
  exact div_self (ne_of_gt (partitionFunction_positive β f g W))

/-- The local fields and the global partition function cancel exactly in
rectangular log odds of the normalized Gibbs distribution. -/
theorem gibbs_log_rectangle [Nonempty A] [Nonempty B] [Nonempty C]
    (β : ℝ) (f : B → A → ℝ) (g : B → C → ℝ) (W : B → A → C → ℝ)
    (b : B) (a a' : A) (c c' : C) :
    Real.log (rectangle (gibbsDistribution β f g W b) a a' c c') =
      -β * (W b a c + W b a' c' - W b a c' - W b a' c) := by
  rw [log_rectangle _ (gibbsDistribution_positive β f g W b)]
  have hZ := ne_of_gt (partitionFunction_positive β f g W)
  have hlog (a₀ : A) (c₀ : C) :
      Real.log (gibbsDistribution β f g W b a₀ c₀) =
        -β * (f b a₀ + g b c₀ + W b a₀ c₀) - Real.log (partitionFunction β f g W) := by
    unfold gibbsDistribution gibbsWeight
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) hZ, Real.log_exp]
  rw [hlog, hlog, hlog, hlog]
  ring

/-- A complete interaction-only Gibbs second-moment bound. The separate
AB and BC background energies are arbitrary real-valued functions. -/
theorem gibbs_second_moment_bound [Nonempty A] [Nonempty B] [Nonempty C]
    (β : ℝ) (f : B → A → ℝ) (g : B → C → ℝ) (W : B → A → C → ℝ)
    (G : ℝ)
    (hW : ∀ b a a' c c',
      |β| * |W b a c + W b a' c' - W b a c' - W b a' c| ≤ G) :
    conditionalSecondMoment (gibbsDistribution β f g W) ≤
      Scalar.coefficient G * conditionalMean (gibbsDistribution β f g W) := by
  apply conditional_second_moment_bound _ (gibbsDistribution_positive β f g W)
    (gibbsDistribution_normalized β f g W) G
  intro b a a' c c'
  simpa only [gibbs_log_rectangle, abs_mul, abs_neg] using hW b a a' c c'

/-- The corresponding centered Gibbs information-variance bound. -/
theorem gibbs_variance_bound [Nonempty A] [Nonempty B] [Nonempty C]
    (β : ℝ) (f : B → A → ℝ) (g : B → C → ℝ) (W : B → A → C → ℝ)
    (G : ℝ)
    (hW : ∀ b a a' c c',
      |β| * |W b a c + W b a' c' - W b a c' - W b a' c| ≤ G) :
    conditionalVariance (gibbsDistribution β f g W) ≤
      Scalar.coefficient G * conditionalMean (gibbsDistribution β f g W) -
        conditionalMean (gibbsDistribution β f g W) ^ 2 := by
  apply conditional_variance_bound _ (gibbsDistribution_positive β f g W)
    (gibbsDistribution_normalized β f g W) G
  intro b a a' c c'
  simpa only [gibbs_log_rectangle, abs_mul, abs_neg] using hW b a a' c c'

/-- Bounded interaction width gives the coefficient kappa(2 delta),
independently of the magnitudes or widths of either background field. -/
theorem gibbs_bounds_of_interaction_width [Nonempty A] [Nonempty B] [Nonempty C]
    (β : ℝ) (f : B → A → ℝ) (g : B → C → ℝ) (W : B → A → C → ℝ)
    (lo hi : B → ℝ) (δ : ℝ)
    (hlo : ∀ b a c, lo b ≤ W b a c) (hhi : ∀ b a c, W b a c ≤ hi b)
    (hwidth : ∀ b, |β| * (hi b - lo b) ≤ δ) :
    (conditionalSecondMoment (gibbsDistribution β f g W) ≤
      Scalar.coefficient (2 * δ) * conditionalMean (gibbsDistribution β f g W)) ∧
    (conditionalVariance (gibbsDistribution β f g W) ≤
      Scalar.coefficient (2 * δ) * conditionalMean (gibbsDistribution β f g W) -
        conditionalMean (gibbsDistribution β f g W) ^ 2) := by
  have hrect (b : B) (a a' : A) (c c' : C) :
      |β| * |W b a c + W b a' c' - W b a c' - W b a' c| ≤ 2 * δ := by
    have h : |W b a c + W b a' c' - W b a c' - W b a' c| ≤ 2 * (hi b - lo b) := by
      apply abs_le.mpr
      constructor <;> linarith [hlo b a c, hlo b a' c', hlo b a c', hlo b a' c,
        hhi b a c, hhi b a' c', hhi b a c', hhi b a' c]
    have hmul := mul_le_mul_of_nonneg_left h (abs_nonneg β)
    nlinarith [hwidth b]
  exact ⟨gibbs_second_moment_bound β f g W (2 * δ) hrect,
    gibbs_variance_bound β f g W (2 * δ) hrect⟩

end
end FluctuationExtensions.ClassicalInteraction
