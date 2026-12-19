import Extensions.RepetitionWernerValues
import Extensions.RepetitionComplexRate

/-!
# All-copy physical Werner optima and their actual asymptotic rates

The pair optimizer is connected to literal grouped tensor powers. The exact
even-copy optimum is attained by actual normalized complex local vectors and
extends to their convex mixtures. The root and logarithmic limits cover the
entire sequence, including odd copy counts. No relative-entropy interpretation
or twirling theorem is assumed here.
-/

noncomputable section

namespace Extensions.RepetitionWernerRate

open Matrix Finset Filter RepetitionGram RepetitionMarginal RepetitionOperational
open RepetitionPrefactor RepetitionTensorPower RepetitionPurification RepetitionRate
open RepetitionLaw RepetitionWernerBridge RepetitionWernerValues
open scoped Classical MatrixOrder ComplexOrder Kronecker Topology

section ActualAttainment

variable {L : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)]

/-- A greatest pure-product score is also a greatest score over the actual
finite convex mixtures, with an explicit pure-state witness. -/
theorem separable_optimum_of_product
    (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) {v : ℝ} (hv : 0 ≤ v)
    (h : IsGreatest (productScores Y) v) :
    IsGreatest ((scoreFunctional Y) '' separableStates) v := by
  constructor
  · obtain ⟨x, hx, hr⟩ := h.1
    refine ⟨rankOne (productVector x), subset_convexHull ℝ productPureStates ⟨x, hx, rfl⟩, ?_⟩
    change Third.rt (rankOne (productVector x) * Y) = v
    rw [trace_rankOne_mul]
    exact hr
  · rintro r ⟨ρ, hρ, rfl⟩
    exact (separable_score_le_support Y hρ).trans_eq (support_eq_of_isGreatest Y hv h)

/-- Positivity of the literal pair support excludes a zero one-copy score. -/
theorem nonzero_of_two_support_pos (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (h : 0 < support (copies (K := Fin 2) Y)) : Y ≠ 0 := by
  intro hz
  have he : copies (K := Fin 2) Y = 0 := by
    ext x y
    simp [hz, copies]
  rw [he, support_zero] at h
  exact (lt_irrefl 0) h

/-- The logarithm of the actual support divided by the number of copies. -/
def logSupportRate (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) (n : ℕ) : ℝ :=
  Real.log (support (copies (K := Fin n) Y)) / (n : ℝ)

/-- The positive-score root limit gives the actual logarithmic rate of the
complete copy sequence. Nonzeroness prevents a zero limiting score. -/
theorem tendsto_logSupportRate (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (hz : Y ≠ 0) :
    Tendsto (logSupportRate Y) atTop (𝓝 (Real.log (regularizedSupport Y))) := by
  have hp : 0 < regularizedSupport Y :=
    (support_pos Y hY hz).trans_le (support_le_regularizedSupport Y hY)
  have h := (Real.continuousAt_log (ne_of_gt hp)).tendsto.comp
    (RepetitionComplexRate.tendsto_supportRoot_regularized Y hY)
  have he (n : ℕ) : Real.log (supportRoot Y n) = logSupportRate Y n := by
    rw [supportRoot, Real.log_rpow (RepetitionComplexRate.support_copies_pos Y hY hz n)]
    dsimp only [logSupportRate]
    ring
  simpa only [Function.comp_def, he] using h

end ActualAttainment

section WernerOptima

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Every even tilted optimum is exactly the corresponding power of the
physical pair optimum. -/
theorem support_tilted_even (u : ℝ) (hd : 2 ≤ Fintype.card D) (n : ℕ) :
    support (copies (K := Fin (2 * n)) (tilted (D := D) u)) =
      tiltedValue (Fintype.card D) u ^ n := by
  rw [real_even_repetition _ (tilted_nonneg u) (tilted_transpose u), support_tilted_pair u hd]

/-- The exact tilted value has an actual normalized local-vector witness at
every even copy count. -/
theorem tilted_even_optimum (u : ℝ) (hd : 2 ≤ Fintype.card D) (n : ℕ) :
    IsGreatest (productScores (copies (K := Fin (2 * n)) (tilted (D := D) u)))
      (tiltedValue (Fintype.card D) u ^ n) := by
  constructor
  · exact productScores_even _ (tilted_nonneg u) (tilted_pair_optimum u hd).1 n
  · rintro r ⟨x, hx, rfl⟩
    exact (support_bound _ x hx).trans_eq (support_tilted_even u hd n)

/-- The tilted optimum is attained over actual grouped separable density
matrices, allowing arbitrary finite shared classical mixtures. -/
theorem tilted_separable_even_optimum (u : ℝ) (hd : 2 ≤ Fintype.card D) (n : ℕ) :
    IsGreatest
      ((scoreFunctional (copies (K := Fin (2 * n)) (tilted (D := D) u))) '' separableStates)
      (tiltedValue (Fintype.card D) u ^ n) :=
  separable_optimum_of_product _ (pow_nonneg (tiltedValue_pos _ _).le n)
    (tilted_even_optimum u hd n)

/-- Exact antisymmetric acceptance at every even copy count. -/
theorem support_antisymmetric_even (hd : 2 ≤ Fintype.card D) (n : ℕ) :
    support (copies (K := Fin (2 * n)) (antisymmetric (D := D))) =
      antisymmetricValue (Fintype.card D) ^ n := by
  rw [real_even_repetition _ antisymmetric_nonneg antisymmetric_transpose,
    support_antisymmetric_pair hd]

/-- Independent copies of the physical pair optimizer attain every even
antisymmetric optimum with complex quantum states. -/
theorem antisymmetric_even_optimum (hd : 2 ≤ Fintype.card D) (n : ℕ) :
    IsGreatest (productScores (copies (K := Fin (2 * n)) (antisymmetric (D := D))))
      (antisymmetricValue (Fintype.card D) ^ n) := by
  constructor
  · exact productScores_even _ antisymmetric_nonneg (antisymmetric_pair_optimum hd).1 n
  · rintro r ⟨x, hx, rfl⟩
    exact (support_bound _ x hx).trans_eq (support_antisymmetric_even hd n)

/-- Exact attained Born acceptance over the full grouped separable state set. -/
theorem antisymmetric_separable_even_optimum (hd : 2 ≤ Fintype.card D) (n : ℕ) :
    IsGreatest
      ((scoreFunctional (copies (K := Fin (2 * n)) (antisymmetric (D := D)))) '' separableStates)
      (antisymmetricValue (Fintype.card D) ^ n) :=
  separable_optimum_of_product _ (pow_nonneg (antisymmetricValue_pos hd).le n)
    (antisymmetric_even_optimum hd n)

theorem regularized_tilted (u : ℝ) (hd : 2 ≤ Fintype.card D) :
    regularizedSupport (tilted (D := D) u) = Real.sqrt (tiltedValue (Fintype.card D) u) := by
  rw [regularizedSupport_eq_sqrt_support_two _ (tilted_nonneg u) (tilted_transpose u),
    support_tilted_pair u hd]

theorem regularized_antisymmetric (hd : 2 ≤ Fintype.card D) :
    regularizedSupport (antisymmetric (D := D)) =
      Real.sqrt (antisymmetricValue (Fintype.card D)) := by
  rw [regularizedSupport_eq_sqrt_support_two _ antisymmetric_nonneg antisymmetric_transpose,
    support_antisymmetric_pair hd]

/-- The entire tilted root sequence converges to the explicit pair value. -/
theorem tendsto_tilted_root (u : ℝ) (hd : 2 ≤ Fintype.card D) :
    Tendsto (supportRoot (tilted (D := D) u)) atTop
      (𝓝 (Real.sqrt (tiltedValue (Fintype.card D) u))) := by
  rw [← regularized_tilted u hd]
  exact RepetitionRate.tendsto_supportRoot_regularized _ (tilted_nonneg u) (tilted_transpose u)

/-- The antisymmetric root limit includes odd lengths as well as exact evens. -/
theorem tendsto_antisymmetric_root (hd : 2 ≤ Fintype.card D) :
    Tendsto (supportRoot (antisymmetric (D := D))) atTop
      (𝓝 (Real.sqrt (antisymmetricValue (Fintype.card D)))) := by
  rw [← regularized_antisymmetric hd]
  exact RepetitionRate.tendsto_supportRoot_regularized _ antisymmetric_nonneg
    antisymmetric_transpose

theorem tilted_ne_zero (u : ℝ) (hd : 2 ≤ Fintype.card D) : tilted (D := D) u ≠ 0 := by
  apply nonzero_of_two_support_pos
  rw [support_tilted_pair u hd]
  exact tiltedValue_pos _ _

theorem antisymmetric_ne_zero (hd : 2 ≤ Fintype.card D) : antisymmetric (D := D) ≠ 0 := by
  apply nonzero_of_two_support_pos
  rw [support_antisymmetric_pair hd]
  exact antisymmetricValue_pos hd

/-- The literal tilted support has the logarithmic pair-value limit. -/
theorem tendsto_tilted_logRate (u : ℝ) (hd : 2 ≤ Fintype.card D) :
    Tendsto (logSupportRate (tilted (D := D) u)) atTop
      (𝓝 (Real.log (tiltedValue (Fintype.card D) u) / 2)) := by
  have h := tendsto_logSupportRate _ (tilted_nonneg u) (tilted_ne_zero u hd)
  simpa only [regularized_tilted u hd, Real.log_sqrt (tiltedValue_pos _ _).le] using h

/-- Exact exponential decay rate of the optimal all-antisymmetric acceptance. -/
theorem tendsto_antisymmetric_decayRate (hd : 2 ≤ Fintype.card D) :
    Tendsto (fun n => -logSupportRate (antisymmetric (D := D)) n) atTop
      (𝓝 (Real.log (2 * (Fintype.card D : ℝ) / ((Fintype.card D : ℝ) - 1)) / 2)) := by
  have h := (tendsto_logSupportRate _ antisymmetric_nonneg (antisymmetric_ne_zero hd)).neg
  have he : -(Real.log (regularizedSupport (antisymmetric (D := D)))) =
      Real.log (2 * (Fintype.card D : ℝ) / ((Fintype.card D : ℝ) - 1)) / 2 := by
    rw [regularized_antisymmetric hd, Real.log_sqrt (antisymmetricValue_pos hd).le]
    calc
      -(Real.log (antisymmetricValue (Fintype.card D)) / 2) =
          (-Real.log (antisymmetricValue (Fintype.card D))) / 2 := by ring
      _ = Real.log ((antisymmetricValue (Fintype.card D))⁻¹) / 2 := by rw [Real.log_inv]
      _ = _ := by simp only [antisymmetricValue, inv_div]
  simpa only [he] using h

end WernerOptima

section ExplicitMoment

/-- The explicit asymptotic Werner moment in the manuscript. -/
def tiltedMoment (d : ℕ) (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else
    max (Real.log ((1 + Real.exp u) / 2))
      (Real.log (1 - antisymmetricValue d + antisymmetricValue d * Real.exp (2 * u)) / 2)

theorem half_log_max_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (max (a ^ 2) b) / 2 = max (Real.log a) (Real.log b / 2) := by
  have he : Real.log (max (a ^ 2) b) = max (2 * Real.log a) (Real.log b) := by
    rcases le_total (a ^ 2) b with hab | hba
    · have h := Real.log_le_log (sq_pos_of_pos ha) hab
      rw [Real.log_pow] at h
      norm_num only [Nat.cast_ofNat] at h
      rw [max_eq_right hab, max_eq_right h]
    · have h := Real.log_le_log hb hba
      rw [Real.log_pow] at h
      norm_num only [Nat.cast_ofNat] at h
      rw [max_eq_left hba, max_eq_left h, Real.log_pow]
      norm_num
  rw [he, ← max_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

theorem tiltedMoment_eq_half_log (d : ℕ) (hd : 2 ≤ d) (u : ℝ) :
    tiltedMoment d u = Real.log (tiltedValue d u) / 2 := by
  unfold tiltedMoment tiltedValue
  split_ifs
  · simp
  · apply (half_log_max_sq (by positivity) ?_).symm
    have hc := antisymmetricValue_pos hd
    have hc1 := antisymmetricValue_le_one hd
    have he := mul_pos hc (Real.exp_pos (2 * u))
    linarith

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Closed formula for the actual all-copy tilted logarithmic support rate. -/
theorem tendsto_tilted_explicitMoment (u : ℝ) (hd : 2 ≤ Fintype.card D) :
    Tendsto (logSupportRate (tilted (D := D) u)) atTop
      (𝓝 (tiltedMoment (Fintype.card D) u)) := by
  rw [tiltedMoment_eq_half_log _ hd]
  exact tendsto_tilted_logRate u hd

end ExplicitMoment

end Extensions.RepetitionWernerRate
