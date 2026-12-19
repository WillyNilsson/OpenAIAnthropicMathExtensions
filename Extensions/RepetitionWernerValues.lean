import Extensions.RepetitionWernerBridge

/-!
# Exact attained Werner pair values

The previously proved finite matrix optimization is transported to actual
two-copy laboratory inputs. All dimension hypotheses are explicit, and the
nonpositive-tilt branch is witnessed by identical product letters.
-/

noncomputable section

namespace Extensions.RepetitionWernerValues

open Matrix Finset RepetitionGram RepetitionMarginal RepetitionOperational
open RepetitionPrefactor RepetitionTensorPower RepetitionWernerBridge
open scoped Classical MatrixOrder ComplexOrder Kronecker

/-- Antisymmetric weight of the locally maximally entangled two-column input. -/
def antisymmetricValue (d : ℕ) : ℝ := ((d : ℝ) - 1) / (2 * (d : ℝ))

/-- The complete finite two-copy tilted optimum, before taking its square root. -/
def tiltedValue (d : ℕ) (u : ℝ) : ℝ :=
  if u ≤ 0 then 1 else
    max (((1 + Real.exp u) / 2) ^ 2)
      (1 - antisymmetricValue d + antisymmetricValue d * Real.exp (2 * u))

theorem antisymmetricValue_pos {d : ℕ} (hd : 2 ≤ d) : 0 < antisymmetricValue d := by
  have hr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold antisymmetricValue
  apply div_pos <;> linarith

theorem antisymmetricValue_le_one {d : ℕ} (hd : 2 ≤ d) : antisymmetricValue d ≤ 1 := by
  have hr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [antisymmetricValue, div_le_one (by positivity)]
  linarith

theorem tiltedValue_pos (d : ℕ) (u : ℝ) : 0 < tiltedValue d u := by
  unfold tiltedValue
  split_ifs
  · norm_num
  · exact lt_of_lt_of_le (sq_pos_of_pos (by positivity)) (le_max_left _ _)

section QuantumValues

variable {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] in
/-- The actual antisymmetric projector is the score with A=B=1/2. -/
theorem antisymmetric_eq_oneColumn :
    WernerQuantum.antisymmetricProjector (D := D) =
      WernerQuantum.oneColumnScore (1 / 2) (1 / 2) := by
  ext p q
  simp only [WernerQuantum.antisymmetricProjector, WernerQuantum.oneColumnScore,
    Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-- At nonpositive tilt, the physical pair optimum is attained at one. -/
theorem nonpositive_product_optimum (u : ℝ) (hu : u ≤ 0)
    (hd : 2 ≤ Fintype.card D) :
    IsGreatest
      (WernerQuantum.productScores (D := D)
        ((1 + Real.exp u) / 2) ((Real.exp u - 1) / 2)) 1 := by
  constructor
  · obtain ⟨i, _, _⟩ := Fintype.exists_pair_of_one_lt_card
      (lt_of_lt_of_le (by decide : 1 < 2) hd)
    refine ⟨WernerQuantum.productLetter i, WernerQuantum.productLetter i,
      WernerQuantum.productLetter_normalized i, WernerQuantum.productLetter_normalized i, ?_⟩
    rw [WernerQuantum.score_identicalLetter]
    ring
  · rintro r ⟨X, Y, hX, hY, hr⟩
    apply (WernerQuantum.tilted_nonpositive_optimum u hu hd).2
    refine ⟨WernerQuantum.pureDensity (WernerQuantum.productVector X Y), ?_, ?_⟩
    · exact subset_convexHull ℝ WernerQuantum.productPureStates ⟨X, Y, hX, hY, rfl⟩
    · change Third.rt (WernerQuantum.pureDensity (WernerQuantum.productVector X Y) *
        WernerQuantum.tiltedScore u) = r
      rw [WernerQuantum.pureDensity_expectation]
      exact hr

/-- Exact positive-tilt pair optimum on the actual complex product-vector set. -/
theorem nonnegative_product_optimum (u : ℝ) (hu : 0 ≤ u)
    (hd : 2 ≤ Fintype.card D) :
    IsGreatest
      (WernerQuantum.productScores (D := D)
        ((1 + Real.exp u) / 2) ((Real.exp u - 1) / 2))
      (max (((1 + Real.exp u) / 2) ^ 2)
        (1 - antisymmetricValue (Fintype.card D) +
          antisymmetricValue (Fintype.card D) * Real.exp (2 * u))) := by
  have hA : 0 ≤ (1 + Real.exp u) / 2 := by positivity
  have hB : 0 ≤ (Real.exp u - 1) / 2 := by
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp hu)) (by norm_num)
  have h := WernerQuantum.twoColumn_optimum ((1 + Real.exp u) / 2)
    ((Real.exp u - 1) / 2) hA hB hd
  have he : Real.exp (2 * u) = (Real.exp u) ^ 2 := by
    simpa using Real.exp_nat_mul u 2
  have hv : ((1 + Real.exp u) / 2) ^ 2 -
      2 * ((1 + Real.exp u) / 2) * ((Real.exp u - 1) / 2) / (Fintype.card D : ℝ) +
      ((Real.exp u - 1) / 2) ^ 2 =
      1 - antisymmetricValue (Fintype.card D) +
        antisymmetricValue (Fintype.card D) * Real.exp (2 * u) := by
    rw [he]
    unfold antisymmetricValue
    field_simp
    ring
  simpa only [hv] using h

/-- The previously computed finite quantum value is the greatest actual pair
score in the general laboratory coordinates, at every real tilt. -/
theorem tilted_pair_optimum (u : ℝ) (hd : 2 ≤ Fintype.card D) :
    IsGreatest (productScores (copies (K := Fin 2) (tilted (D := D) u)))
      (tiltedValue (Fintype.card D) u) := by
  rw [tilted, copies_embed_two, productScores_reindex]
  change IsGreatest
    (productScores (embed (WernerQuantum.twoColumnScore
      ((1 + Real.exp u) / 2) ((Real.exp u - 1) / 2)))) _
  rw [productScores_embed_twoColumn]
  unfold tiltedValue
  by_cases hu : u ≤ 0
  · rw [if_pos hu]
    exact nonpositive_product_optimum u hu hd
  · rw [if_neg hu]
    exact nonnegative_product_optimum u (le_of_lt (lt_of_not_ge hu)) hd

theorem support_tilted_pair (u : ℝ) (hd : 2 ≤ Fintype.card D) :
    support (copies (K := Fin 2) (tilted (D := D) u)) =
      tiltedValue (Fintype.card D) u :=
  support_eq_of_isGreatest _ (tiltedValue_pos _ _).le (tilted_pair_optimum u hd)

/-- The actual antisymmetric pair optimum is attained at its physical endpoint. -/
theorem antisymmetric_pair_optimum (hd : 2 ≤ Fintype.card D) :
    IsGreatest (productScores (copies (K := Fin 2) (antisymmetric (D := D))))
      (antisymmetricValue (Fintype.card D)) := by
  rw [antisymmetric, antisymmetric_eq_oneColumn, copies_embed_two]
  rw [productScores_reindex]
  change IsGreatest
    (productScores (embed (WernerQuantum.twoColumnScore (D := D) (1 / 2) (1 / 2)))) _
  rw [productScores_embed_twoColumn]
  have h := WernerQuantum.twoColumn_optimum (D := D) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) hd
  have hr : (2 : ℝ) ≤ (Fintype.card D : ℝ) := by exact_mod_cast hd
  have he : (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2) * (1 / 2) / (Fintype.card D : ℝ) +
      (1 / 2) ^ 2 = antisymmetricValue (Fintype.card D) := by
    unfold antisymmetricValue
    field_simp
    ring
  have hdom : (1 / 2 : ℝ) ^ 2 ≤ antisymmetricValue (Fintype.card D) := by
    unfold antisymmetricValue
    apply (le_div_iff₀ (by positivity)).2
    nlinarith
  simpa only [he, max_eq_right hdom] using h

theorem support_antisymmetric_pair (hd : 2 ≤ Fintype.card D) :
    support (copies (K := Fin 2) (antisymmetric (D := D))) =
      antisymmetricValue (Fintype.card D) :=
  support_eq_of_isGreatest _ (antisymmetricValue_pos hd).le (antisymmetric_pair_optimum hd)

end QuantumValues

end Extensions.RepetitionWernerValues
