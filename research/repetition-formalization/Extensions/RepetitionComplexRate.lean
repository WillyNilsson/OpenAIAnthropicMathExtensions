import Extensions.RepetitionRate
import Extensions.RepetitionEffectBound
import Mathlib.Analysis.Subadditive

/-!
# The general complex-score regularized support limit

The actual repeated support is positive for every nonzero positive score.
Its negative logarithm is subadditive, so Fekete's lemma identifies the
complete root limit with the supremum of all positive-copy roots. No reality
assumption is needed for this identification.
-/

noncomputable section

namespace Extensions.RepetitionComplexRate

open Matrix Finset Filter RepetitionGram RepetitionPolar RepetitionOperational
open RepetitionPurification RepetitionPrefactor RepetitionTensorPower
open RepetitionLaw RepetitionRate RepetitionEffectBound
open scoped Classical MatrixOrder ComplexOrder Topology

section ScalarLimit

/-- Positive supermultiplicative sequences with a geometric upper bound
have a genuine root limit equal to the supremum of their positive-copy roots. -/
theorem tendsto_roots_sup (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hmul : ∀ m n, a m * a n ≤ a (m + n)) (g : ℝ)
    (hup : ∀ n, a n ≤ g ^ n) :
    Tendsto (fun n : ℕ => a n ^ ((n : ℝ)⁻¹)) atTop
      (𝓝 (sSup (insert 0 (Set.range (fun n : ℕ => a (n + 1) ^ (((n + 1 : ℕ) : ℝ)⁻¹)))))) := by
  let u : ℕ → ℝ := fun n => -Real.log (a n)
  have hsub : Subadditive u := by
    intro m n
    have h := Real.log_le_log (mul_pos (ha m) (ha n)) (hmul m n)
    rw [Real.log_mul (ne_of_gt (ha m)) (ne_of_gt (ha n))] at h
    dsimp only [u]
    linarith
  have hbdd : BddBelow (Set.range (fun n : ℕ => u n / n)) := by
    refine ⟨min 0 (-Real.log g), ?_⟩
    rintro r ⟨n, rfl⟩
    by_cases hn : n = 0
    · subst n
      simpa only [Nat.cast_zero, div_zero] using min_le_left 0 (-Real.log g)
    · apply (min_le_right 0 (-Real.log g)).trans
      have h := Real.log_le_log (ha n) (hup n)
      rw [Real.log_pow] at h
      apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn : (0 : ℝ) < n)).mpr
      dsimp only [u]
      nlinarith
  have he (n : ℕ) : a n ^ ((n : ℝ)⁻¹) = Real.exp (-(u n / n)) := by
    rw [Real.rpow_def_of_pos (ha n)]
    dsimp only [u]
    congr 1
    ring
  have hlim : Tendsto (fun n : ℕ => a n ^ ((n : ℝ)⁻¹)) atTop
      (𝓝 (Real.exp (-hsub.lim))) := by
    simpa only [Function.comp_def, ← he] using
      (Real.continuous_exp.tendsto (-hsub.lim)).comp (hsub.tendsto_lim hbdd).neg
  have hroot (n : ℕ) (hn : n ≠ 0) :
      a n ^ ((n : ℝ)⁻¹) ≤ Real.exp (-hsub.lim) := by
    rw [he]
    exact Real.exp_le_exp.mpr (neg_le_neg (hsub.lim_le_div hbdd hn))
  have hb : BddAbove
      (insert 0 (Set.range (fun n : ℕ => a (n + 1) ^ (((n + 1 : ℕ) : ℝ)⁻¹)))) := by
    refine ⟨Real.exp (-hsub.lim), ?_⟩
    rintro r (rfl | ⟨n, rfl⟩)
    · exact (Real.exp_pos _).le
    · exact hroot (n + 1) (by omega)
  have hsup : sSup
      (insert 0 (Set.range (fun n : ℕ => a (n + 1) ^ (((n + 1 : ℕ) : ℝ)⁻¹)))) =
      Real.exp (-hsub.lim) := by
    apply le_antisymm
    · apply csSup_le (Set.insert_nonempty _ _)
      rintro r (rfl | ⟨n, rfl⟩)
      · exact (Real.exp_pos _).le
      · exact hroot (n + 1) (by omega)
    · apply le_of_tendsto hlim
      filter_upwards [eventually_ge_atTop 1] with n hn
      apply le_csSup hb
      refine Or.inr ⟨n - 1, ?_⟩
      exact congrArg (fun k : ℕ => a k ^ ((k : ℝ)⁻¹)) (Nat.sub_add_cancel hn)
  rwa [hsup]

end ScalarLimit

section ActualSupport

variable {L : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- The literal zero-copy space has one basis state at each laboratory. -/
theorem support_copies_zero (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    support (copies (K := Fin 0) Y) = 1 := by
  have he : copies (K := Fin 0) Y =
      (1 : Matrix (∀ l, Fin 0 → H l) (∀ l, Fin 0 → H l) ℂ) := by
    ext x y
    have hxy : x = y := Subsingleton.elim _ _
    subst y
    simp [copies]
  rw [he]
  apply le_antisymm support_one_le
  have hunit (l : L) : vecSq (fun _ : Fin 0 → H l => (1 : ℂ)) = 1 := by
    simp [vecSq]
  have h := support_bound (1 : Matrix (∀ l, Fin 0 → H l) (∀ l, Fin 0 → H l) ℂ)
    (fun _ _ => 1) hunit
  simpa [productVector, qform, dotProduct] using h

/-- Independent actual inputs give the one-copy support as a lower
geometric bound at every copy count. -/
theorem support_power_le_copies (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (n : ℕ) : support Y ^ n ≤ support (copies (K := Fin n) Y) := by
  induction n with
  | zero => simp [support_copies_zero]
  | succ n ih =>
    calc
      support Y ^ (n + 1) = support Y ^ n * support (copies (K := Fin 1) Y) := by
        rw [pow_succ, support_copies_one]
      _ ≤ support (copies (K := Fin n) Y) * support (copies (K := Fin 1) Y) :=
        mul_le_mul_of_nonneg_right ih (support_nonneg _)
      _ ≤ support (copies (K := Fin (n + 1)) Y) :=
        support_copies_supermultiplicative Y hY n 1

/-- Every repeated support of a nonzero positive score is strictly positive. -/
theorem support_copies_pos (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (hne : Y ≠ 0) (n : ℕ) : 0 < support (copies (K := Fin n) Y) :=
  (pow_pos (support_pos Y hY hne) n).trans_le (support_power_le_copies Y hY n)

/-- For every positive complex score, the supremum of finite-copy roots is
the actual limit of the complete sequence, including the zero-score case. -/
theorem tendsto_supportRoot_regularized (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) : Tendsto (supportRoot Y) atTop (𝓝 (regularizedSupport Y)) := by
  by_cases hz : Y = 0
  · subst Y
    exact RepetitionRate.tendsto_supportRoot_regularized _ hY Matrix.transpose_zero
  · exact tendsto_roots_sup (fun n => support (copies (K := Fin n) Y))
      (support_copies_pos Y hY hz) (support_copies_supermultiplicative Y hY)
      (pairValue Y) (support_copies_le_pairValue Y hY)

/-- The complete operational control chain for every positive complex score;
the regularized quantity is the actual root limit by the preceding theorem. -/
theorem operational_control_chain (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hY : 0 ≤ Y) :
    support Y ≤ regularizedSupport Y ∧ regularizedSupport Y ≤ pairValue Y ∧
      pairValue Y ≤ Real.sqrt (support (Y * Y)) := by
  exact ⟨support_le_regularizedSupport Y hY, regularizedSupport_le_pairValue Y hY,
    Real.sqrt_le_sqrt (support_pair_le_square Y hY)⟩

end ActualSupport

end Extensions.RepetitionComplexRate
