import Extensions.RepetitionCountStirling

/-!
# Uniform relative-entropy remainder from literal count estimates

A quadratic count estimate and the exact iid variance control the entire
relative entropy, including counts outside the interior region. The proof
uses finite sums only; there is no unproved concentration or local limit premise.
The local estimate is supplied by the separately constructed pair/singleton law.
-/
noncomputable section
namespace Extensions.RepetitionEntropyRemainder
open Finset RepetitionClassical RepetitionCountLaw RepetitionRelativeEntropy
  RepetitionIidMoments RepetitionCountStirling
open scoped Classical

variable {Ω I A : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype A]

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem expectation_le_of_local_quadratic
    (p g a F : Ω → ℝ) (hp : IsProb p) (hF : ∀ x, 0 ≤ F x)
    (n τ C₀ C₁ B : ℝ) (hn : 0 < n) (hτ : 0 < τ)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B)
    (hmean : expectation p F ≤ n)
    (hlocal : ∀ x, F x < τ*n^2 → g x ≤ a x + C₀ + C₁*(F x/n))
    (hglobal : ∀ x, g x ≤ a x + B*n) :
    expectation p g ≤ expectation p a + C₀ + C₁ + B/τ := by
  have hcoef : 0 ≤ C₁ + B/τ := add_nonneg hC₁ (div_nonneg hB hτ.le)
  have hpoint (x : Ω) :
      g x ≤ a x + C₀ + (C₁ + B/τ)*(F x/n) := by
    have hFn : 0 ≤ F x/n := div_nonneg (hF x) hn.le
    by_cases hx : F x < τ*n^2
    · have h := hlocal x hx
      have he := mul_nonneg (div_nonneg hB hτ.le) hFn
      nlinarith
    · have hFx : τ*n^2 ≤ F x := le_of_not_gt hx
      have hmajor : B*n ≤ (B/τ)*(F x/n) := by
        calc
          B*n = (B/τ)*((τ*n^2)/n) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hFx hn.le) (div_nonneg hB hτ.le)
      have hnC := mul_nonneg hC₁ hFn
      have hg := hglobal x
      nlinarith
  have hbound := expectation_mono p g _ hp.1 hpoint
  have hdivide : expectation p (fun x => F x/n) = expectation p F/n := by
    simp only [expectation, mul_div_assoc, Finset.sum_div]
  rw [expectation_add, expectation_add, expectation_const p hp,
    expectation_const_mul, hdivide] at hbound
  have he : expectation p F/n ≤ 1 := (div_le_one hn).mpr hmean
  have hmul := mul_le_mul_of_nonneg_left he hcoef
  linarith

omit [Fintype Ω] [Fintype I] [DecidableEq I] in
def countScore {n : ℕ} (v : A → ℝ) (k : Counts (A := A) n) : ℝ :=
  ∑ a, (k.1 a : ℝ)*v a

omit [Fintype Ω] [Fintype I] [DecidableEq I] in
def countDistance {n : ℕ} (r : A → ℝ) (k : Counts (A := A) n) : ℝ :=
  ∑ a, ((k.1 a : ℝ)-(n:ℝ)*r a)^2

omit [Fintype Ω] [Fintype I] [DecidableEq I] in
theorem countDistance_nonneg {n : ℕ} (r : A → ℝ) (k : Counts (A := A) n) :
    0 ≤ countDistance r k := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype Ω] in
theorem countScore_mean (r : A → ℝ) (hr : IsProb r) (v : A → ℝ) :
    expectation (countLaw (iid (I := I) r)) (countScore v) =
      (Fintype.card I : ℝ)*(∑ a, r a*v a) := by
  change (∑ k, fiberMass (iid r) wordCounts k * countScore v k) = _
  rw [← expectation_fiber]
  change expectation (iid r) (fun x => ∑ a, (count x a : ℝ)*v a) = _
  rw [expectation_sum]
  calc
    _ = ∑ a, expectation (iid (I := I) r) (fun x => (count x a : ℝ)) * v a := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [expectation, Finset.sum_mul, mul_assoc]
    _ = _ := by simp only [iid_count_mean r hr, mul_assoc, ← Finset.mul_sum]

omit [Fintype Ω] in
theorem countDistance_mean_le (r : A → ℝ) (hr : IsProb r) :
    expectation (countLaw (iid (I := I) r)) (countDistance r) ≤ Fintype.card I := by
  change (∑ k, fiberMass (iid r) wordCounts k * countDistance r k) ≤ _
  rw [← expectation_fiber]
  exact iid_countDeviation_le r hr

omit [Fintype Ω] in
/-- A finite-sample KL bound from local and global estimates on actual count laws. -/
theorem kl_le_of_count_local
    (r : A → ℝ) (hr : IsProb r) (q : (I → A) → ℝ)
    (hq : ∀ x, 0 < q x)
    (hqconst : ∀ x y, wordCounts x = wordCounts y → q x = q y)
    (v : A → ℝ) (τ C₀ C₁ B : ℝ)
    (hn : 0 < Fintype.card I) (hτ : 0 < τ)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B)
    (hlocal : ∀ k : Counts (A := A) (Fintype.card I),
      countDistance r k < τ*(Fintype.card I : ℝ)^2 →
      Real.log (countLaw (iid r) k) - Real.log (countLaw q k) ≤
        countScore v k + C₀ + C₁*(countDistance r k/(Fintype.card I : ℝ)))
    (hglobal : ∀ k : Counts (A := A) (Fintype.card I),
      Real.log (countLaw (iid r) k) - Real.log (countLaw q k) ≤
        countScore v k + B*(Fintype.card I : ℝ)) :
    kl (iid r) q ≤ (Fintype.card I : ℝ)*(∑ a, r a*v a) + C₀ + C₁ + B/τ := by
  have hpconst : ∀ x y : I → A, wordCounts x = wordCounts y → iid r x = iid r y := by
    intro x y h
    obtain ⟨π, rfl⟩ := exists_wordPerm_of_counts_eq x y h
    exact iid_wordPerm r π y
  rw [kl_sufficient_statistic (iid r) q wordCounts (supports_of_pos _ _ hq)
    hpconst hqconst]
  have h := expectation_le_of_local_quadratic
    (countLaw (iid (I := I) r))
    (fun k => Real.log (countLaw (iid r) k)-Real.log (countLaw q k))
    (countScore v) (countDistance r) (countLaw_isProb _ (iid_isProb r hr))
    (countDistance_nonneg r) (Fintype.card I) τ C₀ C₁ B
    (Nat.cast_pos.mpr hn) hτ hC₀ hC₁ hB (countDistance_mean_le r hr) hlocal hglobal
  rw [countScore_mean r hr v] at h
  exact h

omit [Fintype Ω] [Fintype I] [DecidableEq I] in
theorem countScore_le {n : ℕ} (k : Counts (A := A) n) (v : A → ℝ)
    (B : ℝ) (hv : ∀ a, v a ≤ B) : countScore v k ≤ (n:ℝ)*B := by
  have hk : (∑ a, (k.1 a:ℝ)) = n := by exact_mod_cast k.2
  calc
    _ ≤ ∑ a, (k.1 a:ℝ)*B := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hv a) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hk]

omit [Fintype Ω] [Fintype I] [DecidableEq I] in
theorem countScore_add {n : ℕ} (k : Counts (A := A) n) (v w : A → ℝ) :
    countScore (v+w) k = countScore v k + countScore w k := by
  simp only [countScore, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [Fintype Ω] [Fintype I] [DecidableEq I] in
theorem log_countMass_sub {n : ℕ} (r u : A → ℝ)
    (hr : ∀ a, 0 < r a) (hu : ∀ a, 0 < u a) (k : Counts (A := A) n) :
    Real.log (countMass r k)-Real.log (countMass u k) =
      countScore (fun a => Real.log (r a)-Real.log (u a)) k := by
  rw [log_countMass r hr k, log_countMass u hu k]
  simp only [countScore, mul_sub, Finset.sum_sub_distrib]
  ring

omit [Fintype Ω] in
theorem countLaw_mono (p q : (I → A) → ℝ) (hpq : ∀ x, p x ≤ q x)
    (k : Counts (A := A) (Fintype.card I)) : countLaw p k ≤ countLaw q k :=
  Finset.sum_le_sum fun x _ => hpq x

omit [Fintype Ω] in
theorem countLaw_half_iid_le (u : A → ℝ) (q : (I → A) → ℝ)
    (hq : ∀ x, iid u x/2 ≤ q x)
    (k : Counts (A := A) (Fintype.card I)) : countMass u k/2 ≤ countLaw q k := by
  rw [countMass_eq_countLaw]
  have h := countLaw_mono (fun x => iid u x/2) q hq k
  simpa only [countLaw, fiberMass, Finset.sum_div] using h

omit [Fintype Ω] [Fintype I] [DecidableEq I] in
def globalCoefficient (r u v : A → ℝ) : ℝ :=
  (∑ a, |Real.log (r a)-Real.log (u a)-v a|) + Real.log 2

omit [Fintype Ω] [Fintype I] [DecidableEq I] in
theorem globalCoefficient_nonneg (r u v : A → ℝ) : 0 ≤ globalCoefficient r u v :=
  add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Real.log_nonneg (by norm_num))

omit [Fintype Ω] in
/-- The iid half of the comparison bounds every count likelihood ratio, also on faces. -/
theorem global_count_log_ratio (r u v : A → ℝ)
    (hr : ∀ a, 0 < r a) (hu : ∀ a, 0 < u a)
    (q : (I → A) → ℝ) (hq : ∀ x, iid u x/2 ≤ q x)
    (hn : 0 < Fintype.card I)
    (k : Counts (A := A) (Fintype.card I)) :
    Real.log (countLaw (iid r) k)-Real.log (countLaw q k) ≤
      countScore v k + globalCoefficient r u v*(Fintype.card I : ℝ) := by
  have hmass := countLaw_half_iid_le u q hq k
  have hupos := countMass_pos u hu k
  have hlog := Real.log_le_log (div_pos hupos (by norm_num)) hmass
  rw [Real.log_div (ne_of_gt hupos) (by norm_num)] at hlog
  have hn1 : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let w : A → ℝ := fun a => Real.log (r a)-Real.log (u a)-v a
  let B : ℝ := ∑ a, |w a|
  have hw : ∀ a, w a ≤ B := by
    intro a
    apply (le_abs_self _).trans
    change |w a| ≤ ∑ b, |w b|
    exact Finset.single_le_sum (fun b _ => abs_nonneg (w b)) (mem_univ a)
  have hscore := countScore_le k w B hw
  have hsplit : (fun a => Real.log (r a)-Real.log (u a)) = v+w := by
    funext a
    simp only [Pi.add_apply, w]
    ring
  have hd := log_countMass_sub r u hr hu k
  rw [hsplit, countScore_add] at hd
  rw [← countMass_eq_countLaw r k]
  change Real.log (countMass r k)-Real.log (countLaw q k) ≤
    countScore v k + (B+Real.log 2)*(Fintype.card I : ℝ)
  have h2 := mul_le_mul_of_nonneg_left hn1 hlog2
  nlinarith

end Extensions.RepetitionEntropyRemainder
