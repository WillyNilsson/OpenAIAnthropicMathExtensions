import Extensions.RepetitionEntropyRemainder

/-! Exact exponential tilting of pair/singleton laws, including subprobability faces. -/
noncomputable section
namespace Extensions.RepetitionCountTilt
open Finset RepetitionClassical RepetitionCountLaw RepetitionEntropyRemainder
open scoped Classical
variable {I A P S : Type*} [Fintype I] [Fintype A] [Fintype P] [Fintype S]

omit [Fintype P] [Fintype S] in
theorem countScore_word (v : A → ℝ) (x : I → A) :
    countScore v (wordCounts x) = ∑ i, v (x i) := by
  simp only [countScore, wordCounts, count, Finset.card_eq_sum_ones,
    Finset.sum_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

omit [Fintype I] [Fintype A] in
theorem pairSingleton_nonneg (Q : A × A → ℝ) (u : A → ℝ)
    (hQ : ∀ a, 0 ≤ Q a) (hu : ∀ a, 0 ≤ u a) (x : PairSites P S → A) :
    0 ≤ pairSingleton Q u x := by
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => hQ _)
    (Finset.prod_nonneg fun _ _ => hu _)

omit [Fintype I] [Fintype A] in
theorem symLaw_nonneg (q : (PairSites P S → A) → ℝ) (hq : ∀ x, 0 ≤ q x)
    (x : PairSites P S → A) : 0 ≤ symLaw q x := by
  exact Finset.sum_nonneg fun π _ => mul_nonneg (uniform_isProb.1 π) (hq _)

omit [Fintype I] [Fintype A] in
theorem comparison_half_iid_le (Q : A × A → ℝ) (u : A → ℝ)
    (hQ : ∀ a, 0 ≤ Q a) (hu : ∀ a, 0 ≤ u a) (x : PairSites P S → A) :
    iid u x/2 ≤ comparison Q u x := by
  have h := symLaw_nonneg (pairSingleton Q u) (pairSingleton_nonneg Q u hQ hu) x
  dsimp only [comparison]
  linarith

omit [Fintype I] [Fintype A] in
theorem comparison_pos_of_nonneg (Q : A × A → ℝ) (u : A → ℝ)
    (hQ : ∀ a, 0 ≤ Q a) (hu : ∀ a, 0 < u a) (x : PairSites P S → A) :
    0 < comparison Q u x :=
  (div_pos (iid_pos u hu x) (by norm_num)).trans_le
    (comparison_half_iid_le Q u hQ (fun a => (hu a).le) x)

omit [Fintype I] in
theorem countLaw_comparison (Q : A × A → ℝ) (u : A → ℝ)
    (k : Counts (A := A) (Fintype.card (PairSites P S))) :
    countLaw (comparison (P := P) (S := S) Q u) k =
      (countLaw (pairSingleton Q u) k + countLaw (iid u) k)/2 := by
  simp only [countLaw, fiberMass, comparison]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  change (countLaw (symLaw (pairSingleton Q u)) k + countLaw (iid u) k)/2 = _
  rw [countLaw_symLaw]
  rfl

omit [Fintype I] in
theorem countLaw_comparison_half_pair (Q : A × A → ℝ) (u : A → ℝ)
    (hu : ∀ a, 0 ≤ u a)
    (k : Counts (A := A) (Fintype.card (PairSites P S))) :
    countLaw (pairSingleton (P := P) (S := S) Q u) k/2 ≤
      countLaw (comparison Q u) k := by
  rw [countLaw_comparison]
  have hn : 0 ≤ countLaw (iid (I := PairSites P S) u) k :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hu _
  linarith

omit [Fintype I] [Fintype A] in
def pairScore (v : A → ℝ) (x : PairSites P S → A) : ℝ :=
  ∑ p, (v (x (.inl (p,false))) + v (x (.inl (p,true))))

omit [Fintype I] [Fintype A] in
def singletonScore (v : A → ℝ) (x : PairSites P S → A) : ℝ :=
  ∑ s, v (x (.inr s))

omit [Fintype I] in
theorem pairScore_add_singleton (v : A → ℝ) (x : PairSites P S → A) :
    pairScore v x + singletonScore v x = countScore v (wordCounts x) := by
  rw [countScore_word]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    pairScore, singletonScore]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

omit [Fintype I] [Fintype P] in
theorem singletonScore_lower (v : A → ℝ) (x : PairSites P S → A) :
    -(Fintype.card S : ℝ)*(∑ a, |v a|) ≤ singletonScore v x := by
  have hbound (a : A) : -(∑ b, |v b|) ≤ v a := by
    have h := Finset.single_le_sum (f := fun b => |v b|)
      (fun b _ => abs_nonneg (v b)) (mem_univ a)
    linarith [neg_abs_le (v a)]
  calc
    _ = ∑ _s : S, -(∑ a, |v a|) := by simp
    _ ≤ _ := Finset.sum_le_sum fun s _ => hbound _

omit [Fintype I] [Fintype A] in
theorem pairSingleton_tilt (Q μ : A × A → ℝ) (u v : A → ℝ)
    (hμ : ∀ z, μ z = Q z*Real.exp (v z.1+v z.2)) (x : PairSites P S → A) :
    pairSingleton μ u x = pairSingleton Q u x * Real.exp (pairScore v x) := by
  change (∏ p, μ (x (.inl (p,false)),x (.inl (p,true)))) *
    (∏ s, u (x (.inr s))) = _
  simp_rw [hμ]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  change ((∏ p, Q (x (.inl (p,false)),x (.inl (p,true)))) * Real.exp (pairScore v x)) *
    (∏ s, u (x (.inr s))) =
    ((∏ p, Q (x (.inl (p,false)),x (.inl (p,true)))) * (∏ s, u (x (.inr s)))) *
      Real.exp (pairScore v x)
  ring

omit [Fintype I] [Fintype A] in
theorem pairSingleton_untilt (Q μ : A × A → ℝ) (u v : A → ℝ)
    (hμ : ∀ z, μ z = Q z*Real.exp (v z.1+v z.2)) (x : PairSites P S → A) :
    pairSingleton Q u x = pairSingleton μ u x * Real.exp (-pairScore v x) := by
  rw [pairSingleton_tilt Q μ u v hμ, mul_assoc, ← Real.exp_add]
  simp

omit [Fintype I] in
/-- The only tilt loss is bounded by the fixed number of singleton scores. -/
theorem countLaw_untilt_lower (Q μ : A × A → ℝ) (u v : A → ℝ)
    (hμnonneg : ∀ z, 0 ≤ μ z) (hu : ∀ a, 0 ≤ u a)
    (hμ : ∀ z, μ z = Q z*Real.exp (v z.1+v z.2))
    (k : Counts (A := A) (Fintype.card (PairSites P S))) :
    Real.exp (-countScore v k-(Fintype.card S:ℝ)*(∑ a, |v a|)) *
      countLaw (pairSingleton μ u) k ≤ countLaw (pairSingleton (P := P) (S := S) Q u) k := by
  unfold countLaw fiberMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have hxk := (Finset.mem_filter.mp hx).2
  have hp := pairScore_add_singleton v x
  rw [hxk] at hp
  have hs := singletonScore_lower v x
  have he : Real.exp (-countScore v k-(Fintype.card S:ℝ)*(∑ a, |v a|)) ≤
      Real.exp (-pairScore v x) := Real.exp_le_exp.mpr (by linarith)
  rw [pairSingleton_untilt Q μ u v hμ x]
  exact (mul_le_mul_of_nonneg_right he (pairSingleton_nonneg μ u hμnonneg hu x)).trans_eq
    (mul_comm _ _)

end Extensions.RepetitionCountTilt
