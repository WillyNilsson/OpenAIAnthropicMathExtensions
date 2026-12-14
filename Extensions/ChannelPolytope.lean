import Extensions.ChannelBoundary

/-!
Finite rational generators for the full optimal-input fiber and its
likelihood laws. No rationality of the optimized input is assumed.
-/
namespace Extensions.ChannelPolytope
open Finset Real Laws
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

def Optimal (W : X → Y → ℝ) (p : X → ℝ) : Prop :=
  Prob p ∧ information p W = capacity W

private def support (p : X → ℝ) : Finset X := by
  classical
  exact univ.filter (fun x => 0 < p x)

private lemma mem_support (p : X → ℝ) (x : X) : x ∈ support p ↔ 0 < p x := by
  classical
  simp [support]

private lemma rational_optimal [Nonempty Y] (W : X → Y → ℚ)
    (rows : ∀ x, Prob (Endpoints.castW W x)) (q : Y → ℚ)
    (p : X → ℝ) (hp : Optimal (Endpoints.castW W) p)
    (output : out p (Endpoints.castW W) = Endpoints.lift q) :
    ∃ a : X → ℚ, Optimal (Endpoints.castW W) (Endpoints.lift a) ∧
      out (Endpoints.lift a) (Endpoints.castW W) = Endpoints.lift q ∧
      ∀ x, Endpoints.lift a x = 0 ↔ p x = 0 := by
  obtain ⟨a, ha, same, zeros⟩ := Endpoints.rational_input p hp.1 W q output
  have cert := ChannelBoundary.optimality (Endpoints.castW W) rows p hp.1 hp.2
  have active := (cert.2.2 p hp.1).mp hp.2
  refine ⟨a, ⟨ha, ?_⟩, same, ?_⟩
  · apply (cert.2.2 (Endpoints.lift a) ha).mpr
    refine ⟨same.trans output.symm, ?_⟩
    intro x hx
    apply active.2 x
    have ne : p x ≠ 0 := by
      intro h
      have az := (zeros x).mpr h
      have : Endpoints.lift a x = 0 := by simp [Endpoints.lift, az]
      exact hx.ne' this
    exact lt_of_le_of_ne (hp.1.1 x) (Ne.symm ne)
  intro x
  simpa only [Endpoints.lift, Rat.cast_eq_zero] using zeros x

private lemma peel (p a : X → ℝ) (hp : Prob p) (ha : Prob a)
    (zeros : ∀ x, a x = 0 ↔ p x = 0) (different : p ≠ a) :
    ∃ (t : ℝ) (b : X → ℝ), 0 < t ∧ t < 1 ∧ Prob b ∧
      support b ⊂ support p ∧ ∀ x, p x = t * a x + (1 - t) * b x := by
  classical
  have nonempty : (support p).Nonempty := by
    by_contra h
    have zero (x : X) : p x = 0 := by
      have nonpos : p x ≤ 0 := not_lt.mp (fun hpos => h ⟨x, (mem_support p x).mpr hpos⟩)
      exact le_antisymm nonpos (hp.1 x)
    have s := hp.2
    simp only [zero, sum_const_zero] at s
    norm_num at s
  have apos (x : X) (hx : x ∈ support p) : 0 < a x := by
    apply lt_of_le_of_ne (ha.1 x)
    intro z
    exact ((mem_support p x).mp hx).ne' ((zeros x).mp z.symm)
  obtain ⟨z, hz, minimal⟩ := exists_min_image (support p) (fun x => p x / a x) nonempty
  let t := p z / a z
  have tp : 0 < t := div_pos ((mem_support p z).mp hz) (apos z hz)
  have diff_nonneg (x : X) : 0 ≤ p x - t * a x := by
    by_cases h : x ∈ support p
    · have hmin : t ≤ p x / a x := minimal x h
      exact sub_nonneg.mpr ((le_div_iff₀ (apos x h)).mp hmin)
    have pz : p x = 0 := le_antisymm (not_lt.mp (fun hpos => h ((mem_support p x).mpr hpos))) (hp.1 x)
    simp [pz, (zeros x).mpr pz]
  have total : (∑ x, (p x - t * a x)) = 1 - t := by
    simp only [sum_sub_distrib, ← mul_sum, hp.2, ha.2, mul_one]
  have tle : t ≤ 1 := by
    have h := sum_nonneg (s := (univ : Finset X)) (fun x _ => diff_nonneg x)
    rw [total] at h
    linarith only [h]
  have tlt : t < 1 := lt_of_le_of_ne tle (by
    intro eq
    apply different
    funext x
    have lower := single_le_sum (f := fun x => p x - t * a x)
      (fun x _ => diff_nonneg x) (mem_univ x)
    rw [total, eq] at lower
    have nonneg := diff_nonneg x
    rw [eq] at nonneg
    linarith only [lower, nonneg])
  let b := fun x => (p x - t * a x) / (1 - t)
  have bp : Prob b := by
    refine ⟨fun x => div_nonneg (diff_nonneg x) (sub_nonneg.mpr tlt.le), ?_⟩
    simp only [b, div_eq_mul_inv, ← sum_mul, total]
    exact mul_inv_cancel₀ (sub_pos.mpr tlt).ne'
  have subset : support b ⊆ support p := by
    intro x hx
    apply (mem_support p x).mpr
    by_contra h
    have pz : p x = 0 := le_antisymm (not_lt.mp h) (hp.1 x)
    have bz : b x = 0 := by simp [b, pz, (zeros x).mpr pz]
    exact ((mem_support b x).mp hx).ne' bz
  have bz : b z = 0 := by
    dsimp [b, t]
    rw [div_mul_cancel₀ _ (apos z hz).ne', sub_self, zero_div]
  refine ⟨t, b, tp, tlt, bp, ?_, ?_⟩
  · exact Finset.ssubset_iff_subset_ne.mpr ⟨subset, fun same =>
      ((mem_support b z).mp (same.symm ▸ hz)).ne' bz⟩
  intro x
  dsimp [b]
  rw [mul_div_cancel₀ _ (sub_pos.mpr tlt).ne']
  ring

private def combine {A : Type} [Fintype A] (u : A → ℝ) (a : A → X → ℝ) (x : X) :=
  ∑ s, u s * a s x

private lemma combine_score {A : Type} [Fintype A] (u : A → ℝ)
    (a : A → X → ℝ) (f : X → ℝ) :
    (∑ x, combine u a x * f x) = ∑ s, u s * ∑ x, a s x * f x := by
  simp only [combine, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring

private lemma combine_prob {A : Type} [Fintype A] {u : A → ℝ}
    {a : A → X → ℝ} (hu : Prob u) (ha : ∀ s, Prob (a s)) : Prob (combine u a) := by
  refine ⟨fun x => sum_nonneg fun s _ => mul_nonneg (hu.1 s) ((ha s).1 x), ?_⟩
  unfold combine
  rw [sum_comm]
  simp only [← mul_sum, fun s => (ha s).2, mul_one, hu.2]

omit [Fintype Y] in
private lemma combine_output {A : Type} [Fintype A] (u : A → ℝ)
    (a : A → X → ℝ) (W : X → Y → ℝ) :
    out (combine u a) W = fun y => ∑ s, u s * out (a s) W y := by
  funext y
  exact combine_score u a (fun x => W x y)

private lemma combine_optimal {A : Type} [Fintype A] (W : X → Y → ℝ)
    (q : Y → ℝ) (a : A → X → ℝ) (ha : ∀ s, Optimal W (a s))
    (same : ∀ s, out (a s) W = q) (u : A → ℝ) (hu : Prob u) :
    Optimal W (combine u a) := by
  have output : out (combine u a) W = q := by
    rw [combine_output]
    funext y
    simp only [same, ← sum_mul, hu.2, one_mul]
  refine ⟨combine_prob hu (fun s => (ha s).1), ?_⟩
  unfold information
  rw [output, combine_score]
  have rowscore (s) : (∑ x, a s x * rowD q (W x)) = capacity W := by
    have h := (ha s).2
    unfold information at h
    rwa [same s] at h
  simp only [rowscore, ← sum_mul, hu.2, one_mul]

private lemma peel_optimal [Nonempty Y] (W : X → Y → ℝ)
    (rows : ∀ x, Prob (W x)) (p a : X → ℝ) (hp : Optimal W p) (ha : Prob a)
    (same : out a W = out p W) (zeros : ∀ x, a x = 0 ↔ p x = 0)
    (different : p ≠ a) :
    ∃ (t : ℝ) (b : X → ℝ), 0 < t ∧ t < 1 ∧ Optimal W b ∧
      support b ⊂ support p ∧ ∀ x, p x = t * a x + (1 - t) * b x := by
  obtain ⟨t, b, tp, tlt, bp, sub, decomposition⟩ := peel p a hp.1 ha zeros different
  have output : out b W = out p W := by
    funext y
    have relation : out p W y = t * out a W y + (1 - t) * out b W y := by
      calc
        _ = ∑ x, (t * a x + (1 - t) * b x) * W x y :=
          sum_congr rfl fun x _ => congrArg (fun z => z * W x y) (decomposition x)
        _ = _ := by simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, out]
    rw [same] at relation
    apply mul_left_cancel₀ (sub_pos.mpr tlt).ne'
    nlinarith only [relation]
  have cert := ChannelBoundary.optimality W rows p hp.1 hp.2
  have active := (cert.2.2 p hp.1).mp hp.2
  have bo : information b W = capacity W := by
    apply (cert.2.2 b bp).mpr
    refine ⟨output, ?_⟩
    intro x hx
    exact active.2 x ((mem_support p x).mp (sub.subset ((mem_support b x).mpr hx)))
  exact ⟨t, b, tp, tlt, ⟨bp, bo⟩, sub, decomposition⟩

/-- The complete set of optimal priors of a rational finite channel with
rational optimal output is the convex hull of a finite list of rational
optimal priors. The list is indexed by support faces; no unproved assertion
about rational polyhedral vertices is used. Inputs being represented are real. -/
theorem rational_generators [Nonempty X] [Nonempty Y] (W : X → Y → ℚ)
    (rows : ∀ x, Prob (Endpoints.castW W x)) (q : Y → ℚ)
    (hit : ∃ p, Optimal (Endpoints.castW W) p ∧ out p (Endpoints.castW W) = Endpoints.lift q) :
    ∃ a : Finset X → X → ℚ,
      (∀ s, Optimal (Endpoints.castW W) (Endpoints.lift (a s))) ∧
      (∀ s, out (Endpoints.lift (a s)) (Endpoints.castW W) = Endpoints.lift q) ∧
      ∀ p : X → ℝ, Optimal (Endpoints.castW W) p ↔
        ∃ u : Finset X → ℝ, Prob u ∧
          ∀ x, p x = ∑ s, u s * Endpoints.lift (a s) x := by
  classical
  obtain ⟨p0, hp0, out0⟩ := hit
  have common (p : X → ℝ) (hp : Optimal (Endpoints.castW W) p) :
      out p (Endpoints.castW W) = Endpoints.lift q :=
    (CapacityZero.optimal_output_unique _ rows p p0 hp.1 hp0.1 hp.2 hp0.2).trans out0
  obtain ⟨a0, ha0, qa0, za0⟩ := rational_optimal W rows q p0 hp0 out0
  have selections (s : Finset X) : ∃ a : X → ℚ,
      Optimal (Endpoints.castW W) (Endpoints.lift a) ∧
      out (Endpoints.lift a) (Endpoints.castW W) = Endpoints.lift q ∧
      ∀ p, Optimal (Endpoints.castW W) p → support p = s →
        ∀ x, Endpoints.lift a x = 0 ↔ p x = 0 := by
    by_cases existsPoint : ∃ p, Optimal (Endpoints.castW W) p ∧ support p = s
    · obtain ⟨p, hp, sp⟩ := existsPoint
      obtain ⟨a, ha, qa, za⟩ := rational_optimal W rows q p hp (common p hp)
      refine ⟨a, ha, qa, ?_⟩
      intro r hr sr x
      rw [za x]
      have supports : (0 < p x) ↔ 0 < r x := by
        rw [← mem_support, ← mem_support, sp, sr]
      constructor
      · intro z
        exact le_antisymm (not_lt.mp (fun h => (supports.mpr h).ne' z)) (hr.1.1 x)
      intro z
      exact le_antisymm (not_lt.mp (fun h => (supports.mp h).ne' z)) (hp.1.1 x)
    refine ⟨a0, ha0, qa0, ?_⟩
    intro p hp sp
    exact False.elim (existsPoint ⟨p, hp, sp⟩)
  choose a ha using selections
  have represent : ∀ n : ℕ, ∀ p : X → ℝ, Optimal (Endpoints.castW W) p →
      (support p).card = n → ∃ u : Finset X → ℝ, Prob u ∧
        ∀ x, p x = ∑ s, u s * Endpoints.lift (a s) x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hp size
      let s := support p
      let b := Endpoints.lift (a s)
      have hb : Optimal (Endpoints.castW W) b := (ha s).1
      by_cases equal : p = b
      · refine ⟨fun z => if z = s then 1 else 0, ?_, ?_⟩
        · constructor
          · intro z
            dsimp only
            split_ifs <;> norm_num
          simp
        intro x
        calc
          p x = b x := congrFun equal x
          _ = _ := by simp [b, ite_mul]
      have same : out b (Endpoints.castW W) = out p (Endpoints.castW W) :=
        (ha s).2.1.trans (common p hp).symm
      obtain ⟨t, r, tp, tlt, hr, smaller, decomp⟩ :=
        peel_optimal _ rows p b hp hb.1 same ((ha s).2.2 p hp rfl) equal
      obtain ⟨u, hu, representation⟩ := ih (support r).card
        (by simpa only [← size] using card_lt_card smaller) r hr rfl
      let weights := fun z : Finset X => t * (if z = s then 1 else 0) + (1 - t) * u z
      have wp : Prob weights := by
        constructor
        · intro z
          have point : (0 : ℝ) ≤ if z = s then 1 else 0 := by split_ifs <;> norm_num
          exact add_nonneg (mul_nonneg tp.le point) (mul_nonneg (sub_nonneg.mpr tlt.le) (hu.1 z))
        simp [weights, sum_add_distrib, ← mul_sum, hu.2]
      refine ⟨weights, wp, ?_⟩
      intro x
      rw [decomp x, representation x]
      simp only [weights, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, ite_mul,
        one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
      rfl
  refine ⟨a, fun s => (ha s).1, fun s => (ha s).2.1, ?_⟩
  intro p
  constructor
  · intro hp
    exact represent (support p).card p hp rfl
  rintro ⟨u, hu, hp⟩
  have equal : p = combine u (fun s => Endpoints.lift (a s)) := funext hp
  rw [equal]
  exact combine_optimal _ (Endpoints.lift q) _ (fun s => (ha s).1)
    (fun s => (ha s).2.1) u hu

private def ratio (W : X → Y → ℚ) (q : Y → ℚ) (z : X × Y) : ℚ :=
  if 0 < W z.1 z.2 then W z.1 z.2 / q z.2 else 1

omit [Fintype X] [Fintype Y] in
private lemma ratio_positive (W : X → Y → ℚ) (q : Y → ℚ)
    (supportq : ∀ x y, 0 < W x y → 0 < q y) (z : X × Y) : 0 < ratio W q z := by
  unfold ratio
  split_ifs with h
  · exact div_pos h (supportq _ _ h)
  exact zero_lt_one

private lemma rational_nonneg {A : Type} [Fintype A] (a : A → ℚ)
    (ha : Prob (Endpoints.lift a)) (x : A) : 0 ≤ a x := by
  exact_mod_cast (show (0 : ℝ) ≤ (a x : ℝ) from ha.1 x)

private lemma rational_sum {A : Type} [Fintype A] (a : A → ℚ)
    (ha : Prob (Endpoints.lift a)) : (∑ x, a x) = 1 := by
  exact_mod_cast (show (∑ x, (a x : ℝ)) = 1 from ha.2)

private lemma reciprocal_cell (W : X → Y → ℚ) (q : Y → ℚ) (a : X → ℚ)
    (rows : ∀ x, Prob (Endpoints.castW W x)) (hq : Prob (Endpoints.lift q))
    (ha : Prob (Endpoints.lift a))
    (supportq : ∀ x y, 0 < W x y → 0 < q y) (z : X × Y) :
    a z.1 * W z.1 z.2 / ratio W q z ≤ a z.1 * q z.2 := by
  have ap : 0 ≤ a z.1 := rational_nonneg a ha z.1
  have qp : 0 ≤ q z.2 := rational_nonneg q hq z.2
  have wp : 0 ≤ W z.1 z.2 := rational_nonneg (W z.1) (rows z.1) z.2
  unfold ratio
  split_ifs with h
  · exact le_of_eq (by field_simp [h.ne', (supportq _ _ h).ne'])
  have wz : W z.1 z.2 = 0 := le_antisymm (not_lt.mp h) wp
  simp only [wz, mul_zero, zero_div]
  exact mul_nonneg ap qp

private def law (W : X → Y → ℚ) (q : Y → ℚ) (a : X → ℚ)
    (rows : ∀ x, Prob (Endpoints.castW W x)) (hq : Prob (Endpoints.lift q))
    (ha : Prob (Endpoints.lift a))
    (supportq : ∀ x y, 0 < W x y → 0 < q y) : Law (X × Y) where
  p z := a z.1 * W z.1 z.2
  r := ratio W q
  nonneg z := by
    have ap : 0 ≤ a z.1 := rational_nonneg a ha z.1
    have wp : 0 ≤ W z.1 z.2 := rational_nonneg (W z.1) (rows z.1) z.2
    exact mul_nonneg ap wp
  unit := by
    have row_unit (x) : (∑ y, W x y) = 1 := rational_sum (W x) (rows x)
    have a_unit : (∑ x, a x) = 1 := rational_sum a ha
    simp only [Fintype.sum_prod_type, ← mul_sum, row_unit, mul_one, a_unit]
  pos := ratio_positive W q supportq
  fit := by
    calc
      _ ≤ ∑ z : X × Y, a z.1 * q z.2 :=
        sum_le_sum fun z _ => reciprocal_cell W q a rows hq ha supportq z
      _ = 1 := by
        have q_unit : (∑ y, q y) = 1 := rational_sum q hq
        have a_unit : (∑ x, a x) = 1 := rational_sum a ha
        simp only [Fintype.sum_prod_type, ← mul_sum, q_unit, mul_one, a_unit]

private lemma law_test (W : X → Y → ℚ) (q : Y → ℚ) (a : X → ℚ)
    (rows : ∀ x, Prob (Endpoints.castW W x)) (hq : Prob (Endpoints.lift q))
    (ha : Prob (Endpoints.lift a))
    (supportq : ∀ x y, 0 < W x y → 0 < q y) (g : ℝ → ℝ) :
    (∑ z, ((law W q a rows hq ha supportq).p z : ℝ) *
      g ((law W q a rows hq ha supportq).r z : ℝ)) =
    ∑ x, Endpoints.lift a x * ∑ y, Endpoints.castW W x y *
      g (Endpoints.castW W x y / Endpoints.lift q y) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  change ((a x * W x y : ℚ) : ℝ) * g ((ratio W q (x, y) : ℚ) : ℝ) = _
  by_cases h : 0 < W x y
  · simp only [ratio, if_pos h, Rat.cast_mul, Rat.cast_div, Endpoints.castW,
      Endpoints.lift, mul_assoc]
  have wz : W x y = 0 :=
    le_antisymm (not_lt.mp h) (rational_nonneg (W x) (rows x) y)
  simp [wz, Endpoints.castW]

private lemma law_full (W : X → Y → ℚ) (q : Y → ℚ) (a : X → ℚ)
    (rows : ∀ x, Prob (Endpoints.castW W x)) (hq : Prob (Endpoints.lift q))
    (ha : Prob (Endpoints.lift a))
    (supportq : ∀ x y, 0 < W x y → 0 < q y) (positive : ∀ x y, 0 < W x y) :
    (∑ z, (law W q a rows hq ha supportq).p z /
      (law W q a rows hq ha supportq).r z) = 1 := by
  have cell (z : X × Y) : (law W q a rows hq ha supportq).p z /
      (law W q a rows hq ha supportq).r z = a z.1 * q z.2 := by
    change a z.1 * W z.1 z.2 / ratio W q z = _
    rw [ratio, if_pos (positive _ _)]
    field_simp [(positive _ _).ne', (supportq _ _ (positive _ _)).ne']
  have q_unit : (∑ y, q y) = 1 := rational_sum q hq
  have a_unit : (∑ x, a x) = 1 := rational_sum a ha
  simp only [cell, Fintype.sum_prod_type, ← mul_sum, q_unit, mul_one, a_unit]

/-- The actual expectation of a test function of the likelihood ratio.
Zero-probability cells contribute zero, including identically unused columns. -/
def statistic (W : X → Y → ℝ) (p : X → ℝ) (g : ℝ → ℝ) :=
  ∑ x, p x * ∑ y, W x y * g (W x y / out p W y)

/-- Necessity in the likelihood-law polytope classification, including all
real capacity-achieving priors. A finite list of rational laws has the common
log mean equal to actual capacity; its full convex hull is exactly the set of
actual likelihood laws. Equality is against every real test function, so it
includes indicator functions and joint moment prescriptions. Positive channel
entries force reciprocal moment one for every generating law. -/
theorem likelihood_laws [Nonempty X] [Nonempty Y] (W : X → Y → ℚ)
    (rows : ∀ x, Prob (Endpoints.castW W x)) (q : Y → ℚ)
    (hit : ∃ p, Optimal (Endpoints.castW W) p ∧ out p (Endpoints.castW W) = Endpoints.lift q) :
    ∃ L : Finset X → Law (X × Y),
      (∀ s, (L s).mean = capacity (Endpoints.castW W)) ∧
      (∀ p : X → ℝ, Prob p → (information p (Endpoints.castW W) = capacity (Endpoints.castW W) ↔
        ∃ u : Finset X → ℝ, Prob u ∧ ∀ g : ℝ → ℝ,
          statistic (Endpoints.castW W) p g =
            ∑ s, u s * ∑ z, ((L s).p z : ℝ) * g ((L s).r z : ℝ))) ∧
      (∀ u : Finset X → ℝ, Prob u → ∃ p : X → ℝ,
        Optimal (Endpoints.castW W) p ∧ ∀ g : ℝ → ℝ,
          statistic (Endpoints.castW W) p g =
            ∑ s, u s * ∑ z, ((L s).p z : ℝ) * g ((L s).r z : ℝ)) ∧
      ((∀ x y, 0 < W x y) → ∀ s, ∑ z, (L s).p z / (L s).r z = 1) := by
  classical
  obtain ⟨p0, hp0, out0⟩ := hit
  have common (p : X → ℝ) (hp : Optimal (Endpoints.castW W) p) :
      out p (Endpoints.castW W) = Endpoints.lift q :=
    (CapacityZero.optimal_output_unique _ rows p p0 hp.1 hp0.1 hp.2 hp0.2).trans out0
  have qp : Prob (Endpoints.lift q) := out0 ▸ out_prob hp0.1 rows
  have qs : ∀ x y, 0 < W x y → 0 < q y := by
    intro x y h
    have pos := (ChannelBoundary.optimal_output_support _ rows p0 hp0.1 hp0.2 y).mpr
      ⟨x, by change (0 : ℝ) < (W x y : ℝ); exact_mod_cast h⟩
    rw [out0] at pos
    change (0 : ℝ) < (q y : ℝ) at pos
    exact_mod_cast pos
  obtain ⟨a, ha, qa, generate⟩ := rational_generators W rows q ⟨p0, hp0, out0⟩
  let L := fun s => law W q (a s) rows qp (ha s).1 qs
  have tests (s : Finset X) (g : ℝ → ℝ) :
      (∑ z, ((L s).p z : ℝ) * g ((L s).r z : ℝ)) =
      ∑ x, Endpoints.lift (a s) x * ∑ y, Endpoints.castW W x y *
        g (Endpoints.castW W x y / Endpoints.lift q y) := law_test W q (a s) rows qp (ha s).1 qs g
  have means (s : Finset X) : (L s).mean = capacity (Endpoints.castW W) := by
    unfold Law.mean
    rw [tests]
    have opt := (ha s).2
    unfold information rowD at opt
    rwa [qa s] at opt
  have mixture (p : X → ℝ) (hp : Optimal (Endpoints.castW W) p)
      (u : Finset X → ℝ) (decomp : ∀ x, p x = ∑ s, u s * Endpoints.lift (a s) x)
      (g : ℝ → ℝ) : statistic (Endpoints.castW W) p g =
        ∑ s, u s * ∑ z, ((L s).p z : ℝ) * g ((L s).r z : ℝ) := by
    unfold statistic
    rw [common p hp]
    simp_rw [tests]
    have equal : p = combine u (fun s => Endpoints.lift (a s)) := funext decomp
    rw [equal]
    exact combine_score _ _ _
  refine ⟨L, means, ?_, ?_, ?_⟩
  · intro p hp
    constructor
    · intro opt
      obtain ⟨u, hu, decomp⟩ := (generate p).mp ⟨hp, opt⟩
      exact ⟨u, hu, mixture p ⟨hp, opt⟩ u decomp⟩
    rintro ⟨u, hu, alltests⟩
    have logs := alltests Real.log
    change information p (Endpoints.castW W) = ∑ s, u s * (L s).mean at logs
    simpa only [means, ← sum_mul, hu.2, one_mul] using logs
  · intro u hu
    let p := combine u (fun s => Endpoints.lift (a s))
    have hp : Optimal (Endpoints.castW W) p :=
      (generate p).mpr ⟨u, hu, fun _ => rfl⟩
    exact ⟨p, hp, mixture p hp u (fun _ => rfl)⟩
  intro positive s
  exact law_full W q (a s) rows qp (ha s).1 qs positive

/-- Sufficiency in the likelihood-law classification, expressed using the
actual likelihood statistic at capacity. Every mixture of the supplied laws
is attained, and every capacity-achieving input has one of those mixtures.
Reciprocal moment one gives a strictly positive rational channel. -/
theorem realize_likelihood_laws {A I : Type} [Fintype A] [Fintype I] [Nonempty A]
    (L : A → Law I) (C : ℝ) (means : ∀ a, (L a).mean = C) :
    ∃ (n : ℕ) (_hn : NeZero n) (w : A → Fin n → ℚ),
      (∀ x, Prob (Law.channel w x)) ∧ capacity (Law.channel w) = C ∧
      (∀ p : A × Fin n → ℝ, Prob p → (information p (Law.channel w) = C ↔
        ∃ u : A → ℝ, Prob u ∧ ∀ g : ℝ → ℝ,
          statistic (Law.channel w) p g =
            ∑ a, u a * ∑ i, ((L a).p i : ℝ) * g ((L a).r i : ℝ))) ∧
      (∀ u : A → ℝ, Prob u → ∃ p : A × Fin n → ℝ,
        Optimal (Law.channel w) p ∧ ∀ g : ℝ → ℝ,
          statistic (Law.channel w) p g =
            ∑ a, u a * ∑ i, ((L a).p i : ℝ) * g ((L a).r i : ℝ)) ∧
      ((∀ a, ∑ i, (L a).p i / (L a).r i = 1) →
        ∀ x y, 0 < Law.channel w x y) := by
  obtain ⟨n, hn, w, carry, cap, centered, mixtures⟩ := Law.realization L means
  let : NeZero n := hn
  have rows : ∀ x, Prob (Law.channel w x) := by
    intro x
    refine ⟨fun y => (carry x.1).prob.1 (y + x.2), ?_⟩
    exact (Fintype.sum_equiv (Equiv.addRight x.2) _ (fun j => (w x.1 j : ℝ))
      (fun _ => rfl)).trans (carry x.1).prob.2
  have tests (p : A × Fin n → ℝ) (hp : Prob p)
      (opt : information p (Law.channel w) = C) (g : ℝ → ℝ) :
      statistic (Law.channel w) p g =
        ∑ a, Law.mixed p a * ∑ i, ((L a).p i : ℝ) * g ((L a).r i : ℝ) := by
    unfold statistic
    rw [(centered p hp).mp opt]
    simpa only [Law.uniform, one_div, div_inv_eq_mul, mul_comm (n : ℝ)] using
      Law.mixture carry p g
  refine ⟨n, hn, w, rows, cap, ?_, ?_, ?_⟩
  · intro p hp
    constructor
    · intro opt
      exact ⟨Law.mixed p, Law.mixed_prob hp, tests p hp opt⟩
    rintro ⟨u, hu, alltests⟩
    have logs := alltests Real.log
    change information p (Law.channel w) = ∑ a, u a * (L a).mean at logs
    simpa only [means, ← sum_mul, hu.2, one_mul] using logs
  · intro u hu
    obtain ⟨hp, opt, weights⟩ := mixtures u hu
    refine ⟨Law.prior n u, ⟨hp, opt.trans cap.symm⟩, ?_⟩
    intro g
    simpa only [weights] using tests (Law.prior n u) hp opt g
  intro full x y
  unfold Law.channel
  exact_mod_cast Prescribe.full_row (carry x.1) (full x.1) (y + x.2)

end
end Extensions.ChannelPolytope
