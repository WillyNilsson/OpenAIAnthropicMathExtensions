import Extensions.ObservationLabelOptimality
import Extensions.ObservationMomentSufficiency
import Extensions.ObservationCrossingMomentNecessity

/-!
# Actual four-frame thresholds and optimal complementary-label counts

For positive normalized complementary labels on a nontrivial full-rank coded
core, blindness through k is equivalent to moment cancellation when k >= 5.
The physical minimization problems use actual Haar-averaged source matrices;
neither moments nor a stable-range cardinality are part of their definitions.
Both physical minima have the same uniform cubic order. This optimality is
within this complementary-label construction, not among arbitrary quantum
states. The constructive threshold theorem continues to hold for k >= 3.
-/

open scoped Classical BigOperators
noncomputable section

namespace Extensions.ObservationPhysicalLabelOptimality

open ObservationCodedOperators ObservationFourLabConverse ObservationCodeExistence
open ObservationRealLabelConditions ObservationRealLabelQuantum ObservationLocalFrames
open ObservationLabelAdmissible ObservationLabelLowerBound ObservationLabelOptimality
open ObservationMomentNecessity ObservationMomentSufficiency
open ObservationCrossingMomentNecessity ObservationFourFrameReduction
open ObservationFourLabPolynomial

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-- Actual four-copy and five-copy crossing tests and higher opposing cycles recover
all required moments. The false-mass estimate is merely retained here. -/
theorem momentFamily_of_fourFrameBlindThrough [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    (p : L → ℝ) (c : L → Bool) {k : ℕ} {δ : ℝ} (hk : 5 ≤ k)
    (hp : ∀ l, 0 < p l) (htotal : ∑ l, p l = 1)
    (hfalse : falseMass p c ≤ δ) (hblind : FourFrameBlindThrough k H p c) :
    MomentFamily k δ p c := by
  obtain ⟨h2, h3⟩ := signedMoment_two_three_of_fourTwirl_eq H hrank p c hp htotal
    (hblind 4 (by omega)) (hblind 5 hk)
  refine ⟨hp, htotal, hfalse, ?_⟩
  intro m hm hmk
  by_cases hm2 : m = 2
  · subst m
    exact h2
  by_cases hm3 : m = 3
  · subst m
    exact h3
  exact signed_moment_eq_zero_of_fourTwirl_eq H hrank p c (by omega) (hblind m hmk)

/-- Both implications concern the literal persistent four-laboratory Haar
averages. Sufficiency derives the stable range from the label hypotheses. -/
theorem fourFrameBlindThrough_iff_moments [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    (p : L → ℝ) (c : L → Bool) {k : ℕ} {δ : ℝ} (hk : 5 ≤ k)
    (hδmax : δ ≤ 1 / 4) (hp : ∀ l, 0 < p l) (htotal : ∑ l, p l = 1)
    (hfalse : falseMass p c ≤ δ) :
    FourFrameBlindThrough k H p c ↔
      ∀ m : ℕ, 2 ≤ m → m ≤ k → signedMoment p c m = 0 := by
  constructor
  · intro hblind
    exact (momentFamily_of_fourFrameBlindThrough H hrank p c hk hp htotal hfalse
      hblind).moments
  · intro hmom
    exact fourFrameBlindThrough_of_momentFamily H p c hδmax ⟨hp, htotal, hfalse, hmom⟩

/-- Universal label lower bound from actual physical blindness. The k >= 5
regime is essential to the proved reverse bridge and is stated explicitly. -/
theorem physical_label_count_lower_bound [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    (p : L → ℝ) (c : L → Bool) {k : ℕ} {δ : ℝ} (hk : 5 ≤ k)
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4)
    (hp : ∀ l, 0 < p l) (htotal : ∑ l, p l = 1)
    (hfalse : falseMass p c ≤ δ) (hblind : FourFrameBlindThrough k H p c) :
    (k : ℝ)^3 / (2048 * δ^2) ≤ (Fintype.card L : ℝ) :=
  label_count_lower_bound (by omega) hδ hδmax
    (momentFamily_of_fourFrameBlindThrough H hrank p c hk hp htotal hfalse hblind)

/-- Feasibility in terms of actual averaged source matrices; there is no
moment or label-cardinality premise in this definition. -/
def PhysicalFeasibleCount (H : Matrix I J Bit) (k : ℕ) (δ : ℝ) (ℓ : ℕ) : Prop :=
  ∃ p : Fin ℓ → ℝ, ∃ c : Fin ℓ → Bool,
    (∀ l, 0 < p l) ∧ (∑ l, p l = 1) ∧ falseMass p c ≤ δ ∧
      FourFrameBlindThrough k H p c

/-- The first signal is the inequality of the actual four-frame averages
at k+1 copies, not a supplied nonzero label moment. -/
def ExactPhysicalFeasibleCount (H : Matrix I J Bit) (k : ℕ) (δ : ℝ) (ℓ : ℕ) : Prop :=
  ∃ p : Fin ℓ → ℝ, ∃ c : Fin ℓ → Bool,
    (∀ l, 0 < p l) ∧ (∑ l, p l = 1) ∧ falseMass p c ≤ δ ∧
      FourFrameBlindThrough k H p c ∧
      fourTwirl (M := Fin (k+1)) (realHighSource H p c) ≠
        fourTwirl (M := Fin (k+1)) (realLowSource H p c)

theorem physicalFeasibleCount_iff [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    {k ℓ : ℕ} {δ : ℝ} (hk : 5 ≤ k) (hδmax : δ ≤ 1 / 4) :
    PhysicalFeasibleCount H k δ ℓ ↔ FeasibleCount k δ ℓ := by
  constructor
  · rintro ⟨p, c, hp, htotal, hfalse, hblind⟩
    exact ⟨p, c, momentFamily_of_fourFrameBlindThrough H hrank p c hk hp htotal
      hfalse hblind⟩
  · rintro ⟨p, c, hfamily⟩
    exact ⟨p, c, hfamily.positive, hfamily.total, hfamily.falseMass_le,
      fourFrameBlindThrough_of_momentFamily H p c hδmax hfamily⟩

theorem exactPhysicalFeasibleCount_iff [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    {k ℓ : ℕ} {δ : ℝ} (hk : 5 ≤ k) (hδmax : δ ≤ 1 / 4) :
    ExactPhysicalFeasibleCount H k δ ℓ ↔ ExactFeasibleCount k δ ℓ := by
  constructor
  · rintro ⟨p, c, hp, htotal, hfalse, hblind, hsignal⟩
    have hfamily := momentFamily_of_fourFrameBlindThrough H hrank p c hk hp htotal
      hfalse hblind
    refine ⟨p, c, hfamily, ?_⟩
    intro hnext
    have hfamily' : MomentFamily (k+1) δ p c := by
      refine ⟨hp, htotal, hfalse, ?_⟩
      intro m hm hmk
      by_cases hmk' : m ≤ k
      · exact hfamily.moments m hm hmk'
      · have : m = k+1 := by omega
        simpa only [this] using hnext
    exact hsignal (fourFrameBlindThrough_of_momentFamily H p c hδmax hfamily' (k+1)
      (Nat.le_refl _))
  · rintro ⟨p, c, hfamily, hnext⟩
    exact ⟨p, c, hfamily.positive, hfamily.total, hfamily.falseMass_le,
      fourFrameBlindThrough_of_momentFamily H p c hδmax hfamily,
      real_sources_firstSignal H hrank p c (by omega) hnext⟩

/-- For each nontrivial full-rank coded core, the minimum number of labels
for actual blindness exists and satisfies both uniform cubic bounds. -/
theorem exists_physical_minimum_count_bounds [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    (k : ℕ) (δ : ℝ) (hk : 5 ≤ k) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) :
    ∃ ℓ : ℕ, PhysicalFeasibleCount H k δ ℓ ∧
      (∀ m : ℕ, PhysicalFeasibleCount H k δ m → ℓ ≤ m) ∧
      (k : ℝ)^3 / (2048 * δ^2) ≤ (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ 131072 * (k : ℝ)^3 / δ^2 := by
  obtain ⟨ℓ, hℓ, hmin, hlower, hupper⟩ :=
    exists_minimum_count_bounds k δ (by omega) hδ hδmax
  refine ⟨ℓ, (physicalFeasibleCount_iff H hrank hk hδmax).mpr hℓ, ?_, hlower, hupper⟩
  intro m hm
  exact hmin m ((physicalFeasibleCount_iff H hrank hk hδmax).mp hm)

/-- Requiring a first actual four-frame signal at k+1 copies leaves the
attained physical minimum within the same uniform cubic bounds. -/
theorem exists_exact_physical_minimum_count_bounds [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    (k : ℕ) (δ : ℝ) (hk : 5 ≤ k) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) :
    ∃ ℓ : ℕ, ExactPhysicalFeasibleCount H k δ ℓ ∧
      (∀ m : ℕ, ExactPhysicalFeasibleCount H k δ m → ℓ ≤ m) ∧
      (k : ℝ)^3 / (2048 * δ^2) ≤ (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ 131072 * (k : ℝ)^3 / δ^2 := by
  obtain ⟨ℓ, hℓ, hmin, hlower, hupper⟩ :=
    exists_exact_minimum_count_bounds k δ (by omega) hδ hδmax
  refine ⟨ℓ, (exactPhysicalFeasibleCount_iff H hrank hk hδmax).mpr hℓ,
    ?_, hlower, hupper⟩
  intro m hm
  exact hmin m ((exactPhysicalFeasibleCount_iff H hrank hk hδmax).mp hm)

/-- One internally selected pair of actual density matrices has the full
operational certificate, four-frame blindness through k, a four-frame
signal at k+1, and matching lower and upper label/helper-size orders.
Construction remains valid from k=3; the physical converse above uses k>=5. -/
theorem exists_fourLab_exact_threshold_with_matching_bounds (n k : ℕ)
    (hn : 1 ≤ n) (hk : 3 ≤ k) :
    ∃ ℓ : ℕ, ∃ H : Code n, ∃ p : Fin ℓ → ℝ, ∃ c : Fin ℓ → Bool,
      OptimizedFourLabCertificate n k H p c ∧
      FourFrameBlindThrough k H p c ∧
      fourTwirl (M := Fin (k+1)) (realHighSource H p c) ≠
        fourTwirl (M := Fin (k+1)) (realLowSource H p c) ∧
      (k : ℝ)^3 * ((2 : ℝ)^n)^4 / 2048 ≤ (ℓ : ℝ) ∧
      (k : ℝ)^3 * ((2 : ℝ)^n)^12 / 2048 ≤
        (Fintype.card (Fin ℓ × Helper (Fin (4 * n))) : ℝ) := by
  obtain ⟨ℓ, H, p, c, hc, hlower, hhelper⟩ :=
    exists_fourLab_with_matching_label_bounds n k hn hk
  refine ⟨ℓ, H, p, c, hc, ?_, ?_, hlower, hhelper⟩
  · intro m hm
    exact fourTwirl_eq_of_helperView_jointTwirl_eq _ _ (hc.blindThrough m hm)
  · convert hc.firstSignal using 1 <;> congr 1 <;> exact Subsingleton.elim _ _

#print axioms fourFrameBlindThrough_iff_moments
#print axioms exists_physical_minimum_count_bounds
#print axioms exists_exact_physical_minimum_count_bounds
#print axioms exists_fourLab_exact_threshold_with_matching_bounds

end Extensions.ObservationPhysicalLabelOptimality
