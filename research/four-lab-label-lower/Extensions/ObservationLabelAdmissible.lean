import Extensions.ObservationRealLabelExistence

/-!
# The label minimization problem, without a cardinality premise

The admissible class contains exactly positivity, normalization, small
negative mass and the moment cancellations. The next-moment condition is
optional and is recorded separately. No bound on label count is built into
either class.
-/

open scoped BigOperators

namespace Extensions.ObservationLabelAdmissible

open ObservationRealLabelConditions

variable {L K : Type} [Fintype L] [Fintype K]

/-- The unconstrained-size finite moment problem in theorem `labelsize`. -/
structure MomentFamily (k : ℕ) (δ : ℝ) (p : L → ℝ) (c : L → Bool) : Prop where
  positive : ∀ l, 0 < p l
  total : ∑ l, p l = 1
  falseMass_le : falseMass p c ≤ δ
  moments : ∀ j, 2 ≤ j → j ≤ k → signedMoment p c j = 0

theorem MomentFamily.reindex {k : ℕ} {δ : ℝ} {p : L → ℝ} {c : L → Bool}
    (h : MomentFamily k δ p c) (e : K ≃ L) :
    MomentFamily k δ (p ∘ e) (c ∘ e) := by
  refine ⟨fun l => h.positive (e l), ?_, ?_, ?_⟩
  · exact (Equiv.sum_comp e p).trans h.total
  · simpa only [Function.comp_def, falseMass_reindex] using h.falseMass_le
  · intro j hj hjk
    simpa only [Function.comp_def, signedMoment_reindex] using h.moments j hj hjk

omit [Fintype K] in
theorem momentFamily_of_labelConditions {k C : ℕ} {δ : ℝ} {p : L → ℝ}
    {c : L → Bool} (h : LabelConditions k δ C p c) : MomentFamily k δ p c :=
  ⟨h.positive, h.total, h.falseMass_le, h.moments⟩

/-- A standard enumeration of all admissible finite label families. -/
def FeasibleCount (k : ℕ) (δ : ℝ) (ℓ : ℕ) : Prop :=
  ∃ p : Fin ℓ → ℝ, ∃ c : Fin ℓ → Bool, MomentFamily k δ p c

/-- The same problem with the first nonzero next moment required. -/
def ExactFeasibleCount (k : ℕ) (δ : ℝ) (ℓ : ℕ) : Prop :=
  ∃ p : Fin ℓ → ℝ, ∃ c : Fin ℓ → Bool,
    MomentFamily k δ p c ∧ signedMoment p c (k + 1) ≠ 0

theorem ExactFeasibleCount.feasible {k ℓ : ℕ} {δ : ℝ}
    (h : ExactFeasibleCount k δ ℓ) : FeasibleCount k δ ℓ := by
  obtain ⟨p, c, hp, _⟩ := h
  exact ⟨p, c, hp⟩

theorem exists_exact_count_upper (k : ℕ) (δ : ℝ)
    (hk : 3 ≤ k) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) :
    ∃ ℓ : ℕ, ExactFeasibleCount k δ ℓ ∧
      (ℓ : ℝ) ≤ 131072 * (k : ℝ)^3 / δ^2 := by
  obtain ⟨ℓ, p, c, hp⟩ := ObservationRealLabelExistence.exists_fin_real_labels k δ hk hδ hδmax
  exact ⟨ℓ, ⟨p, c, momentFamily_of_labelConditions hp, hp.nextMoment⟩, by
    simpa only [Nat.cast_ofNat, Fintype.card_fin] using hp.cardUpper⟩

theorem exists_feasible_count (k : ℕ) (δ : ℝ)
    (hk : 3 ≤ k) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) :
    ∃ ℓ : ℕ, FeasibleCount k δ ℓ := by
  obtain ⟨ℓ, hℓ, _⟩ := exists_exact_count_upper k δ hk hδ hδmax
  exact ⟨ℓ, hℓ.feasible⟩

theorem exists_exact_feasible_count (k : ℕ) (δ : ℝ)
    (hk : 3 ≤ k) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) :
    ∃ ℓ : ℕ, ExactFeasibleCount k δ ℓ := by
  obtain ⟨ℓ, hℓ, _⟩ := exists_exact_count_upper k δ hk hδ hδmax
  exact ⟨ℓ, hℓ⟩

/-- The minimum over all finite label counts is attained. -/
theorem exists_minimum_count (k : ℕ) (δ : ℝ)
    (hk : 3 ≤ k) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) :
    ∃ ℓ : ℕ, FeasibleCount k δ ℓ ∧
      ∀ m : ℕ, FeasibleCount k δ m → ℓ ≤ m := by
  classical
  have hex := exists_feasible_count k δ hk hδ hδmax
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hm => Nat.find_min' hex hm⟩

/-- Requiring a nonzero next moment also gives an attained minimum. -/
theorem exists_exact_minimum_count (k : ℕ) (δ : ℝ)
    (hk : 3 ≤ k) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) :
    ∃ ℓ : ℕ, ExactFeasibleCount k δ ℓ ∧
      ∀ m : ℕ, ExactFeasibleCount k δ m → ℓ ≤ m := by
  classical
  have hex := exists_exact_feasible_count k δ hk hδ hδmax
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hm => Nat.find_min' hex hm⟩

end Extensions.ObservationLabelAdmissible
