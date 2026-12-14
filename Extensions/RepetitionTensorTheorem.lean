import Extensions.RepetitionDeFinetti
import Extensions.RepetitionFiniteAssembly
import Extensions.RepetitionTensorPower
import Extensions.RepetitionLimit
import Extensions.RepetitionVectorized
import Extensions.RepetitionBlockContraction
import Extensions.RepetitionMixed

/-!
# Exact tensor powers of the positive local Hilbert--Schmidt norm

This module assembles the actual common-subset density approximation, the
physical insertion Gram estimates, and the ordered-limit argument.  The
variational quantity is the supremum of literal positive normalized matrix
tests; no maximizing test is assumed to exist.
-/

noncomputable section
namespace Extensions.RepetitionTensorTheorem

open Matrix Finset RepetitionPolar RepetitionUniversal RepetitionTensorPower
open RepetitionDeFinetti RepetitionSelection RepetitionFiniteAssembly
open scoped Classical MatrixOrder ComplexOrder Kronecker

/-- Disjoint blocks inside the single subset selected for all laboratories. -/
def blockEmbedding {k blocks : ℕ} (b : Fin blocks) : Fin k ↪ Fin (k * blocks) :=
  (orderedSample (fun _ : Fin k => b)).toEmbedding

theorem blockEmbedding_disjoint {k blocks : ℕ} (b c : Fin blocks) (hbc : b ≠ c)
    (i j : Fin k) : blockEmbedding b i ≠ blockEmbedding c j := by
  intro h
  have hp : (i, b) = (j, c) := finProdFinEquiv.injective h
  exact hbc (congrArg Prod.snd hp)

theorem blockEmbedding_other {blocks : ℕ} (hb : 2 ≤ blocks) (b : Fin blocks) :
    ∃ c : Fin blocks, b ≠ c := by
  let z : Fin blocks := ⟨0, by omega⟩
  let o : Fin blocks := ⟨1, by omega⟩
  by_cases h : b = z
  · refine ⟨o, ?_⟩
    intro hbo
    have hv := congrArg Fin.val (h.symm.trans hbo)
    simp only [z, o] at hv
    omega
  · exact ⟨z, h⟩

section CrossCoordinates

open RepetitionBlockContraction RepetitionVectorized RepetitionMarginal

variable {I K H : Type}

/-- The first block and common remainder comprise the second block's complement. -/
def secondOmittedWords (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b) :
    ((K → H) × (Remainder e f hd → H)) ≃ (Omitted f → H) :=
  (Equiv.sumArrowEquivProdArrow K (Remainder e f hd) H).symm.trans
    ((complementSecondEquiv e f hd).arrowCongr (Equiv.refl H))

private theorem secondOmittedWords_inl (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (x : K → H) (z : Remainder e f hd → H) (k : K) :
    secondOmittedWords e f hd (x, z) (complementSecondEquiv e f hd (.inl k)) = x k := by
  change Sum.elim x z ((complementSecondEquiv e f hd).symm
    (complementSecondEquiv e f hd (.inl k))) = x k
  rw [Equiv.symm_apply_apply]
  rfl

private theorem secondOmittedWords_inr (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (x : K → H) (z : Remainder e f hd → H) (c : Remainder e f hd) :
    secondOmittedWords e f hd (x, z) (complementSecondEquiv e f hd (.inr c)) = z c := by
  change Sum.elim x z ((complementSecondEquiv e f hd).symm
    (complementSecondEquiv e f hd (.inr c))) = z c
  rw [Equiv.symm_apply_apply]
  rfl

theorem splitWords_secondOmitted (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (a b : K → H) (z : Remainder e f hd → H) :
    splitWords f (b, secondOmittedWords e f hd (a, z)) = mergeWords e f hd (a, b, z) := by
  funext i
  obtain ⟨u, rfl⟩ := (splitIndex f).surjective i
  cases u with
  | inl k => simp only [splitIndex_inl, splitWords_apply_selected, mergeWords_second]
  | inr i =>
    simp only [splitIndex_inr, splitWords_apply_omitted]
    obtain ⟨u, rfl⟩ := (complementSecondEquiv e f hd).surjective i
    cases u with
    | inl k =>
      rw [secondOmittedWords_inl]
      exact (mergeWords_first e f hd a b z k).symm
    | inr c =>
      rw [secondOmittedWords_inr]
      exact (mergeWords_remainder e f hd a b z c).symm

variable [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype H]

/-- The selected-test coefficient marginal is literally the retained-row and
retained-column partial trace of the original vectorized matrix. -/
theorem crossReduction_vectorDensity (e f : K ↪ I) (hd : ∀ a b, e a ≠ f b)
    (X : Matrix (I → H) (I → H) ℂ) :
    crossReduction e f (vectorDensity X) = marginal (crossView (selectedTest e f hd X)) := by
  ext x y
  rw [crossReduction_entry, marginal_partial_trace]
  let eEnv := Equiv.prodCongr
    (splitWords (H := H) (secondComplement e f hd)) (secondOmittedWords (H := H) e f hd)
  symm
  apply Fintype.sum_equiv eEnv
  rintro ⟨⟨b, u⟩, ⟨a, v⟩⟩
  change X (mergeWords e f hd (x.1, b, u)) (mergeWords e f hd (a, x.2, v)) *
      star (X (mergeWords e f hd (y.1, b, u)) (mergeWords e f hd (a, y.2, v))) =
    X (splitWords e (x.1, splitWords (secondComplement e f hd) (b, u)))
      (splitWords f (x.2, secondOmittedWords e f hd (a, v))) *
      star (X (splitWords e (y.1, splitWords (secondComplement e f hd) (b, u)))
        (splitWords f (y.2, secondOmittedWords e f hd (a, v))))
  rw [splitWords_secondOmitted, splitWords_secondOmitted]
  rfl

end CrossCoordinates

section Constants

variable {L : Type} [Fintype L] (H : L → Type) [∀ l, Fintype (H l)]

/-- The literal Hilbert--Schmidt square of each covariance inverse square root. -/
def covarianceError (k : ℕ) (l : L) : ℝ :=
  hsSq (RepetitionCovariance.inverseSqrt (covariance (Fin k) (H l)))

/-- The finite diagonal Gram cost, including the actual purification dimension. -/
def diagonalCost (k : ℕ) : ℝ :=
  (Fintype.card (Fin k → ∀ l, H l) : ℝ) *
    ∏ l, Real.sqrt (covarianceError H k l)

omit [Fintype L] in
theorem covarianceError_nonneg (k : ℕ) (l : L) : 0 ≤ covarianceError H k l :=
  hsSq_nonneg _

theorem diagonalCost_nonneg (k : ℕ) : 0 ≤ diagonalCost H k :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _))

end Constants

section Supremum

variable {L : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)]

/-- The finite Gram coefficient before its two ordered limits are taken. -/
def finiteGramFactor (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (k blocks : ℕ) (η : ℝ) : ℝ :=
  (positiveLocalNorm Ω ^ k * ∏ l, Real.sqrt (covarianceCost (Fin k) (H l))) *
    ((1 - (blocks : ℝ)⁻¹) *
      (∏ l, Real.sqrt ((covarianceCost (Fin k) (H l)) ^ 2 +
        η * covarianceError H k l)) + (blocks : ℝ)⁻¹ * diagonalCost H k)

theorem finiteGramFactor_nonneg (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (k blocks : ℕ) (hb : 1 ≤ blocks) (η : ℝ) :
    0 ≤ finiteGramFactor Ω k blocks η := by
  have hbr : (1 : ℝ) ≤ blocks := by exact_mod_cast hb
  have hi : (blocks : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hbr
  exact mul_nonneg
    (mul_nonneg (pow_nonneg (positiveLocalNorm_nonneg Ω) _)
      (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)))
    (add_nonneg
      (mul_nonneg (sub_nonneg.mpr hi)
        (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)))
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (diagonalCost_nonneg H k)))

/-- Bound the actual supremum by bounding every positive normalized local test. -/
theorem powerNorm_le_of_tests
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (htest : ∀ X : ∀ l, Matrix (Fin n → H l) (Fin n → H l) ℂ,
      (∀ l, 0 ≤ X l) → (∀ l, hsSq (X l) = 1) →
      Third.rt (RepetitionPrefactor.copies (K := Fin n) Ω * productMatrix X) ≤ B) :
    powerNorm Ω n ≤ B := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro r (rfl | ⟨X, hX, hunit, rfl⟩)
  · exact hB
  · exact htest X hX hunit

end Supremum

private theorem local_nonempty_of_nonzero {L : Type} {H : L → Type}
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hne : Ω ≠ 0) :
    ∀ l, Nonempty (H l) := by
  intro l
  by_contra hn
  apply hne
  ext x y
  exact (hn ⟨x l⟩).elim

section ActualTests

variable {L : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, Nonempty (H l)]

omit [DecidableEq L] in
/-- A threshold uniform over all local Hilbert--Schmidt unit tests selects
one common paired-site subset and actual finite density ensembles. -/
theorem uniform_vectorDensity_selection (k blocks : ℕ) (hk : 0 < k) (hb : 2 ≤ blocks)
    (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ X : ∀ l, Matrix (Fin n → H l) (Fin n → H l) ℂ,
        (∀ l, hsSq (X l) = 1) →
        ∃ s : Fin (k * blocks) ↪o Fin n, ∃ E : ∀ l, DensityEnsemble (H l × H l),
          ∀ l, RepetitionMarginal.traceNorm
            (coordinateMarginal s.toEmbedding (RepetitionVectorized.vectorDensity (X l)) -
              (E l).tensorMixture (k * blocks)) ≤ η := by
  have hr : 2 ≤ k * blocks := by nlinarith
  obtain ⟨N, hN⟩ := uniform_common_tensorPower_mixture (fun l => H l × H l)
    (k * blocks) hr η hη
  refine ⟨N, ?_⟩
  intro n hn X hunit
  exact hN n hn (fun l => RepetitionVectorized.vectorDensity (X l))
    (fun l => RepetitionVectorized.vectorDensity_density (X l) (hunit l))

private theorem test_bound_of_selected_gram
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω)
    (n k blocks : ℕ) (hb : 2 ≤ blocks) (η : ℝ)
    (e : Fin blocks → Fin k ↪ Fin n)
    (X : ∀ l, Matrix (Fin n → H l) (Fin n → H l) ℂ) (hX : ∀ l, 0 ≤ X l)
    (hd : ∀ s, physicalGram (e s) (e s) (CFC.sqrt Ω) X ≤
      diagonalCost H k * powerNorm Ω (n - k))
    (ho : ∀ s t, s ≠ t → physicalGram (e s) (e t) (CFC.sqrt Ω) X ≤
      powerNorm Ω (n - k) *
        ∏ l, Real.sqrt ((covarianceCost (Fin k) (H l)) ^ 2 +
          η * covarianceError H k l)) :
    Third.rt (RepetitionPrefactor.copies (K := Fin n) Ω * productMatrix X) ≤
      finiteGramFactor Ω k blocks η * powerNorm Ω (n - k) := by
  let : NeZero blocks := ⟨by omega⟩
  have hsqrt : CFC.sqrt Ω * (CFC.sqrt Ω)ᴴ = Ω := by
    rw [(CFC.sqrt_nonneg Ω).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Ω hΩ
  have hh := physical_insertion_bound e (CFC.sqrt Ω) X hX
    (diagonalCost H k * powerNorm Ω (n - k))
    (powerNorm Ω (n - k) *
      ∏ l, Real.sqrt ((covarianceCost (Fin k) (H l)) ^ 2 +
        η * covarianceError H k l))
    (mul_nonneg (diagonalCost_nonneg H k) (powerNorm_nonneg Ω _))
    (mul_nonneg (powerNorm_nonneg Ω _)
      (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _))) hd ho
  rw [hsqrt] at hh
  simp only [Fintype.card_fin] at hh
  calc
    _ ≤ _ := hh
    _ = _ := by unfold finiteGramFactor; ring

open RepetitionVectorized RepetitionBlockContraction RepetitionMarginal
open ObservationTensorInvariant

set_option maxHeartbeats 600000 in
/-- The manuscript's fully finite bound for the actual norm sequence.
Its threshold is uniform over all normalized tests, and every Gram entry
is controlled using the selected marginal of the test that defines it. -/
theorem eventual_powerNorm_bound
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω)
    (k blocks : ℕ) (hk : 0 < k) (hb : 2 ≤ blocks) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      powerNorm Ω n ≤ finiteGramFactor Ω k blocks η * powerNorm Ω (n - k) := by
  obtain ⟨N, hN⟩ := uniform_vectorDensity_selection (H := H) k blocks hk hb η hη
  refine ⟨N, ?_⟩
  intro n hn
  apply powerNorm_le_of_tests Ω n _
    (mul_nonneg (finiteGramFactor_nonneg Ω k blocks (by omega) η) (powerNorm_nonneg Ω _))
  intro X hX hunit
  obtain ⟨s, E, hE⟩ := hN n hn X hunit
  let e (b : Fin blocks) : Fin k ↪ Fin n := (blockEmbedding b).trans s.toEmbedding
  have hdisjoint (b c : Fin blocks) (hbc : b ≠ c) (i j : Fin k) : e b i ≠ e c j := by
    intro he
    exact blockEmbedding_disjoint b c hbc i j (s.injective he)
  let A (l : L) (z : Fin ((E l).size)) : Matrix (Fin k → H l) (Fin k → H l) ℂ :=
    tensorPower (I := Fin k) (rowMarginal ((E l).state z))
  let B (l : L) (z : Fin ((E l).size)) : Matrix (Fin k → H l) (Fin k → H l) ℂ :=
    tensorPower (I := Fin k) (colMarginal ((E l).state z))
  have hrow (l : L) (z : Fin ((E l).size)) :=
    rowMarginal_density ((E l).state z) ((E l).state_density z)
  have hcol (l : L) (z : Fin ((E l).size)) :=
    colMarginal_density ((E l).state z) ((E l).state_density z)
  have hA (l : L) (z : Fin ((E l).size)) : 0 ≤ A l z := by
    change 0 ≤ productMatrix (fun _ : Fin k => rowMarginal ((E l).state z))
    exact productMatrix_nonneg _ (fun _ => (hrow l z).1)
  have hB (l : L) (z : Fin ((E l).size)) : 0 ≤ B l z := by
    change 0 ≤ productMatrix (fun _ : Fin k => colMarginal ((E l).state z))
    exact productMatrix_nonneg _ (fun _ => (hcol l z).1)
  have hAD (l : L) (z : Fin ((E l).size)) :
      A l z ≤ covarianceCost (Fin k) (H l) • covariance (Fin k) (H l) :=
    covariance_domination (Fin k) (H l) _ (hrow l z).1 (hrow l z).2
  have hBD (l : L) (z : Fin ((E l).size)) :
      B l z ≤ covarianceCost (Fin k) (H l) • covariance (Fin k) (H l) :=
    covariance_domination (Fin k) (H l) _ (hcol l z).1 (hcol l z).2
  have hsqrt : CFC.sqrt Ω * (CFC.sqrt Ω)ᴴ = Ω := by
    rw [(CFC.sqrt_nonneg Ω).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Ω hΩ
  apply test_bound_of_selected_gram Ω hΩ n k blocks hb η e X hX
  · intro b
    obtain ⟨c, hbc⟩ := blockEmbedding_other hb b
    have hh := physicalGram_diagonal_bound (e b) (e c) (hdisjoint b c hbc)
      (CFC.sqrt Ω) X hunit
    simpa only [hsqrt, Fintype.card_fin, diagonalCost, Fintype.card_pi, covarianceError,
      mul_assoc, mul_left_comm, mul_comm] using hh
  · intro b c hbc
    have herr (l : L) : traceNorm
        (marginal (crossView (selectedTest (e b) (e c) (hdisjoint b c hbc) (X l))) -
          ∑ z, (E l).weight z • (A l z ⊗ₖ B l z)) ≤ η := by
      rw [← crossReduction_vectorDensity (e b) (e c) (hdisjoint b c hbc) (X l)]
      exact vectorDensity_cross_mixture_of_selection s.toEmbedding
        (blockEmbedding b) (blockEmbedding c) (blockEmbedding_disjoint b c hbc)
        (X l) (E l).weight (E l).weight_nonneg (E l).state
        (fun z => ((E l).state_density z).1) (fun z => ((E l).state_density z).2)
        η (hE l)
    have hh := physicalGram_offDiagonal_bound (e b) (e c) (hdisjoint b c hbc)
      (CFC.sqrt Ω) X (fun l => (E l).weight) (fun l => (E l).weight_nonneg)
      (fun l => (E l).weight_sum) A B hA hB η hAD hBD herr
    simpa only [hsqrt, Fintype.card_fin, covarianceError] using hh

end ActualTests

section ExactPowers

variable {L : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)]

/-- Exact identical powers of the actual positive local Hilbert--Schmidt norm.
The zero operator and empty local alphabets are included.  Every nonzero
case follows from the uniform finite estimate and the ordered limits. -/
theorem powerNorm_eq_pow (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hΩ : 0 ≤ Ω) (n : ℕ) : powerNorm Ω n = positiveLocalNorm Ω ^ n := by
  by_cases hz : Ω = 0
  · subst Ω
    rw [powerNorm_zero_operator, positiveLocalNorm_zero]
  · let : ∀ l, Nonempty (H l) := local_nonempty_of_nonzero Ω hz
    have hexact := RepetitionLimit.exact_powers_of_finite_gram H (powerNorm Ω)
      (powerNorm_zero Ω) (powerNorm_pos Ω hΩ hz)
      (powerNorm_supermultiplicative Ω hΩ) (covarianceError H) (diagonalCost H) (by
        intro k hk blocks hb η hη
        obtain ⟨N, hN⟩ := eventual_powerNorm_bound Ω hΩ k blocks hk hb η hη
        refine ⟨N, ?_⟩
        intro m hm
        simpa only [finiteGramFactor, powerNorm_one] using hN m hm)
    simpa only [powerNorm_one] using hexact n

/-- Exact powers for any finite copy-index type, in literal regrouped coordinates. -/
theorem positiveLocalNorm_copies {K : Type} [Fintype K] [DecidableEq K]
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω) :
    positiveLocalNorm (RepetitionPrefactor.copies (K := K) Ω) =
      positiveLocalNorm Ω ^ Fintype.card K :=
  (copies_norm_eq_powerNorm Ω).trans (powerNorm_eq_pow Ω hΩ _)

/-- The identical-power theorem also holds for arbitrary complex local tests. -/
theorem complexLocalNorm_copies {K : Type} [Fintype K] [DecidableEq K]
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω) :
    complexLocalNorm (RepetitionPrefactor.copies (K := K) Ω) =
      complexLocalNorm Ω ^ Fintype.card K := by
  rw [← positiveLocalNorm_eq_complexLocalNorm _ (RepetitionPrefactor.copies_nonneg Ω hΩ),
    ← positiveLocalNorm_eq_complexLocalNorm Ω hΩ]
  exact positiveLocalNorm_copies Ω hΩ

variable {G : L → Type} [∀ l, Fintype (G l)]

/-- The general positive-operator tensor theorem, with different local
dimensions allowed and with the tensor product explicitly regrouped by laboratory. -/
theorem positiveLocalNorm_localTensor
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Ψ : Matrix (∀ l, G l) (∀ l, G l) ℂ) (hΩ : 0 ≤ Ω) (hΨ : 0 ≤ Ψ) :
    positiveLocalNorm (localTensor Ω Ψ) = positiveLocalNorm Ω * positiveLocalNorm Ψ := by
  apply RepetitionMixed.mixed_of_identical_squares Ω Ψ hΩ hΨ
  · rw [← RepetitionMixed.powerNorm_two]
    exact powerNorm_eq_pow Ω hΩ 2
  · rw [← RepetitionMixed.powerNorm_two]
    exact powerNorm_eq_pow Ψ hΨ 2

/-- Full multiplicativity for the actual complex injective Hilbert norm.
Positivity is imposed only on the two global operator tensors. -/
theorem complexLocalNorm_localTensor
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Ψ : Matrix (∀ l, G l) (∀ l, G l) ℂ) (hΩ : 0 ≤ Ω) (hΨ : 0 ≤ Ψ) :
    complexLocalNorm (localTensor Ω Ψ) = complexLocalNorm Ω * complexLocalNorm Ψ := by
  rw [← positiveLocalNorm_eq_complexLocalNorm _ (localTensor_nonneg Ω Ψ hΩ hΨ),
    ← positiveLocalNorm_eq_complexLocalNorm Ω hΩ,
    ← positiveLocalNorm_eq_complexLocalNorm Ψ hΨ]
  exact positiveLocalNorm_localTensor Ω Ψ hΩ hΨ

end ExactPowers

#print axioms crossReduction_vectorDensity
#print axioms eventual_powerNorm_bound
#print axioms powerNorm_eq_pow
#print axioms positiveLocalNorm_copies
#print axioms positiveLocalNorm_localTensor
#print axioms complexLocalNorm_localTensor

end Extensions.RepetitionTensorTheorem
