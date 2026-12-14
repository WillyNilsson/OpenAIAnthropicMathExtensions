import Extensions.RepetitionTraceNorm
import Extensions.RepetitionClassical
import Extensions.RepetitionQuantumMixture
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform finite-mixture selection without symmetry

The selected states, finite ensemble, and coordinate embeddings in this module
are actual finite objects. Quantitative parameters are chosen before the input
states and uniformly across the finite family of laboratories.
-/

noncomputable section

namespace Extensions.RepetitionDeFinetti

open Matrix Finset Filter
open RepetitionStateSpace RepetitionSelection RepetitionMarginal RepetitionTraceNorm
open RepetitionQuantumMixture RepetitionTomography
open scoped Classical MatrixOrder ComplexOrder Topology

/-- A finite ensemble of actual normalized density matrices. -/
structure DensityEnsemble (H : Type) [Fintype H] where
  size : ℕ
  weight : Fin size → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : ∑ i, weight i = 1
  state : Fin size → Matrix H H ℂ
  state_density : ∀ i, state i ∈ densitySet H

/-- The literal mixture of identical one-site density powers. -/
def DensityEnsemble.tensorMixture {H : Type} [Fintype H]
    (E : DensityEnsemble H) (r : ℕ) : Matrix (Fin r → H) (Fin r → H) ℂ :=
  ∑ i, E.weight i • ObservationTensorInvariant.tensorPower (I := Fin r) (E.state i)

/-- Reindex any finite physical ensemble by an explicit `Fin` alphabet. -/
def DensityEnsemble.ofFintype {H Z : Type} [Fintype H] [Fintype Z]
    (p : Z → ℝ) (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (σ : Z → Matrix H H ℂ) (hσ : ∀ z, σ z ∈ densitySet H) : DensityEnsemble H where
  size := Fintype.card Z
  weight i := p ((Fintype.equivFin Z).symm i)
  weight_nonneg i := hp ((Fintype.equivFin Z).symm i)
  weight_sum := (Fintype.sum_equiv (Fintype.equivFin Z).symm _ _ (fun _ => rfl)).trans hsum
  state i := σ ((Fintype.equivFin Z).symm i)
  state_density i := hσ ((Fintype.equivFin Z).symm i)

theorem DensityEnsemble.ofFintype_tensorMixture {H Z : Type} [Fintype H] [Fintype Z]
    (p : Z → ℝ) (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (σ : Z → Matrix H H ℂ) (hσ : ∀ z, σ z ∈ densitySet H) (r : ℕ) :
    (DensityEnsemble.ofFintype p hp hsum σ hσ).tensorMixture r =
      ∑ z, p z • ObservationTensorInvariant.tensorPower (I := Fin r) (σ z) :=
  Fintype.sum_equiv (Fintype.equivFin Z).symm _ _ (fun _ => rfl)

theorem DensityEnsemble.tensorMixture_density {H : Type} [Fintype H]
    (E : DensityEnsemble H) (r : ℕ) : E.tensorMixture r ∈ densitySet (Fin r → H) := by
  have hpos (z : Fin E.size) :
      0 ≤ ObservationTensorInvariant.tensorPower (I := Fin r) (E.state z) := by
    change 0 ≤ RepetitionPolar.productMatrix (fun _ : Fin r => E.state z)
    exact RepetitionPolar.productMatrix_nonneg _ (fun _ => (E.state_density z).1)
  have htrace (z : Fin E.size) :
      (ObservationTensorInvariant.tensorPower (I := Fin r) (E.state z)).trace = 1 := by
    change (RepetitionPolar.productMatrix (fun _ : Fin r => E.state z)).trace = 1
    rw [RepetitionPolar.productMatrix_trace]
    simp only [(E.state_density z).2, Finset.prod_const_one]
  constructor
  · exact Finset.sum_nonneg (fun z _ => ((hpos z).posSemidef.smul
      (E.weight_nonneg z)).nonneg)
  · simp only [tensorMixture, Matrix.trace_sum, Matrix.trace_smul, htrace,
      Complex.real_smul, mul_one, ← Complex.ofReal_sum, E.weight_sum, Complex.ofReal_one]

/-- A single block length and positive tolerance make every member of a
finite family of empirical reconstruction error expressions arbitrarily small. -/
theorem exists_uniform_parameters {L : Type} [Fintype L]
    (C Q : L → ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ l, δ + C l * Real.sqrt (Q l * (2 / (ℓ : ℝ) + 4 * δ)) < η := by
  have he (l : L) : ∀ᶠ m : ℕ in atTop,
      1 / (m + 1 : ℝ) + C l *
        Real.sqrt (Q l * (2 / (m + 1 : ℝ) + 4 * (1 / (m + 1 : ℝ)))) < η := by
    have hc : Continuous (fun t : ℝ => t + C l * Real.sqrt (Q l * (2 * t + 4 * t))) := by
      fun_prop
    have ht := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hz : Tendsto (fun m : ℕ => 1 / (m + 1 : ℝ) + C l *
        Real.sqrt (Q l * (2 / (m + 1 : ℝ) + 4 * (1 / (m + 1 : ℝ)))))
        atTop (𝓝 0) := by
      simpa only [zero_mul, mul_zero, add_zero, Real.sqrt_zero,
        div_eq_mul_inv, one_mul, Function.comp_def] using ht
    exact hz.eventually_lt_const hη
  have hall : ∀ᶠ m : ℕ in atTop, ∀ l, 1 / (m + 1 : ℝ) + C l *
      Real.sqrt (Q l * (2 / (m + 1 : ℝ) + 4 * (1 / (m + 1 : ℝ)))) < η :=
    Filter.eventually_all.mpr he
  obtain ⟨m, hm, hallm⟩ := ((eventually_ge_atTop 1).and hall).exists
  refine ⟨m + 1, by omega, 1 / (m + 1 : ℝ), by positivity, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hallm

/-- Pick one site from each successive block, retaining block order. -/
def orderedSample {r ℓ : ℕ} (t : Fin r → Fin ℓ) : Fin r ↪o Fin (r * ℓ) :=
  OrderEmbedding.ofStrictMono
    (fun j => finProdFinEquiv (j, t j)) (by
      intro i j hij
      change (t i).1 + ℓ * i.1 < (t j).1 + ℓ * j.1
      have hti := (t i).2
      have hij' : i.1 + 1 ≤ j.1 := hij
      have hmul := Nat.mul_le_mul_left ℓ hij'
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega)

/-- The selected `rℓ` coordinates viewed as successive blocks. -/
def blockState {H : Type} [Fintype H] {r ℓ : ℕ}
    (ρ : Matrix (Fin (r * ℓ) → H) (Fin (r * ℓ) → H) ℂ) :
    Matrix (Fin r × Fin ℓ → H) (Fin r × Fin ℓ → H) ℂ :=
  coordinateMarginal (finProdFinEquiv : Fin r × Fin ℓ ≃ Fin (r * ℓ)).toEmbedding ρ

theorem blockState_density {H : Type} [Fintype H] {r ℓ : ℕ}
    (ρ : Matrix (Fin (r * ℓ) → H) (Fin (r * ℓ) → H) ℂ)
    (hρ : ρ ∈ densitySet (Fin (r * ℓ) → H)) :
    blockState ρ ∈ densitySet (Fin r × Fin ℓ → H) :=
  coordinateMarginal_density _ ρ hρ

theorem blockState_sample {H : Type} [Fintype H] {r ℓ : ℕ}
    (ρ : Matrix (Fin (r * ℓ) → H) (Fin (r * ℓ) → H) ℂ) (t : Fin r → Fin ℓ) :
    coordinateMarginal (sampleEmbedding t) (blockState ρ) = orderedMarginal (orderedSample t) ρ := by
  rw [blockState, coordinateMarginal_comp]
  rfl

theorem blockState_orderedMarginal {H : Type} [Fintype H] {r ℓ k : ℕ}
    (ρ : Matrix (Fin (r * ℓ) → H) (Fin (r * ℓ) → H) ℂ)
    (f : Fin k ↪o Fin (r * ℓ)) :
    coordinateMarginal
      (f.toEmbedding.trans (finProdFinEquiv : Fin r × Fin ℓ ≃ Fin (r * ℓ)).symm.toEmbedding)
      (blockState ρ) = orderedMarginal f ρ := by
  rw [blockState, coordinateMarginal_comp]
  change coordinateMarginal _ ρ = coordinateMarginal f.toEmbedding ρ
  congr 1
  ext i
  exact congrArg Fin.val
    ((finProdFinEquiv : Fin r × Fin ℓ ≃ Fin (r * ℓ)).apply_symm_apply (f i))

theorem blockState_sampledAverage {H : Type} [Fintype H] [DecidableEq H] {r ℓ : ℕ}
    (ρ : Matrix (Fin (r * ℓ) → H) (Fin (r * ℓ) → H) ℂ) :
    sampledAverage (blockState ρ) = ∑ t : Fin r → Fin ℓ,
      (Fintype.card (Fin r → Fin ℓ) : ℝ)⁻¹ • orderedMarginal (orderedSample t) ρ := by
  simp only [sampledAverage, blockState_sample]

/-- Ordered marginal homogeneity controls distance to the actual uniformly
sampled one-site-per-block average with constant one. -/
theorem ordered_to_sampledAverage_le {H : Type} [Fintype H] [DecidableEq H]
    {r ℓ : ℕ} [NeZero ℓ]
    (ρ : Matrix (Fin (r * ℓ) → H) (Fin (r * ℓ) → H) ℂ)
    (hρ : ρ ∈ densitySet (Fin (r * ℓ) → H)) (δ : ℝ)
    (hom : ∀ f g : Fin r ↪o Fin (r * ℓ),
      traceNorm (orderedMarginal f ρ - orderedMarginal g ρ) ≤ δ)
    (t₀ : Fin r → Fin ℓ) :
    traceNorm (orderedMarginal (orderedSample t₀) ρ - sampledAverage (blockState ρ)) ≤ δ := by
  rw [blockState_sampledAverage]
  have hsum : ∑ _t : Fin r → Fin ℓ, (Fintype.card (Fin r → Fin ℓ) : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  apply traceNorm_sub_mixture_le_of_uniform
    (fun _t : Fin r → Fin ℓ => (Fintype.card (Fin r → Fin ℓ) : ℝ)⁻¹)
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hsum
    (orderedMarginal (orderedSample t₀) ρ)
    (fun t => orderedMarginal (orderedSample t) ρ)
    (orderedMarginal_density _ ρ hρ).1.posSemidef.isHermitian
    (fun t => (orderedMarginal_density _ ρ hρ).1.posSemidef.isHermitian) δ
  intro t
  exact hom _ _

/-- An increasing two-coordinate list with prescribed distinct endpoints. -/
def orderedPair {M : ℕ} (a b : Fin M) (hab : a < b) : Fin 2 ↪o Fin M :=
  OrderEmbedding.ofStrictMono (Fin.cases a (fun _ => b)) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    change a < b
    exact hab)

@[simp]
theorem orderedPair_zero {M : ℕ} (a b : Fin M) (hab : a < b) :
    orderedPair a b hab 0 = a := rfl

@[simp]
theorem orderedPair_one {M : ℕ} (a b : Fin M) (hab : a < b) :
    orderedPair a b hab 1 = b := rfl

/-- Increasing-order pair homogeneity controls all distinct-pair equal-outcome
probabilities. Reversing a pair uses only symmetry of the equality event. -/
theorem agreement_homogeneity_of_ordered_pairs
    {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]
    {r ℓ : ℕ} [NeZero ℓ] (hr : 2 ≤ r)
    (ρ : Matrix (Fin (r * ℓ) → H) (Fin (r * ℓ) → H) ℂ)
    (hρ : ρ ∈ densitySet (Fin (r * ℓ) → H)) (δ : ℝ)
    (hom : ∀ f g : Fin 2 ↪o Fin (r * ℓ),
      traceNorm (orderedMarginal f ρ - orderedMarginal g ρ) ≤ δ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s t : Fin r × Fin ℓ, s ≠ t →
      |RepetitionClassical.agreement (tensorProbabilities (blockState ρ)) id s t - c| ≤ δ := by
  let flat := (finProdFinEquiv : Fin r × Fin ℓ ≃ Fin (r * ℓ))
  have hM : 2 ≤ r * ℓ := hr.trans (Nat.le_mul_of_pos_right r (Nat.pos_of_ne_zero (NeZero.ne ℓ)))
  let ref : Fin 2 ↪o Fin (r * ℓ) := Fin.castLEOrderEmb hM
  let c := Third.rt (equalOutcomeEffect * orderedMarginal ref ρ)
  have hc : 0 ≤ c := by
    have h := Third.tr_mono (equalOutcomeEffect_nonneg (H := H))
      (orderedMarginal_density ref ρ hρ).1
    simpa only [c, Third.rt, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re] using h
  have hordered (s t : Fin r × Fin ℓ) (hst : flat s < flat t) :
      |RepetitionClassical.agreement (tensorProbabilities (blockState ρ)) id s t - c| ≤ δ := by
    let f := orderedPair (flat s) (flat t) hst
    let e := f.toEmbedding.trans flat.symm.toEmbedding
    have he₀ : e 0 = s := by
      change flat.symm (f 0) = s
      rw [orderedPair_zero, Equiv.symm_apply_apply]
    have he₁ : e 1 = t := by
      change flat.symm (f 1) = t
      rw [orderedPair_one, Equiv.symm_apply_apply]
    have hpair := agreement_pair_eq e (blockState ρ)
    rw [he₀, he₁, blockState_orderedMarginal] at hpair
    rw [hpair]
    exact (equalOutcomeEffect_error _ _
      (orderedMarginal_density f ρ hρ).1.posSemidef.isHermitian
      (orderedMarginal_density ref ρ hρ).1.posSemidef.isHermitian).trans (hom f ref)
  refine ⟨c, hc, ?_⟩
  intro s t hst
  rcases lt_trichotomy (flat s) (flat t) with hlt | heq | hgt
  · exact hordered s t hlt
  · exact (hst (flat.injective heq)).elim
  · rw [RepetitionClassical.agreement_symm _ _ s t]
    exact hordered t s hgt

/-- Actual ordered marginal approximation after the actual Born agreement
estimate has been supplied. The ensemble is constructed from quantum
conditional states; no realization of a classical vector is assumed. -/
theorem ordered_mixture_of_agreement {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]
    {r ℓ : ℕ} [NeZero ℓ] (hr : 2 ≤ r)
    (ρ : Matrix (Fin (r * ℓ) → H) (Fin (r * ℓ) → H) ℂ)
    (hρ : ρ ∈ densitySet (Fin (r * ℓ) → H))
    (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hom : ∀ s t : Fin r × Fin ℓ, s ≠ t →
      |RepetitionClassical.agreement (tensorProbabilities (blockState ρ)) id s t - c| ≤ δ)
    (homr : ∀ f g : Fin r ↪o Fin (r * ℓ),
      traceNorm (orderedMarginal f ρ - orderedMarginal g ρ) ≤ δ)
    (t₀ : Fin r → Fin ℓ) :
    ∃ E : DensityEnsemble H,
      traceNorm (orderedMarginal (orderedSample t₀) ρ - E.tensorMixture r) ≤
        δ + tensorTomographyConstant (Fin r) H *
          (2 * (r : ℝ) * Real.sqrt
            ((Fintype.card (Outcome H) : ℝ) * (2 / (ℓ : ℝ) + 4 * δ))) := by
  let j₁ : Fin r := ⟨0, by omega⟩
  let j₂ : Fin r := ⟨1, by omega⟩
  have hne : j₁ ≠ j₂ := by
    intro he
    have hv := congrArg Fin.val he
    change 0 = 1 at hv
    omega
  let B := blockState ρ
  have hB := blockState_density ρ hρ
  let p := blockWeights B j₁
  let σ := blockConditionalState B j₁ j₂ hne
  have hp := blockWeights_isProb B hB.1 hB.2 j₁
  have hσ (z : Fin ℓ → Outcome H) : σ z ∈ densitySet H :=
    ⟨blockConditionalState_nonneg B hB.1 j₁ j₂ hne z,
      blockConditionalState_trace B hB.1 j₁ j₂ hne z⟩
  let E := DensityEnsemble.ofFintype p hp.1 hp.2 σ hσ
  have hE : E.tensorMixture r = densityPowerMixture (I := Fin r) p σ := by
    dsimp only [E]
    rw [DensityEnsemble.ofFintype_tensorMixture]
    rfl
  have hblock := block_mixture_approximation B hB.1 hB.2 j₁ j₂ hne c δ hc hδ hom
  have herr : traceNorm (sampledAverage B - E.tensorMixture r) ≤
      tensorTomographyConstant (Fin r) H *
        (2 * (r : ℝ) * Real.sqrt
          ((Fintype.card (Outcome H) : ℝ) * (2 / (ℓ : ℝ) + 4 * δ))) := by
    rw [hE]
    simpa only [Fintype.card_fin] using hblock
  refine ⟨E, ?_⟩
  apply (traceNorm_sub_le_trans _ (sampledAverage B) _
    (orderedMarginal_density _ ρ hρ).1.posSemidef.isHermitian
    (sampledAverage_nonneg B hB.1).posSemidef.isHermitian
    (E.tensorMixture_density r).1.posSemidef.isHermitian).trans
  exact add_le_add (ordered_to_sampledAverage_le ρ hρ δ homr t₀) herr

/-- Finite-mixture approximation from actual ordered marginal homogeneity,
with every classical agreement premise proved from the two-site states. -/
theorem ordered_mixture_of_homogeneous {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]
    {r ℓ : ℕ} [NeZero ℓ] (hr : 2 ≤ r)
    (ρ : Matrix (Fin (r * ℓ) → H) (Fin (r * ℓ) → H) ℂ)
    (hρ : ρ ∈ densitySet (Fin (r * ℓ) → H)) (δ : ℝ) (hδ : 0 ≤ δ)
    (homr : ∀ f g : Fin r ↪o Fin (r * ℓ),
      traceNorm (orderedMarginal f ρ - orderedMarginal g ρ) ≤ δ)
    (hom₂ : ∀ f g : Fin 2 ↪o Fin (r * ℓ),
      traceNorm (orderedMarginal f ρ - orderedMarginal g ρ) ≤ δ)
    (t₀ : Fin r → Fin ℓ) :
    ∃ E : DensityEnsemble H,
      traceNorm (orderedMarginal (orderedSample t₀) ρ - E.tensorMixture r) ≤
        δ + tensorTomographyConstant (Fin r) H *
          (2 * (r : ℝ) * Real.sqrt
            ((Fintype.card (Outcome H) : ℝ) * (2 / (ℓ : ℝ) + 4 * δ))) := by
  obtain ⟨c, hc, hborn⟩ := agreement_homogeneity_of_ordered_pairs hr ρ hρ δ hom₂
  exact ordered_mixture_of_agreement hr ρ hρ c δ hc hδ hborn homr t₀

/-- The manuscript's uniform common-subset mixture selection theorem.
For every finite dependent family of local spaces, `r ≥ 2`, and positive
tolerance, a single threshold works for every collection of input density
matrices. One common increasing `r`-site subset is approximated, separately
in each laboratory, by an actual finite mixture of identical density powers.
No permutation symmetry is assumed. -/
theorem uniform_common_tensorPower_mixture
    {L : Type} [Fintype L] (V : L → Type) [∀ l, Fintype (V l)]
    [∀ l, Nonempty (V l)]
    (r : ℕ) (hr : 2 ≤ r) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ ρ : ∀ l, Matrix (Fin n → V l) (Fin n → V l) ℂ,
        (∀ l, ρ l ∈ densitySet (Fin n → V l)) →
        ∃ e : Fin r ↪o Fin n, ∃ E : ∀ l, DensityEnsemble (V l),
          ∀ l, traceNorm (orderedMarginal e (ρ l) - (E l).tensorMixture r) ≤ η := by
  let C (l : L) := tensorTomographyConstant (Fin r) (V l) * (2 * (r : ℝ))
  let Q (l : L) : ℝ := Fintype.card (Outcome (V l))
  obtain ⟨ℓ, hℓ, δ, hδ, heps⟩ := exists_uniform_parameters C Q η hη
  let : NeZero ℓ := ⟨by omega⟩
  let t₀ : Fin r → Fin ℓ := fun _ => ⟨0, by omega⟩
  obtain ⟨N, hN⟩ := uniform_selected_state_homogeneity (V := V) r (r * ℓ) δ hδ
  refine ⟨N, ?_⟩
  intro n hn ρ hρ
  obtain ⟨e, hselected, homr, hom₂⟩ := hN n hn ρ hρ
  have hlocal (l : L) : ∃ E : DensityEnsemble (V l),
      traceNorm (orderedMarginal (orderedSample t₀) (orderedMarginal e (ρ l)) -
        E.tensorMixture r) ≤ η := by
    obtain ⟨E, hE⟩ := ordered_mixture_of_homogeneous hr (orderedMarginal e (ρ l))
      (hselected l) δ hδ.le (fun f g => (homr l f g).le) (fun f g => (hom₂ l f g).le) t₀
    refine ⟨E, (hE.trans_lt ?_).le⟩
    simpa only [C, Q, mul_assoc] using heps l
  choose E hE using hlocal
  refine ⟨(orderedSample t₀).trans e, E, ?_⟩
  intro l
  simpa only [orderedMarginal_comp] using hE l

#print axioms exists_uniform_parameters
#print axioms agreement_homogeneity_of_ordered_pairs
#print axioms ordered_mixture_of_homogeneous
#print axioms uniform_common_tensorPower_mixture

end Extensions.RepetitionDeFinetti
