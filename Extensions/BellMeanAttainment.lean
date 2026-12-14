import Extensions.BellMeanCorrection
import Extensions.BellMeanEndpoints

/-!
# Attainment of the exact-mean Bell-sign program

At each finite length the normalized nonnegative laws with a prescribed
plus-count mean form a nonempty compact fiber. The actual Fourier budget
therefore has a minimum on that fiber, including the endpoint means.
-/

noncomputable section

namespace Extensions.BellMeanAttainment

open Finset BellWalsh BellAsymptotic BellMeanCorrection

def meanFiber (p : ℝ) (m : ℕ) : Set (Word m → ℝ) :=
  {μ | IsLaw μ ∧ countMean μ = (m : ℝ)*p}

theorem continuous_countMean (m : ℕ) : Continuous (countMean (m := m)) := by
  unfold countMean
  fun_prop

theorem meanFiber_closed (p : ℝ) (m : ℕ) : IsClosed (meanFiber p m) := by
  have hn : IsClosed {μ : Word m → ℝ | ∀ s, 0 ≤ μ s} := by
    have he : {μ : Word m → ℝ | ∀ s, 0 ≤ μ s} =
        ⋂ s : Word m, {μ : Word m → ℝ | 0 ≤ μ s} := by ext μ; simp
    rw [he]
    exact isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)
  exact (hn.inter (isClosed_eq BellProgramCompactness.continuous_mass continuous_const)).inter
    (isClosed_eq (continuous_countMean m) continuous_const)

theorem meanFiber_bounded (p : ℝ) (m : ℕ) : meanFiber p m ⊆ Set.Icc 0 1 := by
  intro μ hμ
  refine ⟨hμ.1.1, ?_⟩
  intro s
  exact (Finset.single_le_sum (fun t _ => hμ.1.1 t) (Finset.mem_univ s)).trans_eq hμ.1.2

theorem meanFiber_compact (p : ℝ) (m : ℕ) : IsCompact (meanFiber p m) :=
  isCompact_Icc.of_isClosed_subset (meanFiber_closed p m) (meanFiber_bounded p m)

theorem meanFiber_nonempty {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    (meanFiber p m).Nonempty := by
  exact ⟨BellTensorPower.productLaw p m,
    ⟨BellTensorPower.productLaw_nonneg hp hp1 m, BellTensorPower.productLaw_sum p m⟩,
    countMean_product p m⟩

/-- The literal Fourier budget attains its minimum among actual probability
laws with exactly the specified plus-count mean. -/
theorem exists_budget_minimizer {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    ∃ μ : Word m → ℝ, IsLaw μ ∧ countMean μ = (m : ℝ)*p ∧
      ∀ ν : Word m → ℝ, IsLaw ν → countMean ν = (m : ℝ)*p →
        fourierBudget μ ≤ fourierBudget ν := by
  obtain ⟨μ, hμ, hmin⟩ := (meanFiber_compact p m).exists_isMinOn
    (meanFiber_nonempty hp hp1 m) BellProgramCompactness.continuous_budget.continuousOn
  refine ⟨μ, hμ.1, hμ.2, ?_⟩
  intro ν hν hmean
  exact hmin ⟨hν, hmean⟩

/-- The same law minimizes the normalized logarithmic cost at every
positive block length. -/
theorem exists_rate_minimizer {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ μ : Word m → ℝ, IsLaw μ ∧ countMean μ = (m : ℝ)*p ∧
      ∀ ν : Word m → ℝ, IsLaw ν → countMean ν = (m : ℝ)*p →
        Real.log (fourierBudget μ)/(m : ℝ) ≤ Real.log (fourierBudget ν)/(m : ℝ) := by
  obtain ⟨μ, hμ, hmean, hmin⟩ := exists_budget_minimizer hp hp1 m
  refine ⟨μ, hμ, hmean, ?_⟩
  intro ν hν hνmean
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (fourierBudget_ge_one hμ.2))
    (hmin ν hν hνmean)

def minimumBudget (p : ℝ) (m : ℕ) : ℝ :=
  sInf (fourierBudget '' meanFiber p m)

theorem exists_minimumBudget {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    ∃ μ : Word m → ℝ, IsLaw μ ∧ countMean μ = (m : ℝ)*p ∧
      fourierBudget μ = minimumBudget p m := by
  obtain ⟨μ, hμ, hmean, hmin⟩ := exists_budget_minimizer hp hp1 m
  have hleast : IsLeast (fourierBudget '' meanFiber p m) (fourierBudget μ) := by
    refine ⟨⟨μ, ⟨hμ, hmean⟩, rfl⟩, ?_⟩
    rintro y ⟨ν, hν, rfl⟩
    exact hmin ν hν.1 hν.2
  exact ⟨μ, hμ, hmean, hleast.csInf_eq.symm⟩

theorem minimumBudget_ge_one {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    1 ≤ minimumBudget p m := by
  obtain ⟨μ, hμ, _, hB⟩ := exists_minimumBudget hp hp1 m
  rw [← hB]
  exact fourierBudget_ge_one hμ.2

theorem minimumBudget_le {m : ℕ} {p : ℝ} (μ : Word m → ℝ)
    (hμ : IsLaw μ) (hmean : countMean μ = (m : ℝ)*p) :
    minimumBudget p m ≤ fourierBudget μ := by
  have hb : BddBelow (fourierBudget '' meanFiber p m) := by
    refine ⟨1, ?_⟩
    rintro y ⟨ν, hν, rfl⟩
    exact fourierBudget_ge_one hν.1.2
  exact csInf_le hb ⟨μ, ⟨hμ, hmean⟩, rfl⟩

def minimumRate (p : ℝ) (m : ℕ) : EReal :=
  ((Real.log (minimumBudget p m)/(m : ℝ) : ℝ) : EReal)

theorem minimumRate_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ}
    (μ : Word m → ℝ) (hμ : IsLaw μ) (hmean : countMean μ = (m : ℝ)*p) :
    minimumRate p m ≤ ((Real.log (fourierBudget μ)/(m : ℝ) : ℝ) : EReal) := by
  apply EReal.coe_le_coe_iff.mpr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (minimumBudget_ge_one hp hp1 m))
    (minimumBudget_le μ hμ hmean)

/-- The flattened block-law infimum is exactly the infimum over positive
block lengths of the logarithm of the attained finite Fourier minimum. -/
theorem meanCost_eq_iInf_minimumRate {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    meanCost p = ⨅ m : {m : ℕ // 0 < m}, minimumRate p m.val := by
  apply le_antisymm
  · apply le_iInf
    intro m
    obtain ⟨μ, hμ, hmean, hB⟩ := exists_minimumBudget hp hp1 m.val
    let S : MeanBlock p := ⟨m.val, m.property, μ, hμ, hmean⟩
    simpa only [MeanBlock.rate, S, minimumRate, hB] using meanCost_le_rate S
  · unfold meanCost
    apply le_sInf
    rintro R ⟨S, rfl⟩
    exact (iInf_le (fun m : {m : ℕ // 0 < m} => minimumRate p m.val)
      ⟨S.size, S.positive⟩).trans
      (minimumRate_le hp hp1 S.law S.probability S.mean_exact)

/-- An equivalent indexing by `n+1` matches the all-length asymptotic API. -/
theorem meanCost_eq_iInf_successor_minimumRate {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    meanCost p = ⨅ n : ℕ, minimumRate p (n+1) := by
  rw [meanCost_eq_iInf_minimumRate hp hp1]
  apply le_antisymm
  · apply le_iInf
    intro n
    exact iInf_le (fun m : {m : ℕ // 0 < m} => minimumRate p m.val)
      ⟨n+1, Nat.zero_lt_succ n⟩
  · apply le_iInf
    intro m
    have h := iInf_le (fun n : ℕ => minimumRate p (n+1)) (m.val-1)
    simpa only [Nat.sub_add_cancel m.property] using h

/-- The literal i.i.d. tensor preparation cost under actual CP/TP/PPT
channels equals the infimum of normalized logarithms of the attained
finite exact-mean Fourier minima, including both endpoint probabilities. -/
theorem iid_quantumCost_eq_iInf_finite_minimum {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    quantumCost (fun n => BellTensorPower.groupedTensor p (n+1)) =
      ⨅ n : ℕ, ((Real.log (minimumBudget p (n+1))/((n+1 : ℕ) : ℝ) : ℝ) : EReal) := by
  rw [BellMeanEndpoints.iid_quantumCost_eq_meanCost hp hp1,
    meanCost_eq_iInf_successor_minimumRate hp hp1]
  rfl

end Extensions.BellMeanAttainment
