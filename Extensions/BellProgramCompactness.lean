import Extensions.BellWalsh
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-!
# Attainment of the actual finite Bell formation program

The feasible laws form a nonempty compact set. Thus the literal finite
Fourier program has a minimizing law, not merely an unattained infimum.
-/

noncomputable section

namespace Extensions.BellProgramCompactness

open Finset BellWalsh

variable {n : ℕ}

def feasible (M : ℝ) (q : Word n → ℝ) : Prop :=
  (∀ s, 0 ≤ q s) ∧ (∑ s, q s) ≤ 1 ∧ fourierBudget q ≤ M

def error (P q : Word n → ℝ) : ℝ :=
  ((∑ s, |P s - q s|) + 1 - ∑ s, q s) / 2

theorem continuous_mass : Continuous (fun q : Word n → ℝ => ∑ s, q s) := by
  fun_prop

theorem continuous_transform (u : Word n) :
    Continuous (fun q : Word n → ℝ => transform q u) := by
  unfold transform
  fun_prop

theorem continuous_budget : Continuous (fourierBudget (n := n)) := by
  unfold fourierBudget
  exact continuous_finsetSum _ (fun u _ => (continuous_transform u).abs)

theorem continuous_error (P : Word n → ℝ) : Continuous (error P) := by
  unfold error
  fun_prop

theorem feasible_closed (M : ℝ) : IsClosed {q : Word n → ℝ | feasible M q} := by
  have hn : IsClosed {q : Word n → ℝ | ∀ s, 0 ≤ q s} := by
    have he : {q : Word n → ℝ | ∀ s, 0 ≤ q s} =
        ⋂ s : Word n, {q : Word n → ℝ | 0 ≤ q s} := by ext q; simp
    rw [he]
    exact isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)
  exact hn.inter ((isClosed_le continuous_mass continuous_const).inter
    (isClosed_le continuous_budget continuous_const))

theorem feasible_bounded (M : ℝ) :
    {q : Word n → ℝ | feasible M q} ⊆ Set.Icc 0 1 := by
  intro q hq
  refine ⟨hq.1, ?_⟩
  intro s
  exact (Finset.single_le_sum (fun t _ => hq.1 t) (Finset.mem_univ s)).trans hq.2.1

theorem feasible_compact (M : ℝ) : IsCompact {q : Word n → ℝ | feasible M q} :=
  isCompact_Icc.of_isClosed_subset (feasible_closed M) (feasible_bounded M)

theorem zero_feasible {M : ℝ} (hM : 0 ≤ M) : feasible M (0 : Word n → ℝ) := by
  refine ⟨by simp, by simp, ?_⟩
  simpa [fourierBudget, transform] using hM

/-- A minimizing finite sign law exists for every nonnegative resource
budget. The target need not be a probability law for this attainment result. -/
theorem exists_minimizer (P : Word n → ℝ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ q, feasible M q ∧ ∀ r, feasible M r → error P q ≤ error P r := by
  obtain ⟨q, hq, hmin⟩ := (feasible_compact (n := n) M).exists_isMinOn
    ⟨0, zero_feasible hM⟩ (continuous_error P).continuousOn
  exact ⟨q, hq, hmin⟩

end Extensions.BellProgramCompactness
