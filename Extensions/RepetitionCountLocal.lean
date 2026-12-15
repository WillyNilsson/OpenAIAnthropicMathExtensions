import Extensions.RepetitionCountBounds
import Extensions.RepetitionCountEnvironment

/-!
# A finite local lower bound for the actual pair/singleton law

The theorem averages the explicit conditional multinomial event over the
actual set of good environments. No count probability estimate is assumed.
The singleton law may be a raw subprobability with positive lower weights.
-/

noncomputable section

namespace Extensions.RepetitionCountLaw

open Finset RepetitionClassical RepetitionEntropyRemainder RepetitionCountEnvironment
open scoped Classical

variable {A P S : Type*} [Fintype A] [Fintype P] [Fintype S]
  [DecidableEq P] [DecidableEq S]

def pairVarianceBudget (A P : Type*) [Fintype A] [Fintype P] : ℝ :=
  2 * (1 + 4 * Fintype.card A) * Fintype.card P

/-- The actual finite pair/singleton count law has a Gaussian-scale local lower bound. -/
theorem pairSingleton_count_gaussian_lower [Nonempty A]
    (μ : A × A → ℝ) (r u : A → ℝ) (hμ : IsProb μ) (hr : IsProb r)
    (hsym : ∀ i j, μ (i, j) = μ (j, i))
    (hmarg : ∀ i, ∑ j, μ (i, j) = r i) (hdiag : ∀ i, 0 < μ (i, i))
    (k : Counts (A := A) (Fintype.card (PairSites P S)))
    (hN : 0 < Fintype.card P) (hf : Fintype.card A ≤ Fintype.card S)
    (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ)
    (hrlo : ∀ i, η ≤ r i) (hulo : ∀ i, δ ≤ u i)
    (hmhalf : Real.sqrt (pairVarianceBudget A P) ≤ diagonalWeight μ * Fintype.card P / 2)
    (hinterior : Real.sqrt (countDistance r k) + Real.sqrt (pairVarianceBudget A P) +
      Fintype.card S < diagonalWeight μ * Fintype.card P * η) :
    (1 / 2 : ℝ) *
      Real.exp (-(countDistance r k + pairVarianceBudget A P +
        (Fintype.card A : ℝ) * (Fintype.card S : ℝ)^2) /
        (diagonalWeight μ * Fintype.card P * η / 2) -
        ((Fintype.card A : ℝ) - 1) / 2 * Real.log (Fintype.card (PairSites P S)) -
        Fintype.card A) * δ ^ Fintype.card S ≤
      countLaw (pairSingleton (P := P) (S := S) μ u) k := by
  let c := diagonalWeight μ
  let ν := residualPair μ r
  let p := iid (I := P) (environment c ν)
  let C := Real.exp (-(countDistance r k + pairVarianceBudget A P +
    (Fintype.card A : ℝ) * (Fintype.card S : ℝ)^2) /
    (c * Fintype.card P * η / 2) -
    ((Fintype.card A : ℝ) - 1) / 2 * Real.log (Fintype.card (PairSites P S)) -
    Fintype.card A) * δ ^ Fintype.card S
  have hc : 0 < c := diagonalWeight_pos μ hdiag
  have hc1 : c ≤ 1 := (diagonalWeight_lt_one μ hμ).le
  have hν : IsProb ν := residualPair_isProb μ r hμ hr hmarg
  have hrow : ∀ i, ∑ j, ν (i, j) = r i := residualPair_marginal μ r hμ hmarg
  have hcol : ∀ i, ∑ j, ν (j, i) = r i := by
    intro i
    calc
      _ = ∑ j, ν (i, j) := Finset.sum_congr rfl fun j _ => residualPair_symmetric μ r hsym j i
      _ = _ := hrow i
  have hp : IsProb p := iid_isProb _ (environment_isProb c ν hc.le hc1 hν)
  have hgood : (1 / 2 : ℝ) ≤ ∑ e with goodEnvironment c r e, p e :=
    goodEnvironment_mass_ge_half c ν r hc.le hc1 hν hr hrow hcol hN
  have hC : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (pow_nonneg hδ.le _)
  have hu : ∀ i, 0 ≤ u i := fun i => hδ.le.trans (hulo i)
  have hpoint (e : P → Option (A × A)) (he : goodEnvironment c r e) :
      C ≤ conditionalCount r u e k := by
    have hmd : ((Fintype.card (diagonalSites e) : ℝ) - c * Fintype.card P)^2 ≤
        pairVarianceBudget A P := (energy_diagonal_le c r e).trans he
    have hres : (∑ i, ((residualCount e i : ℝ) -
        2 * ((Fintype.card P : ℝ) - Fintype.card (diagonalSites e)) * r i)^2) ≤
        pairVarianceBudget A P := by
      have hle : (∑ i, ((residualCount e i : ℝ) -
          2 * ((Fintype.card P : ℝ) - Fintype.card (diagonalSites e)) * r i)^2) ≤
          environmentEnergy c r e := le_add_of_nonneg_left (sq_nonneg _)
      exact hle.trans he
    exact conditionalCount_gaussian_lower r u hr e k hN hf (sum_residualCount e)
      c η (pairVarianceBudget A P) δ hc hη hδ hrlo hulo hmd hres hmhalf hinterior
  have hsum : (∑ e with goodEnvironment c r e, p e) * C ≤
      countLaw (pairSingleton (P := P) (S := S) μ u) k := by
    rw [countLaw_pairSingleton_environment μ r u hμ hr, Finset.sum_mul]
    calc
      _ ≤ ∑ e ∈ univ.filter (goodEnvironment c r), p e * conditionalCount r u e k :=
        Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left
          (hpoint e (Finset.mem_filter.mp he).2) (hp.1 e)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun e _ _ => mul_nonneg (hp.1 e) (conditionalCount_nonneg r u hr.1 hu e k))
  calc
    _ = (1 / 2 : ℝ) * C := by dsimp only [C, c]; ring
    _ ≤ (∑ e with goodEnvironment c r e, p e) * C := mul_le_mul_of_nonneg_right hgood hC
    _ ≤ _ := hsum

#print axioms pairSingleton_count_gaussian_lower

end Extensions.RepetitionCountLaw
