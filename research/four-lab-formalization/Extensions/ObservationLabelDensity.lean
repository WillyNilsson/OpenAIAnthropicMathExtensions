import Extensions.ObservationLabelStates
import Mathlib.Analysis.Matrix.Order

/-!
Positivity, normalization, and common-reduction certificates for the exact
labelled matrices used by `tagged_reversal_openContractions`.
-/

open Finset
open scoped Classical ComplexOrder Kronecker
noncomputable section

namespace Extensions.ObservationLabelDensity

open ObservationPermutation ObservationComparison ObservationLabelStates

variable {E H L : Type*}

/-- A trace-one core matrix cannot have an empty helper basis. -/
theorem helper_nonempty_of_trace_one [Fintype E] [Fintype H]
    (W : Matrix (E × H) (E × H) ℂ) (htrace : Matrix.trace W = 1) : Nonempty H := by
  by_contra hn
  let : IsEmpty H := not_nonempty_iff.mp hn
  have hzero : Matrix.trace W = 0 := Matrix.trace_eq_zero_of_isEmpty W
  exact zero_ne_one (hzero.symm.trans htrace)

/-- Normalization already supplies the nonempty-helper condition needed by
the rational-label dimension bound; no new dimension assumption is imposed. -/
theorem tagged_helper_card_ge_of_trace_one [Fintype E] [Fintype H]
    {R k : ℕ} (hR : 0 < R) (W : Matrix (E × H) (E × H) ℂ)
    (htrace : Matrix.trace W = 1) : k ≤ Fintype.card (Tag R k × H) := by
  let := helper_nonempty_of_trace_one W htrace
  exact tagged_helper_card_ge hR

/-- Trace of the actual block-labelled joint matrix. -/
theorem labelState_trace [Fintype E] [Fintype H] [Fintype L]
    (p : L → ℂ) (c : L → Bool) (W : Bool → Matrix (E × H) (E × H) ℂ) :
    Matrix.trace (labelState p c W) = ∑ l : L, p l * Matrix.trace (W (c l)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, labelState, ite_true]
  simp_rw [mul_sum]
  exact sum_comm

/-- Partial trace over the entire enlarged helper, including its label. -/
theorem labelState_partialTrace [Fintype H] [Fintype L]
    (p : L → ℂ) (c : L → Bool) (W : Bool → Matrix (E × H) (E × H) ℂ)
    (x y : E) :
    partialTrace (labelState p c W) x y =
      ∑ l : L, p l * partialTrace (W (c l)) x y := by
  simp only [partialTrace, Fintype.sum_prod_type, labelState, ite_true, mul_sum]

/-- Nonnegative classical weights preserve positivity of the actual matrix.
The proof realizes every label block as a tensor product with a positive
one-label projector, reindexes it to the joint-system basis, and sums it. -/
theorem labelState_posSemidef [Fintype E] [Fintype H] [Fintype L]
    (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (c : L → Bool)
    (W : Bool → Matrix (E × H) (E × H) ℂ) (hW : ∀ b, (W b).PosSemidef) :
    (labelState (fun l => (p l : ℂ)) c W).PosSemidef := by
  let pack : E × (L × H) → (E × H) × L := fun x => ((x.1, x.2.2), x.2.1)
  let P (l : L) : Matrix L L ℂ := Matrix.diagonal (fun a => if a = l then 1 else 0)
  have hP (l : L) : (P l).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro a
    dsimp
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hexp : labelState (fun l => (p l : ℂ)) c W =
      ∑ l : L, p l • (((W (c l)) ⊗ₖ P l).submatrix pack pack) := by
    funext x y
    rcases x with ⟨e, a, h⟩
    rcases y with ⟨f, b, j⟩
    by_cases hab : a = b
    · subst b
      simp [labelState, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
        Matrix.submatrix_apply, P, pack, Matrix.diagonal, mul_ite]
    · simp [labelState, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.submatrix_apply, P, pack, Matrix.diagonal, hab]
  rw [hexp]
  exact Matrix.posSemidef_sum univ (fun l _ =>
    (((hW (c l)).kronecker (hP l)).submatrix pack).smul (hp l))

private theorem complex_tag_total {R k : ℕ} (hR : 1 < R) :
    (∑ a : Tag R k, (tagProb a : ℂ)) = 1 := by
  have h := congrArg Complex.ofReal (tag_distribution (k := k) hR).2
  simpa only [Complex.ofReal_sum, Complex.ofReal_one] using h

/-- Both exact rational-tag joint matrices are normalized positive states
whenever the two core matrices are normalized positive states. -/
theorem tagged_density [Fintype E] [Fintype H] {R k : ℕ} (hR : 1 < R)
    (W : Bool → Matrix (E × H) (E × H) ℂ)
    (hpos : ∀ b, (W b).PosSemidef) (htrace : ∀ b, Matrix.trace (W b) = 1) :
    (taggedPlus R k W).PosSemidef ∧ Matrix.trace (taggedPlus R k W) = 1 ∧
    (taggedMinus R k W).PosSemidef ∧ Matrix.trace (taggedMinus R k W) = 1 := by
  have hp : ∀ a : Tag R k, 0 ≤ tagProb a := fun a => ((tag_distribution hR).1 a).le
  have ht (c : Tag R k → Bool) :
      Matrix.trace (labelState (fun a : Tag R k => (tagProb a : ℂ)) c W) = 1 := by
    rw [labelState_trace]
    simp only [htrace, mul_one]
    exact complex_tag_total hR
  exact ⟨labelState_posSemidef tagProb hp choice W hpos, ht choice,
    labelState_posSemidef tagProb hp (fun a => !choice a) W hpos,
    ht (fun a => !choice a)⟩

/-- Tracing out the entire enlarged helper of either tagged matrix returns
the common original reduction, on precisely the same other-system space. -/
theorem tagged_common_reduction [Fintype H] {R k : ℕ} (hR : 1 < R)
    (W : Bool → Matrix (E × H) (E × H) ℂ)
    (hred : partialTrace (W false) = partialTrace (W true)) :
    partialTrace (taggedPlus R k W) = partialTrace (W false) ∧
    partialTrace (taggedMinus R k W) = partialTrace (W false) := by
  have hc (b : Bool) : partialTrace (W b) = partialTrace (W false) := by
    cases b
    · rfl
    · exact hred.symm
  have he (c : Tag R k → Bool) :
      partialTrace (labelState (fun a : Tag R k => (tagProb a : ℂ)) c W) =
        partialTrace (W false) := by
    funext x y
    rw [labelState_partialTrace]
    simp_rw [hc]
    rw [← sum_mul, complex_tag_total hR, one_mul]
  exact ⟨he choice, he (fun a => !choice a)⟩

/-- A physical-state endpoint for the actual same two labelled matrices:
positivity, unit trace, equal helper reductions, and all open whole-helper
permutation contractions through order `k`.

The only core-state hypotheses are positivity, unit trace, and the stated
common reduction. No Haar-projection or operational Bell-fidelity claim is
implicit in this theorem. -/
theorem tagged_reversal_physical [Fintype E] [Fintype H]
    {R k : ℕ} (hR : 1 < R) (W : Bool → Matrix (E × H) (E × H) ℂ)
    (hpos : ∀ b, (W b).PosSemidef) (htrace : ∀ b, Matrix.trace (W b) = 1)
    (hred : partialTrace (W false) = partialTrace (W true)) :
    (taggedPlus R k W).PosSemidef ∧ Matrix.trace (taggedPlus R k W) = 1 ∧
    (taggedMinus R k W).PosSemidef ∧ Matrix.trace (taggedMinus R k W) = 1 ∧
    partialTrace (taggedPlus R k W) = partialTrace (taggedMinus R k W) ∧
    ∀ (m : ℕ), m ≤ k → ∀ π : Equiv.Perm (Fin m),
      openContraction (taggedPlus R k W) π =
        openContraction (taggedMinus R k W) π := by
  obtain ⟨hp, ht, hm, hu⟩ := tagged_density hR W hpos htrace
  obtain ⟨hrp, hrm⟩ := tagged_common_reduction hR W hred
  refine ⟨hp, ht, hm, hu, hrp.trans hrm.symm, ?_⟩
  intro m hmk π
  exact tagged_reversal_openContractions R k W hred π (by simpa using hmk)

#print axioms Extensions.ObservationLabelDensity.labelState_posSemidef
#print axioms Extensions.ObservationLabelDensity.tagged_reversal_physical

end Extensions.ObservationLabelDensity
