import Extensions.ObservationChebyshevCutoff
import Extensions.ObservationLabelLowerWitness
import Extensions.ObservationLabelLowerArithmetic
import Extensions.ObservationLabelAdmissible

/-!
# The unconditional uniform cubic label-count lower bound

The actual Chebyshev polynomial discharges the intermediate witness
contract. The final statement assumes only the finite normalized label
family and its moment constraints, with no supplied polynomial or size
estimate. A nonzero next moment is not needed for this lower bound.
-/

namespace Extensions.ObservationLabelLowerBound

open ObservationRealLabelConditions ObservationLabelAdmissible
open ObservationLabelLowerAlgebra ObservationLabelLowerWitness
open ObservationChebyshevCutoff ObservationLabelLowerArithmetic

variable {L : Type} [Fintype L]

theorem label_count_lower_bound {k : ℕ} {δ : ℝ} {p : L → ℝ} {c : L → Bool}
    (hk : 3 ≤ k) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4)
    (hfamily : MomentFamily k δ p c) :
    (k : ℝ)^3 / (2048 * δ^2) ≤ (Fintype.card L : ℝ) := by
  have hp : ∀ l, 0 ≤ p l := fun l => (hfamily.positive l).le
  have hb : 0 < falseMass p c :=
    falseMass_pos p c hp hfamily.total (hfamily.moments 2 le_rfl (by omega))
  by_cases hk3 : k = 3
  · subst k
    exact cubic_lower_at_three (Nat.cast_nonneg _) hb hδ hfamily.falseMass_le hδmax
      (square_mass_bound p c hp hfamily.total (hfamily.moments 2 le_rfl (by omega)))
  have hk4 : 4 ≤ k := by omega
  have hh : 1 ≤ k / 4 := floor_quarter_pos hk4
  have ha : 0 < falseMass p c / (k / 4 : ℕ) :=
    div_pos hb (by exact_mod_cast (show 0 < k / 4 by omega))
  have hbound := lower_bound_of_cutoff p c hp hfamily.total hfamily.moments
    hh floor_quarter_degree (hfamily.falseMass_le.trans hδmax)
    (cutoff (k / 4) (falseMass p c / (k / 4 : ℕ)))
    (cutoff_eval_zero hh ha) (cutoff_natDegree_le _ _)
    (fun _ hx0 hxa => cutoff_eval_nonneg hh ha hx0 hxa)
    (fun _ hx0 hxa => cutoff_eval_le_one hh ha hx0 hxa)
    (fun _ hx0 hxa => mul_cutoff_eval_sq_le hh ha hx0 hxa)
  exact cubic_lower_of_floor_bound hk4 (Nat.cast_nonneg _) hb hδ
    hfamily.falseMass_le hδmax hbound

theorem feasible_count_lower {k ℓ : ℕ} {δ : ℝ}
    (hk : 3 ≤ k) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4)
    (h : FeasibleCount k δ ℓ) :
    (k : ℝ)^3 / (2048 * δ^2) ≤ (ℓ : ℝ) := by
  obtain ⟨p, c, hp⟩ := h
  simpa only [Fintype.card_fin] using label_count_lower_bound hk hδ hδmax hp

end Extensions.ObservationLabelLowerBound
