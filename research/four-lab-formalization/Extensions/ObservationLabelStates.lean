import Extensions.ObservationComparison
import Extensions.ObservationPermutation

/-!
Actual labelled joint matrices for the sufficiency direction of Proposition 69.
The principal endpoint proves equality of all open-system copy-permutation
contractions through the prescribed order, with the whole enlarged helper
contracted together. The Haar-projection identification is a separate theorem.
-/

open Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationLabelStates

open ObservationPermutation ObservationComparison

variable {E H L I : Type*}

/-- The explicit rational label register has at least `k` basis elements.
This discharges the stable-dimension condition for copy orders through `k`. -/
theorem tag_card_ge {R k : ℕ} (hR : 0 < R) : k ≤ Fintype.card (Tag R k) := by
  have hp : 2 ^ (k - 1) ≤ Fintype.card (Tag R k) := by
    change 2 ^ (k - 1) ≤ Fintype.card ((j : Fin (k - 1)) → Option (Fin (R ^ (j.val + 2))))
    rw [Fintype.card_pi]
    calc
      _ = ∏ _j : Fin (k - 1), 2 := by simp
      _ ≤ _ := Finset.prod_le_prod' (fun j _ => by
        simp only [Fintype.card_option, Fintype.card_fin]
        exact Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hR.ne')))
  cases k with
  | zero => exact Nat.zero_le _
  | succ n =>
    simp only [Nat.succ_sub_one] at hp
    exact (Nat.succ_le_of_lt (Nat.lt_two_pow_self)).trans hp

/-- The entire enlarged helper is large enough for each copy order through
`k`, whenever the original helper has at least one basis element. -/
theorem tagged_helper_card_ge [Fintype H] [Nonempty H] {R k : ℕ} (hR : 0 < R) :
    k ≤ Fintype.card (Tag R k × H) := by
  refine (tag_card_ge hR).trans (Fintype.card_le_of_injective
    (fun a : Tag R k => (a, Classical.choice (inferInstance : Nonempty H))) ?_)
  intro a b hab
  exact congrArg Prod.fst hab

/-- Reversal of explicit rational tags, with arbitrary complex coefficients.
This is the entrywise complex lift of the already verified `blind_assignments`.
No factorization is assumed for the coefficient function. -/
theorem blind_assignments_complex {β : Type} [Fintype β] [DecidableEq β]
    {k : ℕ} (R : ℕ) (n : β → ℕ)
    (hn : ∀ i, 2 ≤ n i) (hk : ∀ i, n i ≤ k) (F : (β → Bool) → ℂ) :
    (∑ a : β → Tag R k,
      ((∏ i, tagProb (a i) ^ n i : ℝ) : ℂ) * F (fun i => choice (a i))) =
    ∑ a : β → Tag R k,
      ((∏ i, tagProb (a i) ^ n i : ℝ) : ℂ) * F (fun i => !choice (a i)) := by
  apply Complex.ext
  · simpa only [Complex.re_sum, Complex.re_ofReal_mul] using
      blind_assignments R n hn hk (fun b => (F b).re)
  · simpa only [Complex.im_sum, Complex.im_ofReal_mul] using
      blind_assignments R n hn hk (fun b => (F b).im)

/-- A single nontrivial cycle, obtained from `blind_assignments_complex` by
the equivalence between a one-point assignment and its label. -/
theorem blind_single_complex {R k n : ℕ} (hn : 2 ≤ n) (hk : n ≤ k)
    (F : Bool → ℂ) :
    (∑ a : Tag R k, (tagProb a : ℂ) ^ n * F (choice a)) =
    ∑ a : Tag R k, (tagProb a : ℂ) ^ n * F (!choice a) := by
  have hr (g : Tag R k → Bool) :
      (∑ a : Unit → Tag R k,
        ((∏ i : Unit, tagProb (a i) ^ n : ℝ) : ℂ) * F (g (a ()))) =
      ∑ a : Tag R k, (tagProb a : ℂ) ^ n * F (g a) := by
    apply Fintype.sum_equiv (Equiv.funUnique Unit (Tag R k))
    intro a
    simp only [Fintype.prod_unique, Complex.ofReal_pow, Equiv.funUnique_apply]
  rw [← hr choice, ← hr (fun a => !choice a)]
  exact blind_assignments_complex R (fun _ : Unit => n)
    (fun _ => hn) (fun _ => hk) (fun b => F (b ()))

/-- General actual-matrix bridge from label cycle moments. Orthogonal label
blocks, cycle constancy, and elimination of singleton cycles are derived here.
The hypotheses contain only scalar label moments and equality of reductions. -/
theorem label_reversal_openContractions [Fintype I] [DecidableEq I] [Fintype H] [Fintype L]
    {k : ℕ} (p : L → ℂ) (c : L → Bool)
    (W : Bool → Matrix (E × H) (E × H) ℂ)
    (hred : partialTrace (W false) = partialTrace (W true))
    (hmoment : ∀ n : ℕ, 2 ≤ n → n ≤ k → ∀ F : Bool → ℂ,
      (∑ l : L, p l ^ n * F (c l)) = ∑ l : L, p l ^ n * F (!c l))
    (π : Equiv.Perm I) (hcopies : Fintype.card I ≤ k) :
    openContraction (labelState p c W) π =
      openContraction (labelState p (fun l => !c l) W) π := by
  funext x y
  rw [openContraction_cycles, openContraction_cycles]
  apply prod_congr rfl
  intro a _
  rw [labelState_cycle p c W (cyclePerm π a) (cyclePerm_transitive π a),
    labelState_cycle p (fun l => !c l) W (cyclePerm π a) (cyclePerm_transitive π a)]
  by_cases hs : Fintype.card (CycleFiber π a) ≤ 1
  · let : Subsingleton (CycleFiber π a) := Fintype.card_le_one_iff_subsingleton.mp hs
    obtain ⟨i⟩ := cycleFiber_nonempty π a
    apply sum_congr rfl
    intro l _
    apply congrArg (p l ^ Fintype.card (CycleFiber π a) * ·)
    rw [openContraction_subsingleton _ _ _ _ i, openContraction_subsingleton _ _ _ _ i]
    have he := congrFun (congrFun hred (x i.1)) (y i.1)
    cases hc : c l
    · simpa only [hc, Bool.not_false] using he
    · simpa only [hc, Bool.not_true] using he.symm
  · exact hmoment _ (Nat.succ_le_of_lt (lt_of_not_ge hs))
      ((Fintype.card_subtype_le _).trans hcopies)
      (fun b => openContraction (W b) (cyclePerm π a)
        (fun i => x i.1) (fun i => y i.1))

/-- The first actual joint matrix in the rational-label construction. -/
def taggedPlus (R k : ℕ) (W : Bool → Matrix (E × H) (E × H) ℂ) :
    Matrix (E × (Tag R k × H)) (E × (Tag R k × H)) ℂ :=
  labelState (fun a => (tagProb a : ℂ)) choice W

/-- The second actual joint matrix, using the same weights and reversed labels. -/
def taggedMinus (R k : ℕ) (W : Bool → Matrix (E × H) (E × H) ℂ) :
    Matrix (E × (Tag R k × H)) (E × (Tag R k × H)) ℂ :=
  labelState (fun a => (tagProb a : ℂ)) (fun a => !choice a) W

/-- Proposition 69's rational-label matrix contraction bridge: any two core
matrices with equal helper reductions yield identical open-system contractions
for every whole-helper copy permutation through order `k`.

All other systems remain open as the matrix indices `I → E`. The helper basis
is the entire `Tag R k × H`. This is algebraic and therefore needs neither
positivity nor normalization; physical-state corollaries impose those separately.
It does not assert Haar equality without a commutant/projection theorem. -/
theorem tagged_reversal_openContractions [Fintype I] [DecidableEq I] [Fintype H]
    (R k : ℕ) (W : Bool → Matrix (E × H) (E × H) ℂ)
    (hred : partialTrace (W false) = partialTrace (W true))
    (π : Equiv.Perm I) (hcopies : Fintype.card I ≤ k) :
    openContraction (taggedPlus R k W) π =
      openContraction (taggedMinus R k W) π :=
  label_reversal_openContractions (fun a : Tag R k => (tagProb a : ℂ)) choice W hred
    (fun _ hn hk F => blind_single_complex hn hk F) π hcopies

#print axioms Extensions.ObservationLabelStates.blind_assignments_complex
#print axioms Extensions.ObservationLabelStates.tagged_helper_card_ge
#print axioms Extensions.ObservationLabelStates.label_reversal_openContractions
#print axioms Extensions.ObservationLabelStates.tagged_reversal_openContractions

end Extensions.ObservationLabelStates
