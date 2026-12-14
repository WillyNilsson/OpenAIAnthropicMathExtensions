import Extensions.ObservationFourContraction
import Extensions.ObservationPermutation
import Extensions.ObservationComparison
import Mathlib.GroupTheory.Perm.Fin

/-!
# Full-cycle witnesses for the actual labelled four-party states

A single copy cycle at C forces its orthogonal label to be constant over all
copies.  The proof reduces the actual four-party contraction to the already
proved open-operator cycle identity and sums the retained indices.  The
other three laboratories may use arbitrary, independent copy permutations.
-/

open Finset Matrix
open scoped Classical
noncomputable section

namespace Extensions.ObservationLabelWitness

open ObservationFourContraction ObservationPermutation ObservationComparison

variable {M A B C D L : Type*}

abbrev Rest (A B D : Type*) := (A × B) × D

/-- Put the full retained A,B,D indices first and the C index last. -/
def cView (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    Matrix (Rest A B D × C) (Rest A B D × C) ℂ :=
  fun x y => W (x.1.1, (x.2, x.1.2)) (y.1.1, (y.2, y.1.2))

/-- Independent copy permutations on the three retained laboratories. -/
def retainedShift (πA πB πD : Equiv.Perm M) (x : M → Rest A B D) : M → Rest A B D :=
  fun i => (((x (πA i)).1.1, (x (πB i)).1.2), (x (πD i)).2)

/-- Split each full copied basis assignment into its retained and C parts. -/
def splitRetained : (M → FourBasis A B C D) ≃ ((M → Rest A B D) × (M → C)) where
  toFun x := (fun i => ((x i).1, (x i).2.2), fun i => (x i).2.1)
  invFun x i := ((x.1 i).1, (x.2 i, (x.1 i).2))
  left_inv x := by funext i; rfl
  right_inv _ := rfl

/-- The literal four-party contraction is a sum of the actual open C-cycle
contractions, with independently permuted retained-system indices. -/
theorem fourContraction_sum_open [Fintype M] [Fintype A] [Fintype B]
    [Fintype C] [Fintype D]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (πA πB πC πD : Equiv.Perm M) :
    fourContraction W πA πB πC πD =
      ∑ x : M → Rest A B D,
        openContraction (cView W) πC x (retainedShift πA πB πD x) := by
  unfold fourContraction
  calc
    _ = ∑ z : (M → Rest A B D) × (M → C),
        ∏ i : M, cView W (z.1 i, z.2 i)
          (retainedShift πA πB πD z.1 i, z.2 (πC i)) :=
      Fintype.sum_equiv splitRetained _ _ (fun _ => rfl)
    _ = _ := by simp only [Fintype.sum_prod_type, openContraction]

/-- Place the orthogonal classical label inside laboratory C, keeping all
four laboratories' matrix entries explicit. -/
def fourLabelState (p : L → ℂ) (c : L → Bool)
    (W : Bool → Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    Matrix (FourBasis A B (L × C) D) (FourBasis A B (L × C) D) ℂ :=
  fun x y => if x.2.1.1 = y.2.1.1 then
    p x.2.1.1 * W (c x.2.1.1) (x.1, (x.2.1.2, x.2.2))
      (y.1, (y.2.1.2, y.2.2)) else 0

/-- The four-party label placement is exactly the same labelled open
matrix used by the lower-order observation theorem. -/
theorem cView_fourLabelState (p : L → ℂ) (c : L → Bool)
    (W : Bool → Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    cView (fourLabelState p c W) = labelState p c (fun b => cView (W b)) := rfl

/-- A full C cycle gives the exact label-power decomposition of the actual
four-party contraction.  Copies must be nonempty for the constant label to
be uniquely selected by the cycle. -/
theorem fourContraction_labelled_fullcycle [Fintype M] [Nonempty M]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype L]
    (p : L → ℂ) (c : L → Bool)
    (W : Bool → Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (πA πB πC πD : Equiv.Perm M)
    (hcycle : ∀ i j, πC.SameCycle i j) :
    fourContraction (fourLabelState p c W) πA πB πC πD =
      ∑ l : L, p l ^ Fintype.card M * fourContraction (W (c l)) πA πB πC πD := by
  rw [fourContraction_sum_open, cView_fourLabelState]
  simp_rw [labelState_cycle p c (fun b => cView (W b)) πC hcycle]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.mul_sum, ← fourContraction_sum_open]

/-- The signed power sum appearing in the exact label-reversal witness. -/
def signedPower [Fintype L] (p : L → ℂ) (c : L → Bool) (m : ℕ) : ℂ :=
  ∑ l : L, (if c l then (1 : ℂ) else -1) * p l ^ m

/-- The reversed-label difference is the actual core-contraction difference
times the literal signed power sum, with no supplied factorization premise. -/
theorem fourContraction_labelled_difference [Fintype M] [Nonempty M]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype L]
    (p : L → ℂ) (c : L → Bool)
    (W : Bool → Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (πA πB πC πD : Equiv.Perm M)
    (hcycle : ∀ i j, πC.SameCycle i j) :
    fourContraction (fourLabelState p c W) πA πB πC πD -
      fourContraction (fourLabelState p (fun l => !c l) W) πA πB πC πD =
    (fourContraction (W true) πA πB πC πD -
      fourContraction (W false) πA πB πC πD) * signedPower p c (Fintype.card M) := by
  rw [fourContraction_labelled_fullcycle p c W πA πB πC πD hcycle,
    fourContraction_labelled_fullcycle p (fun l => !c l) W πA πB πC πD hcycle,
    ← Finset.sum_sub_distrib]
  unfold signedPower
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  cases c l <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
    if_false, if_true] <;> ring

/-- A nonzero core witness and nonzero signed moment give a nonzero witness
for the actual labelled states.  This says nothing about fixed-error sample
complexity; it is an exact algebraic distinction at the specified copy order. -/
theorem fourContraction_labelled_ne [Fintype M] [Nonempty M]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype L]
    (p : L → ℂ) (c : L → Bool)
    (W : Bool → Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (πA πB πC πD : Equiv.Perm M)
    (hcycle : ∀ i j, πC.SameCycle i j)
    (hcore : fourContraction (W true) πA πB πC πD ≠
      fourContraction (W false) πA πB πC πD)
    (hmoment : signedPower p c (Fintype.card M) ≠ 0) :
    fourContraction (fourLabelState p c W) πA πB πC πD ≠
      fourContraction (fourLabelState p (fun l => !c l) W) πA πB πC πD := by
  apply sub_ne_zero.mp
  rw [fourContraction_labelled_difference p c W πA πB πC πD hcycle]
  exact mul_ne_zero (sub_ne_zero.mpr hcore) hmoment

/-- The Boolean assignment of the explicit rational labels has exactly the
signed coefficient used by their original finite moment proof. -/
theorem choice_as_complex_sign {R k : ℕ} (l : Tag R k) :
    (if choice l then (1 : ℂ) else -1) = (tagSign l : ℂ) := by
  rcases le_total 0 (tagSign l) with hp | hn
  · have hs : tagSign l = 1 := by
      simpa only [abs_of_nonneg hp] using tag_sign l
    simp [choice, hs]
  · have hs : tagSign l = -1 := by
      have h := tag_sign l
      rw [abs_of_nonpos hn] at h
      linarith
    norm_num [choice, hs]

/-- Exact real-to-complex identification of the rational-label signed sum. -/
theorem signedPower_rational (R k m : ℕ) :
    signedPower (fun l : Tag R k => (tagProb l : ℂ)) choice m =
      ((∑ l : Tag R k, tagSign l * tagProb l ^ m : ℝ) : ℂ) := by
  rw [signedPower, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [choice_as_complex_sign, Complex.ofReal_mul, Complex.ofReal_pow]

/-- The actual rational-label signed moment is nonzero at the first higher
order; the finite real theorem is imported at its exact checked source. -/
theorem signedPower_rational_first_higher {R k : ℕ} (hR : 1 < R) (hk : 2 ≤ k) :
    signedPower (fun l : Tag R k => (tagProb l : ℂ)) choice (k + 1) ≠ 0 := by
  rw [signedPower_rational]
  exact_mod_cast first_higher hR hk

/-- The rational labels preserve any actual nonzero core contraction at
order k+1, with their signed-moment condition fully discharged. -/
theorem fourContraction_rational_ne [Fintype M] [Nonempty M]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {R k : ℕ} (hR : 1 < R) (hk : 2 ≤ k) (hcard : Fintype.card M = k + 1)
    (W : Bool → Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (πA πB πC πD : Equiv.Perm M)
    (hcycle : ∀ i j, πC.SameCycle i j)
    (hcore : fourContraction (W true) πA πB πC πD ≠
      fourContraction (W false) πA πB πC πD) :
    fourContraction
        (fourLabelState (fun l : Tag R k => (tagProb l : ℂ)) choice W) πA πB πC πD ≠
      fourContraction
        (fourLabelState (fun l : Tag R k => (tagProb l : ℂ)) (fun l => !choice l) W)
          πA πB πC πD := by
  apply fourContraction_labelled_ne _ _ _ _ _ _ _ hcycle hcore
  rw [hcard]
  exact signedPower_rational_first_higher hR hk

/-- Every position lies in the same natural rotation cycle.  The support
and cycle facts are proved in the pinned finite-permutation library. -/
theorem finRotate_sameCycle_of_two_le {m : ℕ} (hm : 2 ≤ m) (i j : Fin m) :
    (finRotate m).SameCycle i j := by
  have hmove (a : Fin m) : finRotate m a ≠ a := by
    apply Equiv.Perm.mem_support.mp
    rw [support_finRotate_of_le hm]
    exact Finset.mem_univ a
  exact (isCycle_finRotate_of_le hm).sameCycle (hmove i) (hmove j)

/-- The exact application used by the four-laboratory first-difference
witness: `r+4` copies, the full C rotation, and labels cancelling through
`k = r+3`.  Its cycle and nonzero-moment obligations are both discharged. -/
theorem fourContraction_rational_finRotate_ne
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {R : ℕ} (hR : 1 < R) (r : ℕ)
    (W : Bool → Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (πA πB πD : Equiv.Perm (Fin (r + 4)))
    (hcore : fourContraction (W true) πA πB (finRotate (r + 4)) πD ≠
      fourContraction (W false) πA πB (finRotate (r + 4)) πD) :
    fourContraction
        (fourLabelState (fun l : Tag R (r + 3) => (tagProb l : ℂ)) choice W)
          πA πB (finRotate (r + 4)) πD ≠
      fourContraction
        (fourLabelState (fun l : Tag R (r + 3) => (tagProb l : ℂ)) (fun l => !choice l) W)
          πA πB (finRotate (r + 4)) πD := by
  exact fourContraction_rational_ne (M := Fin (r + 4)) (k := r + 3)
    hR (by omega) (by rw [Fintype.card_fin]) W
    πA πB (finRotate (r + 4)) πD
    (finRotate_sameCycle_of_two_le (by omega)) hcore

end Extensions.ObservationLabelWitness
