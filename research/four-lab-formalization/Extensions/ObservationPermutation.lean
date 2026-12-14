import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
Finite, entrywise contractions of actual joint matrices. All indices outside the
helper remain open. The factorization below is derived from the matrix entries;
no tensor-contraction identity is supplied as a hypothesis.
-/

open Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationPermutation

variable {E H L I Q : Type*}

/-- Trace out the helper basis, leaving the full other-system matrix open. -/
def partialTrace [Fintype H] (W : Matrix (E × H) (E × H) ℂ) : Matrix E E ℂ :=
  fun x y => ∑ h : H, W (x, h) (y, h)

/-- Contract every helper copy along one permutation of the whole helper.
The row and column indices of every other system remain free. -/
def openContraction [Fintype I] [DecidableEq I] [Fintype H]
    (W : Matrix (E × H) (E × H) ℂ) (π : Equiv.Perm I) :
    Matrix (I → E) (I → E) ℂ :=
  fun x y => ∑ h : I → H, ∏ i : I, W (x i, h i) (y i, h (π i))

/-- A classical label at the helper controls the choice of a core matrix. -/
def labelState (p : L → ℂ) (c : L → Bool)
    (W : Bool → Matrix (E × H) (E × H) ℂ) :
    Matrix (E × (L × H)) (E × (L × H)) ℂ :=
  fun x y => if x.2.1 = y.2.1 then
    p x.2.1 * W (c x.2.1) (x.1, x.2.2) (y.1, y.2.2) else 0

/-- Reindex an assignment by the fibres of an arbitrary finite partition. -/
def splitAssignment (q : I → Q) :
    (I → H) ≃ ((a : Q) → {i : I // q i = a} → H) where
  toFun h _ i := h i.1
  invFun h i := h (q i) ⟨i, rfl⟩
  left_inv _ := rfl
  right_inv h := by
    funext a i
    rcases i with ⟨i, hi⟩
    subst a
    rfl

/-- Restriction of a permutation to a preserved fibre. -/
def fiberPerm (π : Equiv.Perm I) (q : I → Q)
    (hq : ∀ i, q (π i) = q i) (a : Q) :
    Equiv.Perm {i : I // q i = a} where
  toFun i := ⟨π i.1, (hq i.1).trans i.2⟩
  invFun i := ⟨π.symm i.1, by
    rw [← hq (π.symm i.1), π.apply_symm_apply]
    exact i.2⟩
  left_inv i := by apply Subtype.ext; exact π.symm_apply_apply i.1
  right_inv i := by apply Subtype.ext; exact π.apply_symm_apply i.1

/-- A matrix permutation contraction factors over any preserved partition.
Both the product reindexing and the sum over helper assignments are derived. -/
theorem openContraction_fiberwise [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q] [Fintype H]
    (W : Matrix (E × H) (E × H) ℂ) (π : Equiv.Perm I) (q : I → Q)
    (hq : ∀ i, q (π i) = q i) (x y : I → E) :
    openContraction W π x y =
      ∏ a : Q, openContraction W (fiberPerm π q hq a)
        (fun i => x i.1) (fun i => y i.1) := by
  let F (a : Q) (h : {i : I // q i = a} → H) : ℂ :=
    ∏ i : {i : I // q i = a},
      W (x i.1, h i) (y i.1, h ((fiberPerm π q hq a) i))
  change (∑ h : I → H, ∏ i : I, W (x i, h i) (y i, h (π i))) =
    ∏ a : Q, ∑ h : {i : I // q i = a} → H, F a h
  calc
    _ = ∑ h : (a : Q) → {i : I // q i = a} → H, ∏ a : Q, F a (h a) := by
      apply Fintype.sum_equiv (splitAssignment q)
      intro h
      change (∏ i : I, W (x i, h i) (y i, h (π i))) =
        ∏ a : Q, ∏ i : {i : I // q i = a},
          W (x i.1, h i.1) (y i.1, h (π i.1))
      exact (Fintype.prod_fiberwise q _).symm
    _ = _ := (Fintype.prod_sum F).symm

private def pairAssignment : (I → L × H) ≃ (I → L) × (I → H) where
  toFun a := (fun i => (a i).1, fun i => (a i).2)
  invFun a i := (a.1 i, a.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- An assignment invariant along the edges of a transitive permutation is
constant. This is the label-constancy step used for an actual matrix product. -/
theorem constant_of_cycle [Finite I] (π : Equiv.Perm I)
    (hπ : ∀ i j, π.SameCycle i j) (a : I → L)
    (ha : ∀ i, a i = a (π i)) (i j : I) : a i = a j := by
  have hp (n : ℕ) (u : I) : a ((π ^ n) u) = a u := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (ha _).symm.trans ih
  obtain ⟨n, hn⟩ := (hπ i j).exists_nat_pow_eq
  rw [← hn]
  exact (hp n i).symm

/-- On one permutation orbit, orthogonal label blocks force the same label
at every position. The formula is derived from the actual joint matrices. -/
theorem labelState_cycle [Fintype I] [DecidableEq I] [Nonempty I] [Fintype L] [Fintype H]
    (p : L → ℂ) (c : L → Bool) (W : Bool → Matrix (E × H) (E × H) ℂ)
    (π : Equiv.Perm I) (hπ : ∀ i j, π.SameCycle i j) (x y : I → E) :
    openContraction (labelState p c W) π x y =
      ∑ l : L, p l ^ Fintype.card I * openContraction (W (c l)) π x y := by
  classical
  unfold openContraction
  calc
    (∑ h : I → L × H, ∏ i : I,
        labelState p c W (x i, h i) (y i, h (π i))) =
        ∑ a : (I → L) × (I → H), ∏ i : I,
          labelState p c W (x i, (a.1 i, a.2 i))
            (y i, (a.1 (π i), a.2 (π i))) :=
      Fintype.sum_equiv pairAssignment _ _ (fun _ => rfl)
    _ =
        ∑ a : I → L, ∑ h : I → H, ∏ i : I,
          labelState p c W (x i, (a i, h i)) (y i, (a (π i), h (π i))) :=
      Fintype.sum_prod_type _
    _ = ∑ l : L, p l ^ Fintype.card I *
        ∑ h : I → H, ∏ i : I, W (c l) (x i, h i) (y i, h (π i)) := by
      symm
      apply Fintype.sum_of_injective (fun l : L => fun _ : I => l)
        Function.const_injective
      · intro a ha
        have hn : ¬ ∀ i, a i = a (π i) := by
          intro he
          apply ha
          let i : I := Classical.choice inferInstance
          exact ⟨a i, funext fun j => constant_of_cycle π hπ a he i j⟩
        obtain ⟨i, hi⟩ := not_forall.mp hn
        apply sum_eq_zero
        intro h _
        apply prod_eq_zero (mem_univ i)
        simp only [labelState, hi, if_false]
      · intro l
        simp only [labelState, ite_true, prod_mul_distrib,
          prod_const, card_univ, ← mul_sum]

/-- A one-point copy permutation contraction is precisely the helper partial
trace. This removes singleton cycles using the stated equality of reductions. -/
theorem openContraction_subsingleton [Fintype I] [DecidableEq I] [Subsingleton I] [Fintype H]
    (W : Matrix (E × H) (E × H) ℂ) (π : Equiv.Perm I)
    (x y : I → E) (i : I) :
    openContraction W π x y = partialTrace W (x i) (y i) := by
  let : Unique I := uniqueOfSubsingleton i
  unfold openContraction partialTrace
  calc
    (∑ h : I → H, ∏ j : I, W (x j, h j) (y j, h (π j))) =
        ∑ h : I → H, W (x i, h i) (y i, h i) := by
      apply sum_congr rfl
      intro h _
      rw [Fintype.prod_subsingleton _ i, Subsingleton.elim (π i) i]
    _ = ∑ h : H, W (x i, h) (y i, h) := by
      exact Fintype.sum_equiv (Equiv.funUnique I H) _ _ (fun _ => rfl)

/-- The permutation's cycle quotient, including its singleton cycles. -/
abbrev Cycles (π : Equiv.Perm I) := Quotient (Equiv.Perm.SameCycle.setoid π)

def cycleClass (π : Equiv.Perm I) (i : I) : Cycles π := Quotient.mk _ i

theorem cycleClass_apply (π : Equiv.Perm I) (i : I) :
    cycleClass π (π i) = cycleClass π i := by
  apply Quotient.sound
  exact (Equiv.Perm.sameCycle_apply_left).mpr (Equiv.Perm.SameCycle.refl π i)

abbrev CycleFiber (π : Equiv.Perm I) (a : Cycles π) :=
  {i : I // cycleClass π i = a}

instance cycleFiber_nonempty (π : Equiv.Perm I) (a : Cycles π) :
    Nonempty (CycleFiber π a) := by
  obtain ⟨i, hi⟩ := Quotient.mk_surjective a
  exact ⟨⟨i, hi⟩⟩

def cyclePerm (π : Equiv.Perm I) (a : Cycles π) : Equiv.Perm (CycleFiber π a) :=
  fiberPerm π (cycleClass π) (cycleClass_apply π) a

private theorem cyclePerm_pow_val (π : Equiv.Perm I) (a : Cycles π)
    (n : ℕ) (i : CycleFiber π a) : ((cyclePerm π a ^ n) i).1 = (π ^ n) i.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change π (((cyclePerm π a) ^ n) i).1 = π ((π ^ n) i.1)
    exact congrArg π ih

/-- The restriction to a cycle-class fibre really is transitive. -/
theorem cyclePerm_transitive [Finite I] (π : Equiv.Perm I) (a : Cycles π)
    (i j : CycleFiber π a) : (cyclePerm π a).SameCycle i j := by
  have hij : π.SameCycle i.1 j.1 := Quotient.exact (i.2.trans j.2.symm)
  obtain ⟨n, hn⟩ := hij.exists_nat_pow_eq
  refine ⟨(n : ℤ), ?_⟩
  rw [zpow_natCast]
  apply Subtype.ext
  exact (cyclePerm_pow_val π a n i).trans hn

/-- Actual open-system contraction decomposed into its actual permutation
cycles. This includes the empty-copy and fixed-point cases. -/
theorem openContraction_cycles [Fintype I] [DecidableEq I] [Fintype H]
    (W : Matrix (E × H) (E × H) ℂ) (π : Equiv.Perm I) (x y : I → E) :
    openContraction W π x y =
      ∏ a : Cycles π, openContraction W (cyclePerm π a)
        (fun i => x i.1) (fun i => y i.1) :=
  openContraction_fiberwise W π (cycleClass π) (cycleClass_apply π) x y

end Extensions.ObservationPermutation
