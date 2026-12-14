import Extensions.ObservationPermutation
import Mathlib.Tactic.FinCases

/-!
# Actual reductions on every proper subset of four laboratories

The reduced matrix is defined by summing the discarded basis indices of the
original four-party matrix.  A discarded party contributes `PUnit` to the
retained basis, so the definition applies uniformly to all sixteen subsets.
Equality after discarding each one party implies equality for every proper
subset by reordering these actual finite sums.
-/

open Finset Matrix
open scoped Classical
noncomputable section

namespace Extensions.ObservationFourPartyMarginals

universe u

variable {A B C D : Type*}

abbrev FourBasis (A B C D : Type*) := (A × B) × (C × D)

/-- Trace out laboratory A and retain B,C,D. -/
def traceA [Fintype A]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    Matrix (B × (C × D)) (B × (C × D)) ℂ :=
  fun x y => ∑ a : A, W ((a, x.1), x.2) ((a, y.1), y.2)

/-- Trace out laboratory B and retain A,C,D. -/
def traceB [Fintype B]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    Matrix (A × (C × D)) (A × (C × D)) ℂ :=
  fun x y => ∑ b : B, W ((x.1, b), x.2) ((y.1, b), y.2)

/-- Trace out laboratory C and retain A,B,D. -/
def traceC [Fintype C]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    Matrix ((A × B) × D) ((A × B) × D) ℂ :=
  fun x y => ∑ c : C, W (x.1, (c, x.2)) (y.1, (c, y.2))

/-- Trace out laboratory D and retain A,B,C. -/
def traceD [Fintype D]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    Matrix ((A × B) × C) ((A × B) × C) ℂ :=
  fun x y => ∑ d : D, W (x.1, (x.2, d)) (y.1, (y.2, d))

/-- A retained party keeps its actual basis.  A discarded party has one
trivial retained index. -/
def Kept (keep : Bool) (X : Type u) : Type u :=
  match keep with
  | false => PUnit.{u + 1}
  | true => X

instance keptFintype (keep : Bool) (X : Type*) [Fintype X] : Fintype (Kept keep X) := by
  cases keep <;> dsimp only [Kept] <;> infer_instance

/-- The complementary factor over which the partial trace sums. -/
abbrev Dropped (keep : Bool) (X : Type*) := Kept (!keep) X

/-- Reconstruct the original basis coordinate from its retained and
discarded factors. -/
def restore {X : Type*} (keep : Bool) : Kept keep X → Dropped keep X → X :=
  match keep with
  | false => fun _ z => z
  | true => fun x _ => x

@[simp] theorem restore_false {X : Type*} (x : Kept false X) (z : Dropped false X) :
    restore false x z = z := rfl

@[simp] theorem restore_true {X : Type*} (x : Kept true X) (z : Dropped true X) :
    restore true x z = x := rfl

abbrev MaskBasis (a b c d : Bool) (A B C D : Type*) :=
  FourBasis (Kept a A) (Kept b B) (Kept c C) (Kept d D)

/-- The actual reduced matrix for four retention flags: sum each discarded
coordinate once, sharing it between the full row and column indices. -/
def reductionMask [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a b c d : Bool) (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    Matrix (MaskBasis a b c d A B C D) (MaskBasis a b c d A B C D) ℂ :=
  fun x y =>
    ∑ za : Dropped a A, ∑ zb : Dropped b B,
      ∑ zc : Dropped c C, ∑ zd : Dropped d D,
        W ((restore a x.1.1 za, restore b x.1.2 zb),
            (restore c x.2.1 zc, restore d x.2.2 zd))
          ((restore a y.1.1 za, restore b y.1.2 zb),
            (restore c y.2.1 zc, restore d y.2.2 zd))

private theorem sum_four_move_first {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  exact Finset.sum_comm

/-- A reduction omitting A factors through the actual trace over A. -/
theorem reductionMask_traceA [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (b c d : Bool) (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (x y : MaskBasis false b c d A B C D) :
    reductionMask false b c d W x y =
      ∑ zb : Dropped b B, ∑ zc : Dropped c C, ∑ zd : Dropped d D,
        traceA W (restore b x.1.2 zb, (restore c x.2.1 zc, restore d x.2.2 zd))
          (restore b y.1.2 zb, (restore c y.2.1 zc, restore d y.2.2 zd)) := by
  exact sum_four_move_first (fun za zb zc zd =>
    W ((za, restore b x.1.2 zb), (restore c x.2.1 zc, restore d x.2.2 zd))
      ((za, restore b y.1.2 zb), (restore c y.2.1 zc, restore d y.2.2 zd)))

/-- A reduction omitting B factors through the actual trace over B. -/
theorem reductionMask_traceB [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a c d : Bool) (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (x y : MaskBasis a false c d A B C D) :
    reductionMask a false c d W x y =
      ∑ za : Dropped a A, ∑ zc : Dropped c C, ∑ zd : Dropped d D,
        traceB W (restore a x.1.1 za, (restore c x.2.1 zc, restore d x.2.2 zd))
          (restore a y.1.1 za, (restore c y.2.1 zc, restore d y.2.2 zd)) := by
  unfold reductionMask traceB
  apply Finset.sum_congr rfl
  intro za _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro zc _
  exact Finset.sum_comm

/-- A reduction omitting C factors through the actual trace over C. -/
theorem reductionMask_traceC [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a b d : Bool) (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (x y : MaskBasis a b false d A B C D) :
    reductionMask a b false d W x y =
      ∑ za : Dropped a A, ∑ zb : Dropped b B, ∑ zd : Dropped d D,
        traceC W ((restore a x.1.1 za, restore b x.1.2 zb), restore d x.2.2 zd)
          ((restore a y.1.1 za, restore b y.1.2 zb), restore d y.2.2 zd) := by
  unfold reductionMask traceC
  apply Finset.sum_congr rfl
  intro za _
  apply Finset.sum_congr rfl
  intro zb _
  exact Finset.sum_comm

/-- A reduction omitting D already has the trace over D as its inner sum. -/
theorem reductionMask_traceD [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a b c : Bool) (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (x y : MaskBasis a b c false A B C D) :
    reductionMask a b c false W x y =
      ∑ za : Dropped a A, ∑ zb : Dropped b B, ∑ zc : Dropped c C,
        traceD W ((restore a x.1.1 za, restore b x.1.2 zb), restore c x.2.1 zc)
          ((restore a y.1.1 za, restore b y.1.2 zb), restore c y.2.1 zc) := rfl

theorem reductionMask_eq_of_traceA_eq [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W V : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (h : traceA W = traceA V) (b c d : Bool) :
    reductionMask false b c d W = reductionMask false b c d V := by
  ext x y
  rw [reductionMask_traceA, reductionMask_traceA, h]

theorem reductionMask_eq_of_traceB_eq [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W V : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (h : traceB W = traceB V) (a c d : Bool) :
    reductionMask a false c d W = reductionMask a false c d V := by
  ext x y
  rw [reductionMask_traceB, reductionMask_traceB, h]

theorem reductionMask_eq_of_traceC_eq [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W V : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (h : traceC W = traceC V) (a b d : Bool) :
    reductionMask a b false d W = reductionMask a b false d V := by
  ext x y
  rw [reductionMask_traceC, reductionMask_traceC, h]

theorem reductionMask_eq_of_traceD_eq [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W V : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (h : traceD W = traceD V) (a b c : Bool) :
    reductionMask a b c false W = reductionMask a b c false V := by
  ext x y
  rw [reductionMask_traceD, reductionMask_traceD, h]

/-- Every retention mask missing at least one party is determined by one of
the actual three-party reductions. -/
theorem reductionMask_eq_of_missing [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W V : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (hA : traceA W = traceA V) (hB : traceB W = traceB V)
    (hC : traceC W = traceC V) (hD : traceD W = traceD V)
    (a b c d : Bool) (hmissing : a = false ∨ b = false ∨ c = false ∨ d = false) :
    reductionMask a b c d W = reductionMask a b c d V := by
  rcases hmissing with ha | hb | hc | hd
  · subst a
    exact reductionMask_eq_of_traceA_eq W V hA b c d
  · subst b
    exact reductionMask_eq_of_traceB_eq W V hB a c d
  · subst c
    exact reductionMask_eq_of_traceC_eq W V hC a b d
  · subst d
    exact reductionMask_eq_of_traceD_eq W V hD a b c

/-- The retained basis of a subset of the four laboratories.  The party
indices 0,1,2,3 stand for A,B,C,D respectively. -/
abbrev Retained (S : Finset (Fin 4)) (A B C D : Type*) :=
  MaskBasis (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S)) A B C D

/-- Actual entrywise partial trace retaining exactly the specified subset. -/
def reduction [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (S : Finset (Fin 4)) (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ) :
    Matrix (Retained S A B C D) (Retained S A B C D) ℂ :=
  reductionMask (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S)) W

/-- Equality after discarding each single laboratory implies equality of the
actual reduced density matrices on every proper subset of all four parties.
The empty retained subset is included. -/
theorem all_proper_reductions_eq [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W V : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (hA : traceA W = traceA V) (hB : traceB W = traceB V)
    (hC : traceC W = traceC V) (hD : traceD W = traceD V) :
    ∀ S : Finset (Fin 4), S ≠ Finset.univ → reduction S W = reduction S V := by
  intro S hS
  have hex : ∃ i : Fin 4, i ∉ S := by
    by_contra hn
    apply hS
    apply Finset.eq_univ_iff_forall.mpr
    intro i
    by_contra hi
    exact hn ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  apply reductionMask_eq_of_missing W V hA hB hC hD
  fin_cases i
  · change (0 : Fin 4) ∉ S at hi
    exact Or.inl (by simp [hi])
  · change (1 : Fin 4) ∉ S at hi
    exact Or.inr (Or.inl (by simp [hi]))
  · change (2 : Fin 4) ∉ S at hi
    exact Or.inr (Or.inr (Or.inl (by simp [hi])))
  · change (3 : Fin 4) ∉ S at hi
    exact Or.inr (Or.inr (Or.inr (by simp [hi])))

end Extensions.ObservationFourPartyMarginals
