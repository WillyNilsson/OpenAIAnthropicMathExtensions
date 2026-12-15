import Extensions.RepetitionPOVMCompare
import Extensions.RepetitionPairFace

/-! Finite site reindexing and parity-complete pair partitions for the type law. -/
noncomputable section
namespace Extensions.RepetitionTypeSites

open Finset RepetitionClassical RepetitionRelativeEntropy RepetitionCountLaw
open scoped Classical

section Reindex
variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]

/-- Pull back a literal record along an equivalence of its position sets. -/
def reindexWords (e : I ≃ J) : (J → A) ≃ (I → A) where
  toFun y := y ∘ e
  invFun x := x ∘ e.symm
  left_inv y := by funext j; simp
  right_inv x := by funext i; simp

omit [Fintype A] in
theorem iid_reindex (e : I ≃ J) (r : A → ℝ) (y : J → A) :
    iid r (y ∘ e) = iid r y := e.prod_comp (fun j => r (y j))

theorem kl_iid_reindex [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (r : A → ℝ) (q : (I → A) → ℝ) :
    kl (iid r) q = kl (iid r) (fun y : J → A => q (y ∘ e)) := by
  have h := (reindexWords (A := A) e).sum_comp (fun x : I → A =>
    iid r x * (Real.log (iid r x) - Real.log (q x)))
  simp only [reindexWords, Equiv.coe_fn_mk, iid_reindex] at h
  exact h.symm

omit [Fintype A] in
theorem supports_iid_reindex (e : I ≃ J) (r : A → ℝ) (q : (I → A) → ℝ)
    (hs : Supports (iid r) q) : Supports (iid r) (fun y : J → A => q (y ∘ e)) := by
  intro y hy
  apply hs (y ∘ e)
  rwa [iid_reindex]

omit [Fintype A] in
theorem count_reindex (e : I ≃ J) (y : J → A) (a : A) :
    count (y ∘ e) a = count y a := by
  simpa only [count, Finset.card_eq_sum_ones, Finset.sum_filter, Function.comp_apply] using
    e.sum_comp (fun j => if y j = a then (1:ℕ) else 0)

/-- Transport a histogram along an exact equivalence of its position sets. -/
def reindexCounts (e : I ≃ J) (k : Counts (A := A) (Fintype.card J)) :
    Counts (A := A) (Fintype.card I) :=
  ⟨k.1,k.2.trans (Fintype.card_congr e).symm⟩

theorem wordCounts_reindex_eq_iff (e : I ≃ J) (y : J → A)
    (k : Counts (A := A) (Fintype.card J)) :
    wordCounts (y ∘ e) = reindexCounts e k ↔ wordCounts y = k := by
  constructor
  · intro h
    apply Subtype.ext
    funext a
    have hc := congrFun (congrArg (fun t : Counts (A := A) (Fintype.card I) => t.1) h) a
    change count (y ∘ e) a = k.1 a at hc
    change count y a = k.1 a
    rwa [count_reindex] at hc
  · intro h
    apply Subtype.ext
    funext a
    have hc := congrFun (congrArg (fun t : Counts (A := A) (Fintype.card J) => t.1) h) a
    change count y a = k.1 a at hc
    change count (y ∘ e) a = k.1 a
    rwa [count_reindex]

/-- Exact histogram probabilities are preserved by the same literal site relabeling. -/
theorem countLaw_reindex [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (q : (I → A) → ℝ) (k : Counts (A := A) (Fintype.card J)) :
    countLaw q (reindexCounts e k) = countLaw (fun y : J → A => q (y ∘ e)) k := by
  have h := (reindexWords (A := A) e).sum_comp (fun x : I → A =>
    if wordCounts x = reindexCounts e k then q x else 0)
  simp only [reindexWords, Equiv.coe_fn_mk, wordCounts_reindex_eq_iff] at h
  simpa only [countLaw, fiberMass, Finset.sum_filter] using h.symm

end Reindex

/-- Every sufficiently long record has enough pairs and one of the two
bounded singleton lengths required by the parity correction. -/
theorem exists_pair_partition (s N₀ n : ℕ) (hn : 2*N₀+s ≤ n) :
    ∃ N f : ℕ, N₀ ≤ N ∧ (f = s ∨ f = s+1) ∧ 2*N+f = n := by
  refine ⟨(n-s)/2,s+(n-s)%2,?_,?_,?_⟩ <;> omega

/-- An exact equivalence between the implemented pair/singleton sites and
the conventional first n positions. -/
def pairSitesEquiv (N f n : ℕ) (h : 2*N+f = n) : PairSites (Fin N) (Fin f) ≃ Fin n :=
  Fintype.equivOfCardEq (by
    simp only [PairSites, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    omega)

/-- A real eventual additive bound extends over the finitely many earlier
indices by one nonnegative constant. -/
theorem uniform_bound_of_eventual (a : ℕ → ℝ) (r C : ℝ) (N₀ : ℕ)
    (h : ∀ n, N₀ ≤ n → a n ≤ (n:ℝ)*r+C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n, a n ≤ (n:ℝ)*r+C' := by
  let D := ∑ k ∈ range N₀, |a k - (k:ℝ)*r|
  have hD : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨max C 0+D,add_nonneg (le_max_right _ _) hD,?_⟩
  intro n
  by_cases hn : N₀ ≤ n
  · have hh := h n hn
    have hc := le_max_left C 0
    linarith
  · have hn' : n ∈ range N₀ := mem_range.mpr (lt_of_not_ge hn)
    have hh : |a n - (n:ℝ)*r| ≤ D :=
      single_le_sum (f := fun k => |a k - (k:ℝ)*r|)
        (fun k (_ : k ∈ range N₀) => abs_nonneg _) hn'
    have ha := le_abs_self (a n - (n:ℝ)*r)
    have hc := le_max_right C 0
    linarith

end Extensions.RepetitionTypeSites
