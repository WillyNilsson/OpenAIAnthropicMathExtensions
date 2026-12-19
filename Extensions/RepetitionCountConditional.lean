import Extensions.RepetitionCountLatent
import Extensions.RepetitionCountRestriction

/-!
# Exact conditioning on the residual-pair environment

The probability of a target histogram is an actual finite average over
environments. In each environment, the event specifying diagonal counts
and singleton counts is a subset of the target-count event.
-/

noncomputable section

namespace Extensions.RepetitionCountLaw

open Finset RepetitionClassical
open scoped Classical

variable {A B C P S : Type*}

theorem iid_nonneg [Fintype P] (r : A → ℝ) (hr : ∀ a, 0 ≤ r a) (x : P → A) :
    0 ≤ iid r x := Finset.prod_nonneg fun i _ => hr (x i)

theorem fiberMass_event_mono [Fintype A] (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (f : A → B) (g : A → C) (b : B) (c : C) (hfg : ∀ a, f a = b → g a = c) :
    fiberMass p f b ≤ fiberMass p g c := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact hfg a ha
  · intro a _ _
    exact hp a

section Laws
variable [Fintype P] [Fintype S] [Fintype A] [DecidableEq P] [DecidableEq S]

def singletonCompletion (u : A → ℝ) (x : P → A × A)
    (k : Counts (A := A) (Fintype.card (PairSites P S))) : ℝ :=
  fiberMass (iid (I := S) u) (fun y => wordCounts (pairAssembly (x, y))) k

def conditionalCount (r u : A → ℝ) (e : P → Option (A × A))
    (k : Counts (A := A) (Fintype.card (PairSites P S))) : ℝ :=
  ∑ d : P → A, iid r d * singletonCompletion u (fun i => outputPair (e i) (d i)) k

omit [DecidableEq P] in
theorem singletonCompletion_nonneg (u : A → ℝ) (hu : ∀ a, 0 ≤ u a)
    (x : P → A × A) (k : Counts (A := A) (Fintype.card (PairSites P S))) :
    0 ≤ singletonCompletion u x k :=
  fiberMass_nonneg _ _ (iid_nonneg u hu) _

theorem conditionalCount_nonneg (r u : A → ℝ) (hr : ∀ a, 0 ≤ r a)
    (hu : ∀ a, 0 ≤ u a) (e : P → Option (A × A))
    (k : Counts (A := A) (Fintype.card (PairSites P S))) :
    0 ≤ conditionalCount r u e k :=
  Finset.sum_nonneg fun d _ => mul_nonneg (iid_nonneg r hr d)
    (singletonCompletion_nonneg u hu _ k)

theorem countLaw_pairSingleton_as_sum (μ : A × A → ℝ) (u : A → ℝ)
    (k : Counts (A := A) (Fintype.card (PairSites P S))) :
    countLaw (pairSingleton (P := P) (S := S) μ u) k =
      ∑ x : P → A × A, iid μ x * singletonCompletion u x k := by
  have h := fiberMass_precomp_equiv (pairSource (P := P) (S := S) μ u)
    (fun z => wordCounts (pairAssembly z)) pairAssembly.symm k
  simp only [Equiv.apply_symm_apply] at h
  change countLaw (pairSingleton μ u) k = fiberMass (pairSource μ u)
    (fun z => wordCounts (pairAssembly z)) k at h
  rw [h]
  unfold fiberMass pairSource singletonCompletion
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  unfold fiberMass
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> simp

theorem countLaw_pairSingleton_environment (μ : A × A → ℝ) (r u : A → ℝ)
    (hμ : IsProb μ) (hr : IsProb r)
    (k : Counts (A := A) (Fintype.card (PairSites P S))) :
    countLaw (pairSingleton (P := P) (S := S) μ u) k =
      ∑ e : P → Option (A × A), iid (environment (diagonalWeight μ) (residualPair μ r)) e *
        conditionalCount r u e k := by
  let v := latentPairLaw (diagonalWeight μ) (residualPair μ r) r
  let f : (P → Option (A × A) × A) → (P → A × A) :=
    fun w i => outputPair (w i).1 (w i).2
  have hf : fiberMass (iid (I := P) v) f = iid (I := P) μ :=
    funext fun x => iid_latentPairLaw_pushforward μ r hμ hr x
  have h := expectation_fiber (iid (I := P) v) f (fun x => singletonCompletion u x k)
  rw [hf] at h
  rw [countLaw_pairSingleton_as_sum, ← h]
  unfold expectation
  rw [← Equiv.sum_comp pairWords]
  rw [Fintype.sum_prod_type]
  change (∑ e : P → Option (A × A), ∑ d : P → A,
    iid v (pairWords (e, d)) * singletonCompletion u (fun i => outputPair (e i) (d i)) k) = _
  simp only [v, iid_latentPairLaw, conditionalCount, Finset.mul_sum, mul_assoc]

omit [DecidableEq P] in
theorem singletonCompletion_ge (u : A → ℝ) (hu : ∀ a, 0 ≤ u a)
    (e : P → Option (A × A)) (d : P → A)
    (k : Counts (A := A) (Fintype.card (PairSites P S)))
    (l : Counts (A := A) (Fintype.card (diagonalSites e)))
    (a : Counts (A := A) (Fintype.card S))
    (hl : wordCounts (fun i : diagonalSites e => d i.1) = l)
    (hk : ∀ i, k.1 i = residualCount e i + 2 * l.1 i + a.1 i) :
    countLaw (iid (I := S) u) a ≤
      singletonCompletion u (fun i => outputPair (e i) (d i)) k := by
  apply fiberMass_event_mono _ (iid_nonneg u hu) wordCounts _ a k
  intro y hy
  apply Subtype.ext
  funext i
  change count (pairAssembly ((fun j => outputPair (e j) (d j)), y)) i = k.1 i
  rw [count_latentAssembly]
  have hd := congrFun (congrArg Subtype.val hl) i
  have ha := congrFun (congrArg Subtype.val hy) i
  change count (fun j : diagonalSites e => d j.1) i = l.1 i at hd
  change count y i = a.1 i at ha
  rw [hd, ha]
  exact (hk i).symm

theorem conditionalCount_ge (r u : A → ℝ) (hr : IsProb r) (hu : ∀ a, 0 ≤ u a)
    (e : P → Option (A × A))
    (k : Counts (A := A) (Fintype.card (PairSites P S)))
    (l : Counts (A := A) (Fintype.card (diagonalSites e)))
    (a : Counts (A := A) (Fintype.card S))
    (hk : ∀ i, k.1 i = residualCount e i + 2 * l.1 i + a.1 i) :
    countLaw (iid (I := diagonalSites e) r) l * countLaw (iid (I := S) u) a ≤
      conditionalCount r u e k := by
  have hrst := iid_restriction_count (fun i => e i = none) r hr l
  rw [← hrst, fiberMass, Finset.sum_mul]
  calc
    _ ≤ ∑ d ∈ univ.filter (fun d : P → A =>
        wordCounts (fun i : diagonalSites e => d i.1) = l),
        iid r d * singletonCompletion u (fun i => outputPair (e i) (d i)) k := by
      apply Finset.sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left
        (singletonCompletion_ge u hu e d k l a (Finset.mem_filter.mp hd).2 hk)
        (iid_nonneg r hr.1 d)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun d _ _ => mul_nonneg (iid_nonneg r hr.1 d) (singletonCompletion_nonneg u hu _ k))

end Laws
end Extensions.RepetitionCountLaw
