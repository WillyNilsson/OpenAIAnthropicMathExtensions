import Extensions.RepetitionCountPushforward
import Mathlib.Logic.Equiv.Prod

/-! Exact marginal laws when a finite iid word is restricted to a subset. -/

noncomputable section

namespace Extensions.RepetitionCountLaw

open Finset RepetitionClassical
open scoped Classical

variable {I A B C : Type*}

theorem fiberMass_precomp_equiv [Fintype A] [Fintype B]
    (p : B → ℝ) (f : B → C) (e : A ≃ B) (c : C) :
    fiberMass (fun a => p (e a)) (fun a => f (e a)) c = fiberMass p f c := by
  simp only [fiberMass, Finset.sum_filter]
  exact Equiv.sum_comp e (fun b => if f b = c then p b else 0)

theorem iid_split [Fintype I] (p : I → Prop) [DecidablePred p]
    (r : A → ℝ) (x : I → A) :
    iid r x = iid r (fun i : {i // p i} => x i.1) *
      iid r (fun i : {i // ¬p i} => x i.1) := by
  unfold iid productLaw
  exact (Fintype.prod_subtype_mul_prod_subtype p (fun i => r (x i))).symm

theorem iid_restriction_pushforward [Fintype I] [DecidableEq I] [Fintype A]
    (p : I → Prop) [DecidablePred p] (r : A → ℝ) (hr : IsProb r)
    (y : {i // p i} → A) :
    fiberMass (iid (I := I) r) (fun x (i : {i // p i}) => x i.1) y = iid r y := by
  let e : (I → A) ≃ (({i // p i} → A) × ({i // ¬p i} → A)) :=
    Equiv.piEquivPiSubtypeProd p (fun _ => A)
  have h₁ (z : ({i // p i} → A) × ({i // ¬p i} → A)) :
      (fun i : {i // p i} => e.symm z i.1) = z.1 :=
    congrArg Prod.fst (e.apply_symm_apply z)
  have h₂ (z : ({i // p i} → A) × ({i // ¬p i} → A)) :
      (fun i : {i // ¬p i} => e.symm z i.1) = z.2 :=
    congrArg Prod.snd (e.apply_symm_apply z)
  have hp (z : ({i // p i} → A) × ({i // ¬p i} → A)) :
      iid r (e.symm z) = iid r z.1 * iid r z.2 := by
    rw [iid_split p, h₁, h₂]
  rw [← fiberMass_precomp_equiv (iid r) (fun x (i : {i // p i}) => x i.1) e.symm y]
  simp_rw [hp]
  have hf : (fun z (i : {i // p i}) => e.symm z i.1) =
      (Prod.fst : (({i // p i} → A) × ({i // ¬p i} → A)) → ({i // p i} → A)) :=
    funext h₁
  rw [hf]
  calc
    _ = fiberMass (iid (I := {i // p i}) r) id y * ∑ z : {i // ¬p i} → A, iid r z :=
      fiberMass_prod (iid (I := {i // p i}) r) (iid (I := {i // ¬p i}) r) id y
    _ = _ := by
      rw [(iid_isProb (I := {i // ¬p i}) r hr).2, mul_one]
      exact fiberMass_equiv (iid (I := {i // p i}) r) (Equiv.refl _) y

theorem iid_restriction_count [Fintype I] [DecidableEq I] [Fintype A]
    (p : I → Prop) [DecidablePred p] (r : A → ℝ) (hr : IsProb r)
    (k : Counts (A := A) (Fintype.card {i // p i})) :
    fiberMass (iid (I := I) r) (fun x => wordCounts (fun i : {i // p i} => x i.1)) k =
      countLaw (iid (I := {i // p i}) r) k := by
  have he : fiberMass (iid (I := I) r) (fun x (i : {i // p i}) => x i.1) =
      iid (I := {i // p i}) r :=
    funext fun y => iid_restriction_pushforward p r hr y
  calc
    _ = fiberMass (fiberMass (iid (I := I) r) (fun x (i : {i // p i}) => x i.1))
        wordCounts k :=
      (fiberMass_comp (iid (I := I) r) (fun x (i : {i // p i}) => x i.1) wordCounts k).symm
    _ = _ := by rw [he]; rfl

end Extensions.RepetitionCountLaw
