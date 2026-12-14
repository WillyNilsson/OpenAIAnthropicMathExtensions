import Extensions.RepetitionCountLaw

/-!
# Exact pushforwards of finite product laws

These identities connect latent independent sampling constructions to
the probability of the actual output word, with no distributional axioms.
-/

noncomputable section

namespace Extensions.RepetitionCountLaw

open Finset RepetitionClassical
open scoped Classical

variable {I A B C : Type*}

theorem fiberMass_comp [Fintype A] [Fintype B]
    (p : A → ℝ) (f : A → B) (g : B → C) (c : C) :
    fiberMass (fiberMass p f) g c = fiberMass p (g ∘ f) c := by
  simp only [fiberMass, Finset.sum_filter]
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem fiberMass_prod [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (f : A → C) (c : C) :
    fiberMass (fun z : A × B => p z.1 * q z.2) (fun z => f z.1) c =
      fiberMass p f c * ∑ b, q b := by
  have he (a : A) (b : B) :
      (if f a = c then p a * q b else 0) = (if f a = c then p a else 0) * q b := by
    split_ifs <;> simp
  simp only [fiberMass, Finset.sum_filter, Fintype.sum_prod_type, he,
    ← Finset.mul_sum, ← Finset.sum_mul]

theorem fiberMass_equiv [Fintype A] [Fintype B]
    (p : A → ℝ) (e : A ≃ B) (b : B) : fiberMass p e b = p (e.symm b) := by
  simp only [fiberMass, Finset.sum_filter]
  rw [← Equiv.sum_comp e.symm]
  simp

theorem productLaw_pushforward [Fintype I] [DecidableEq I] [Fintype A]
    (p : I → A → ℝ) (f : I → A → B) (y : I → B) :
    fiberMass (productLaw p) (fun x i => f i (x i)) y =
      productLaw (fun i => fiberMass (p i) (f i)) y := by
  have he (x : I → A) :
      (if (fun i => f i (x i)) = y then ∏ i, p i (x i) else 0) =
        ∏ i, if f i (x i) = y i then p i (x i) else 0 := by
    by_cases h : (fun i => f i (x i)) = y
    · simp only [h, if_true]
      exact Finset.prod_congr rfl fun i _ => by rw [congrFun h i, if_pos rfl]
    · rw [if_neg h]
      have hn : ∃ i, f i (x i) ≠ y i := by
        by_contra h'
        push Not at h'
        exact h (funext h')
      obtain ⟨i, hi⟩ := hn
      symm
      exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)
  simp only [fiberMass, Finset.sum_filter, productLaw, he]
  exact (Fintype.prod_sum (fun i a => if f i a = y i then p i a else 0)).symm

theorem iid_pushforward [Fintype I] [DecidableEq I] [Fintype A]
    (p : A → ℝ) (f : A → B) (y : I → B) :
    fiberMass (iid (I := I) p) (fun x i => f (x i)) y =
      iid (I := I) (fiberMass p f) y := productLaw_pushforward (fun _ => p) (fun _ => f) y

theorem fiberMass_mono [Fintype A] (p q : A → ℝ) (f : A → B)
    (hpq : ∀ a, p a ≤ q a) (b : B) : fiberMass p f b ≤ fiberMass q f b :=
  Finset.sum_le_sum fun a _ => hpq a

end Extensions.RepetitionCountLaw
