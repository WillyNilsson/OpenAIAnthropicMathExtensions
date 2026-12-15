import Extensions.RepetitionCountDiagonal
import Extensions.RepetitionCountPushforward
import Extensions.RepetitionCountMultinomial
import Extensions.RepetitionCountParity

/-!
# Actual latent sampling of diagonal and residual pairs

An environment letter is `none` for a diagonal draw or `some (a,b)` for
a residual pair. Independent letters with law `r` supply the diagonal
outcomes. Their literal pushforward is exactly the original pair law.
-/

noncomputable section

namespace Extensions.RepetitionCountLaw

open Finset RepetitionClassical
open scoped Classical

variable {A P S : Type*}

def environment (c : ℝ) (ν : A × A → ℝ) : Option (A × A) → ℝ
  | none => c
  | some z => (1 - c) * ν z

theorem environment_isProb [Fintype A] (c : ℝ) (ν : A × A → ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hν : IsProb ν) : IsProb (environment c ν) := by
  refine ⟨fun z => ?_, ?_⟩
  · cases z with
    | none => exact hc
    | some z => exact mul_nonneg (sub_nonneg.mpr hc1) (hν.1 z)
  · simp only [Fintype.sum_option, environment, ← Finset.mul_sum, hν.2]
    ring

def outputPair (e : Option (A × A)) (d : A) : A × A := e.getD (d, d)

theorem diagonalLaw_fiber [Fintype A] (r : A → ℝ) (z : A × A) :
    fiberMass r (fun a => (a, a)) z = diagonalLaw r z := by
  rcases z with ⟨i, j⟩
  by_cases hij : i = j
  · subst j
    simp [fiberMass, Finset.sum_filter, diagonalLaw]
  · have hn (a : A) : (a, a) ≠ (i, j) := by
      intro h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      exact hij (h₁.symm.trans h₂)
    simp only [fiberMass, Finset.sum_filter, hn, if_false, Finset.sum_const_zero,
      diagonalLaw, if_neg hij]

def latentPairLaw (c : ℝ) (ν : A × A → ℝ) (r : A → ℝ)
    (z : Option (A × A) × A) : ℝ := environment c ν z.1 * r z.2

theorem latentPairLaw_isProb [Fintype A] (c : ℝ) (ν : A × A → ℝ) (r : A → ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hν : IsProb ν) (hr : IsProb r) :
    IsProb (latentPairLaw c ν r) := by
  have he := environment_isProb c ν hc hc1 hν
  refine ⟨fun z => mul_nonneg (he.1 z.1) (hr.1 z.2), ?_⟩
  simp only [latentPairLaw, Fintype.sum_prod_type, ← Finset.mul_sum, hr.2, mul_one]
  exact he.2

theorem latentPairLaw_pushforward [Fintype A]
    (c : ℝ) (ν : A × A → ℝ) (r : A → ℝ) (hr : IsProb r) (z : A × A) :
    fiberMass (latentPairLaw c ν r) (fun w => outputPair w.1 w.2) z =
      c * diagonalLaw r z + (1 - c) * ν z := by
  let : DecidableEq (A × A) := Classical.decEq _
  have hd : (∑ a, if (a, a) = z then c * r a else 0) = c * diagonalLaw r z := by
    rw [← diagonalLaw_fiber]
    simp only [fiberMass, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  have he (b : A × A) :
      (∑ a, if b = z then (1 - c) * ν b * r a else 0) =
        if b = z then (1 - c) * ν b else 0 := by
    split_ifs <;> simp only [← Finset.mul_sum, hr.2, mul_one, Finset.sum_const_zero]
  unfold outputPair Option.getD
  unfold fiberMass
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [latentPairLaw, environment]
  change ((∑ a : A, if (a, a) = z then c * r a else 0) +
    ∑ b : A × A, ∑ a : A, if b = z then (1 - c) * ν b * r a else 0) = _
  rw [hd]
  simp_rw [he]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem latentPairLaw_pushforward_original [Fintype A]
    (μ : A × A → ℝ) (r : A → ℝ) (hμ : IsProb μ) (hr : IsProb r) (z : A × A) :
    fiberMass (latentPairLaw (diagonalWeight μ) (residualPair μ r) r)
      (fun w => outputPair w.1 w.2) z = μ z := by
  rw [latentPairLaw_pushforward _ _ _ hr, diagonal_decomposition μ r hμ]

def pairWords : ((P → Option (A × A)) × (P → A)) ≃ (P → Option (A × A) × A) where
  toFun z i := (z.1 i, z.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv z := by cases z; rfl
  right_inv z := by funext i; exact Prod.eta (z i)

theorem iid_latentPairLaw [Fintype P]
    (c : ℝ) (ν : A × A → ℝ) (r : A → ℝ)
    (e : P → Option (A × A)) (d : P → A) :
    iid (latentPairLaw c ν r) (pairWords (e, d)) = iid (environment c ν) e * iid r d := by
  simp only [iid, productLaw, pairWords, Equiv.coe_fn_mk, latentPairLaw,
    Finset.prod_mul_distrib]

theorem iid_latentPairLaw_pushforward [Fintype P] [DecidableEq P] [Fintype A]
    (μ : A × A → ℝ) (r : A → ℝ) (hμ : IsProb μ) (hr : IsProb r) (x : P → A × A) :
    fiberMass (iid (I := P) (latentPairLaw (diagonalWeight μ) (residualPair μ r) r))
      (fun w i => outputPair (w i).1 (w i).2) x = iid μ x := by
  rw [iid_pushforward (latentPairLaw (diagonalWeight μ) (residualPair μ r) r)
    (fun w => outputPair w.1 w.2) x]
  congr 1
  funext z
  exact latentPairLaw_pushforward_original μ r hμ hr z

abbrev diagonalSites (e : P → Option (A × A)) := {i : P // e i = none}

def residualCount [Fintype P] (e : P → Option (A × A)) (a : A) : ℕ :=
  ∑ i, match e i with
    | none => 0
    | some z => (if z.1 = a then 1 else 0) + (if z.2 = a then 1 else 0)

theorem count_pairAssembly [Fintype P] [Fintype S]
    (x : P → A × A) (y : S → A) (a : A) :
    count (pairAssembly (x, y)) a =
      (∑ i, ((if (x i).1 = a then 1 else 0) + (if (x i).2 = a then 1 else 0))) +
        count y a := by
  unfold pairAssembly
  unfold count
  simp only [Finset.card_eq_sum_ones]
  rw [Finset.sum_filter]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Equiv.coe_fn_mk, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (if (x i).2 = a then 1 else 0) + (if (x i).1 = a then 1 else 0) =
    (if (x i).1 = a then 1 else 0) + (if (x i).2 = a then 1 else 0)
  omega

theorem count_diagonalSites [Fintype P]
    (e : P → Option (A × A)) (d : P → A) (a : A) :
    count (fun i : diagonalSites e => d i.1) a =
      ∑ i, if e i = none then (if d i = a then 1 else 0) else 0 := by
  unfold count
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have h := (Finset.sum_subtype (p := fun i => e i = none) (F := inferInstance)
    (univ.filter fun i => e i = none) (by simp)
    (fun i => if d i = a then 1 else 0)).symm
  rw [Finset.sum_filter] at h
  exact h

theorem count_latentAssembly [Fintype P] [Fintype S]
    (e : P → Option (A × A)) (d : P → A) (y : S → A) (a : A) :
    count (pairAssembly ((fun i => outputPair (e i) (d i)), y)) a =
      residualCount e a + 2 * count (fun i : diagonalSites e => d i.1) a + count y a := by
  rw [count_pairAssembly, count_diagonalSites]
  unfold residualCount
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold outputPair Option.getD
  cases he : e i with
  | none =>
    change ((if d i = a then 1 else 0) + (if d i = a then 1 else 0)) =
      0 + 2 * (if (none : Option (A × A)) = none then (if d i = a then 1 else 0) else 0)
    simp only [if_true, zero_add]
    omega
  | some z =>
    change ((if z.1 = a then 1 else 0) + (if z.2 = a then 1 else 0)) =
      ((if z.1 = a then 1 else 0) + (if z.2 = a then 1 else 0)) +
        2 * (if (some z : Option (A × A)) = none then (if d i = a then 1 else 0) else 0)
    simp

end Extensions.RepetitionCountLaw
