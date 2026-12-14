import Extensions.BellProgramCompactness
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fin.Rev

/-!
# Permutation reduction of the finite Boolean Bell program

Coordinate averaging preserves mass and positivity, contracts the exact
Fourier budget, and does not increase error against an exchangeable target.
Consequently the finite program has a permutation-invariant minimizer.
-/

noncomputable section

namespace Extensions.BellSymmetry

open Finset BellWalsh BellProgramCompactness

variable {n : ℕ}

abbrev CoordinatePerm (n : ℕ) := Equiv.Perm (Fin n)

def relabel (π : CoordinatePerm n) (s : Word n) : Word n := fun i => s (π i)

def relabelEquiv (π : CoordinatePerm n) : Word n ≃ Word n where
  toFun := relabel π
  invFun := relabel π.symm
  left_inv := by intro s; funext i; simp [relabel]
  right_inv := by intro s; funext i; simp [relabel]

theorem relabel_comp (π τ : CoordinatePerm n) (s : Word n) :
    relabel π (relabel τ s) = relabel (τ * π) s := rfl

theorem sum_relabel {R : Type} [AddCommMonoid R]
    (π : CoordinatePerm n) (f : Word n → R) :
    ∑ s, f (relabel π s) = ∑ s, f s := (relabelEquiv π).sum_comp f

theorem character_relabel (π : CoordinatePerm n) (s u : Word n) :
    character (relabel π s) (relabel π u) = character s u := by
  exact Equiv.prod_comp π (fun i => bitCharacter (s i) (u i))

theorem transform_relabel (π : CoordinatePerm n) (q : Word n → ℝ) (u : Word n) :
    transform (fun s => q (relabel π s)) u = transform q (relabel π u) := by
  unfold transform
  calc
    ∑ s, q (relabel π s) * character s u =
        ∑ s, q (relabel π s) * character (relabel π s) (relabel π u) := by
      simp_rw [character_relabel]
    _ = ∑ s, q s * character s (relabel π u) :=
      sum_relabel π (fun s => q s * character s (relabel π u))

theorem budget_relabel (π : CoordinatePerm n) (q : Word n → ℝ) :
    fourierBudget (fun s => q (relabel π s)) = fourierBudget q := by
  simp only [fourierBudget, transform_relabel]
  exact sum_relabel π (fun u => |transform q u|)

def groupSize (n : ℕ) : ℝ := Fintype.card (CoordinatePerm n)

theorem groupSize_pos (n : ℕ) : 0 < groupSize n := by
  change (0 : ℝ) < Fintype.card (CoordinatePerm n)
  exact_mod_cast Fintype.card_pos (α := CoordinatePerm n)

/-- Uniform average over all coordinate permutations. -/
def average (q : Word n → ℝ) (s : Word n) : ℝ :=
  (groupSize n)⁻¹ * ∑ π : CoordinatePerm n, q (relabel π s)

def exchangeable (q : Word n → ℝ) : Prop :=
  ∀ (π : CoordinatePerm n) s, q (relabel π s) = q s

theorem average_exchangeable (q : Word n → ℝ) : exchangeable (average q) := by
  intro π s
  simp only [average, relabel_comp]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun τ => q (relabel τ s))

theorem average_nonneg (q : Word n → ℝ) (hq : ∀ s, 0 ≤ q s) (s : Word n) :
    0 ≤ average q s := by
  exact mul_nonneg (inv_nonneg.mpr (groupSize_pos n).le)
    (Finset.sum_nonneg fun π _ => hq (relabel π s))

theorem average_mass (q : Word n → ℝ) : ∑ s, average q s = ∑ s, q s := by
  simp only [average, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum_relabel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (groupSize n)⁻¹ * (groupSize n * ∑ s, q s) = ∑ s, q s
  rw [← mul_assoc, inv_mul_cancel₀ (groupSize_pos n).ne', one_mul]

theorem average_sub (p q : Word n → ℝ) :
    average (fun s => p s - q s) = fun s => average p s - average q s := by
  funext s
  simp [average, Finset.sum_sub_distrib, mul_sub]

theorem average_fixed {p : Word n → ℝ} (hp : exchangeable p) : average p = p := by
  unfold exchangeable at hp
  funext s
  simp only [average, hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (groupSize n)⁻¹ * (groupSize n * p s) = p s
  rw [← mul_assoc, inv_mul_cancel₀ (groupSize_pos n).ne', one_mul]

theorem average_abs_le (q : Word n → ℝ) :
    ∑ s, |average q s| ≤ ∑ s, |q s| := by
  calc
    ∑ s, |average q s| ≤ ∑ s, average (fun t => |q t|) s := by
      apply Finset.sum_le_sum
      intro s _
      simp only [average, abs_mul, abs_of_nonneg (inv_nonneg.mpr (groupSize_pos n).le)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.mpr (groupSize_pos n).le)
    _ = ∑ s, |q s| := average_mass _

theorem transform_average (q : Word n → ℝ) :
    transform (average q) = average (transform q) := by
  funext u
  simp only [transform, average, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  exact transform_relabel π q u

theorem budget_average_le (q : Word n → ℝ) :
    fourierBudget (average q) ≤ fourierBudget q := by
  simpa only [fourierBudget, transform_average] using average_abs_le (transform q)

theorem average_feasible {M : ℝ} {q : Word n → ℝ} (hq : feasible M q) :
    feasible M (average q) := by
  refine ⟨average_nonneg q hq.1, ?_, (budget_average_le q).trans hq.2.2⟩
  rw [average_mass]
  exact hq.2.1

theorem error_average_le {P : Word n → ℝ} (hP : exchangeable P) (q : Word n → ℝ) :
    error P (average q) ≤ error P q := by
  have hl := average_abs_le (fun s => P s - q s)
  rw [average_sub, average_fixed hP] at hl
  simp only [error, average_mass]
  linarith

/-- An exchangeable target has a minimizing law invariant under every
coordinate permutation. The claim is for the literal Fourier-constrained
finite program, including mass loss in the error objective. -/
theorem exists_exchangeable_minimizer (P : Word n → ℝ) (hP : exchangeable P)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ q, feasible M q ∧ exchangeable q ∧
      ∀ r, feasible M r → error P q ≤ error P r := by
  obtain ⟨q,hq,hmin⟩ := exists_minimizer P M hM
  refine ⟨average q, average_feasible hq, average_exchangeable q, ?_⟩
  intro r hr
  exact (error_average_le hP q).trans (hmin r hr)

def ones (s : Word n) : Finset (Fin n) := univ.filter (fun i => s i = true)

def hammingWeight (s : Word n) : ℕ := (ones s).card

def supportEquiv (n : ℕ) : Word n ≃ Finset (Fin n) where
  toFun := ones
  invFun := fun A i => decide (i ∈ A)
  left_inv := by
    intro s
    funext i
    cases h : s i <;> simp [ones, h]
  right_inv := by intro A; ext i; simp [ones]

theorem hammingWeight_le (s : Word n) : hammingWeight s ≤ n := by
  simpa [hammingWeight] using (Finset.card_le_card (Finset.subset_univ (ones s)))

def level (s : Word n) : Fin (n+1) := ⟨hammingWeight s, Nat.lt_succ_of_le (hammingWeight_le s)⟩

theorem hammingWeight_relabel (π : CoordinatePerm n) (s : Word n) :
    hammingWeight (relabel π s) = hammingWeight s := by
  apply Finset.card_equiv π
  intro i
  change i ∈ ones (relabel π s) ↔ π i ∈ ones s
  simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem level_relabel (π : CoordinatePerm n) (s : Word n) :
    level (relabel π s) = level s := by
  apply Fin.ext
  exact hammingWeight_relabel π s

theorem exists_relabel_of_weight_eq (s t : Word n)
    (h : hammingWeight s = hammingWeight t) :
    ∃ π : CoordinatePerm n, relabel π s = t := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq (ones t) (ones s) h.symm
  refine ⟨π, ?_⟩
  funext i
  have hm : π i ∈ ones s ↔ i ∈ ones t := by
    rw [← hπ]
    simp
  change s (π i) = t i
  cases hs : s (π i) <;> cases ht : t i <;> simp_all [ones]

theorem exchangeable_eq_of_weight_eq {q : Word n → ℝ} (hq : exchangeable q)
    {s t : Word n} (h : hammingWeight s = hammingWeight t) : q s = q t := by
  obtain ⟨π,hπ⟩ := exists_relabel_of_weight_eq s t h
  rw [← hπ]
  exact (hq π s).symm

def shell (k : Fin (n+1)) : Finset (Word n) := univ.filter (fun s => level s = k)

theorem card_shell (k : Fin (n+1)) : (shell k).card = n.choose k := by
  let e : {s : Word n // level s = k} ≃ {A : Finset (Fin n) // A.card = k.val} :=
    (supportEquiv n).subtypeEquiv (fun s => by
      change level s = k ↔ hammingWeight s = k.val
      exact Fin.ext_iff)
  have h := Fintype.card_congr e
  simpa [Fintype.card_subtype, shell] using h

theorem card_shell_pos (k : Fin (n+1)) : 0 < (shell k).card := by
  rw [card_shell]
  exact Nat.choose_pos (Nat.le_of_lt_succ k.isLt)

theorem exists_level (k : Fin (n+1)) : ∃ s : Word n, level s = k := by
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (card_shell_pos k)
  exact ⟨s, (Finset.mem_filter.mp hs).2⟩

def representative (k : Fin (n+1)) : Word n := Classical.choose (exists_level k)

theorem level_representative (k : Fin (n+1)) : level (representative k) = k :=
  Classical.choose_spec (exists_level k)

theorem exchangeable_value {q : Word n → ℝ} (hq : exchangeable q) (s : Word n) :
    q s = q (representative (level s)) := by
  apply exchangeable_eq_of_weight_eq hq
  exact (congrArg Fin.val (level_representative (level s))).symm

theorem exchangeable_iff_radial (q : Word n → ℝ) :
    exchangeable q ↔ ∃ a : Fin (n+1) → ℝ, ∀ s, q s = a (level s) := by
  constructor
  · intro hq
    exact ⟨fun k => q (representative k), exchangeable_value hq⟩
  · rintro ⟨a,ha⟩ π s
    rw [ha, level_relabel, ha]

def shellMass (q : Word n → ℝ) (k : Fin (n+1)) : ℝ := ∑ s ∈ shell k, q s

theorem sum_by_level (f : Word n → ℝ) :
    ∑ s, f s = ∑ k : Fin (n+1), ∑ s ∈ shell k, f s := by
  symm
  simp only [shell, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem shellMass_sum (q : Word n → ℝ) : ∑ k, shellMass q k = ∑ s, q s := by
  exact (sum_by_level q).symm

theorem shellMass_eq {q : Word n → ℝ} (hq : exchangeable q) (k : Fin (n+1)) :
    shellMass q k = (n.choose k : ℝ) * q (representative k) := by
  unfold shellMass
  have he : ∀ s ∈ shell k, q s = q (representative k) := by
    intro s hs
    rw [exchangeable_value hq s, (Finset.mem_filter.mp hs).2]
  simp only [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, card_shell]

theorem law_of_shellMass {q : Word n → ℝ} (hq : exchangeable q) (s : Word n) :
    q s = shellMass q (level s) / (n.choose (level s) : ℝ) := by
  rw [shellMass_eq hq, exchangeable_value hq s]
  have hpos : (0 : ℝ) < n.choose (level s) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (level s).isLt)
  field_simp

theorem sum_radial {f : Word n → ℝ} (hf : exchangeable f) :
    ∑ s, f s = ∑ k : Fin (n+1), (n.choose k : ℝ) * f (representative k) := by
  rw [sum_by_level]
  exact Finset.sum_congr rfl (fun k _ => shellMass_eq hf k)

theorem shellMass_l1 {p q : Word n → ℝ} (hp : exchangeable p) (hq : exchangeable q) :
    ∑ s, |p s - q s| = ∑ k, |shellMass p k - shellMass q k| := by
  have he : exchangeable (fun s => |p s - q s|) := by
    intro π s
    change |p (relabel π s) - q (relabel π s)| = |p s - q s|
    rw [hp π s, hq π s]
  rw [sum_radial he]
  apply Finset.sum_congr rfl
  intro k _
  rw [shellMass_eq hp, shellMass_eq hq, ← mul_sub, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ n.choose k from Nat.cast_nonneg _)]

theorem error_shellMass {P q : Word n → ℝ} (hP : exchangeable P) (hq : exchangeable q) :
    error P q = ((∑ k, |shellMass P k - shellMass q k|) + 1 - ∑ k, shellMass q k) / 2 := by
  rw [error, shellMass_l1 hP hq, shellMass_sum]

theorem transform_exchangeable {q : Word n → ℝ} (hq : exchangeable q) :
    exchangeable (transform q) := by
  intro π u
  rw [← transform_relabel π q u]
  have he : (fun s => q (relabel π s)) = q := funext (hq π)
  rw [he]

/-- The exact shell-character matrix, before its binomial-sum evaluation. -/
def shellCharacter (k ℓ : Fin (n+1)) : ℝ :=
  ∑ s ∈ shell k, character s (representative ℓ)

def shellTransform (m : Fin (n+1) → ℝ) (ℓ : Fin (n+1)) : ℝ :=
  ∑ k, m k * shellCharacter k ℓ / (n.choose k : ℝ)

def shellBudget (m : Fin (n+1) → ℝ) : ℝ :=
  ∑ ℓ : Fin (n+1), (n.choose ℓ : ℝ) * |shellTransform m ℓ|

theorem transform_shellMass {q : Word n → ℝ} (hq : exchangeable q)
    (ℓ : Fin (n+1)) :
    transform q (representative ℓ) = shellTransform (shellMass q) ℓ := by
  rw [transform, sum_by_level]
  unfold shellTransform
  apply Finset.sum_congr rfl
  intro k _
  have he : ∀ s ∈ shell k, q s = q (representative k) := by
    intro s hs
    rw [exchangeable_value hq s, (Finset.mem_filter.mp hs).2]
  calc
    ∑ s ∈ shell k, q s * character s (representative ℓ) =
        q (representative k) * shellCharacter k ℓ := by
      simp only [shellCharacter, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s hs => by rw [he s hs])
    _ = shellMass q k * shellCharacter k ℓ / (n.choose k : ℝ) := by
      rw [shellMass_eq hq]
      have hpos : (0 : ℝ) < n.choose k := by
        exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
      field_simp

theorem budget_shellMass {q : Word n → ℝ} (hq : exchangeable q) :
    fourierBudget q = shellBudget (shellMass q) := by
  have ht := transform_exchangeable hq
  have he : exchangeable (fun u => |transform q u|) := by
    intro π u
    change |transform q (relabel π u)| = |transform q u|
    rw [ht π u]
  rw [fourierBudget, sum_radial he]
  simp only [shellBudget, transform_shellMass hq]

def lawFromMass (m : Fin (n+1) → ℝ) (s : Word n) : ℝ :=
  m (level s) / (n.choose (level s) : ℝ)

theorem lawFromMass_exchangeable (m : Fin (n+1) → ℝ) : exchangeable (lawFromMass m) := by
  intro π s
  simp only [lawFromMass, level_relabel]

theorem lawFromMass_shellMass {q : Word n → ℝ} (hq : exchangeable q) :
    lawFromMass (shellMass q) = q := by
  funext s
  exact (law_of_shellMass hq s).symm

theorem shellMass_lawFromMass (m : Fin (n+1) → ℝ) : shellMass (lawFromMass m) = m := by
  funext k
  rw [shellMass_eq (lawFromMass_exchangeable m)]
  simp only [lawFromMass, level_representative]
  have hpos : (0 : ℝ) < n.choose k := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  field_simp

theorem shellMass_nonneg {q : Word n → ℝ} (hq : ∀ s, 0 ≤ q s) (k : Fin (n+1)) :
    0 ≤ shellMass q k := Finset.sum_nonneg (fun s _ => hq s)

theorem lawFromMass_nonneg {m : Fin (n+1) → ℝ} (hm : ∀ k, 0 ≤ m k) (s : Word n) :
    0 ≤ lawFromMass m s := div_nonneg (hm _) (Nat.cast_nonneg _)

theorem lawFromMass_mass (m : Fin (n+1) → ℝ) : ∑ s, lawFromMass m s = ∑ k, m k := by
  rw [← shellMass_sum, shellMass_lawFromMass]

theorem lawFromMass_budget (m : Fin (n+1) → ℝ) :
    fourierBudget (lawFromMass m) = shellBudget m := by
  rw [budget_shellMass (lawFromMass_exchangeable m), shellMass_lawFromMass]

def shellFeasible (M : ℝ) (m : Fin (n+1) → ℝ) : Prop :=
  (∀ k, 0 ≤ m k) ∧ (∑ k, m k) ≤ 1 ∧ shellBudget m ≤ M

def shellError (p m : Fin (n+1) → ℝ) : ℝ :=
  ((∑ k, |p k - m k|) + 1 - ∑ k, m k) / 2

theorem lawFromMass_feasible_iff (M : ℝ) (m : Fin (n+1) → ℝ) :
    feasible M (lawFromMass m) ↔ shellFeasible M m := by
  constructor
  · intro hm
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have h := shellMass_nonneg hm.1 k
      rwa [shellMass_lawFromMass] at h
    · simpa only [lawFromMass_mass] using hm.2.1
    · simpa only [lawFromMass_budget] using hm.2.2
  · intro hm
    exact ⟨lawFromMass_nonneg hm.1, by simpa only [lawFromMass_mass] using hm.2.1,
      by simpa only [lawFromMass_budget] using hm.2.2⟩

theorem error_lawFromMass {P : Word n → ℝ} (hP : exchangeable P)
    (m : Fin (n+1) → ℝ) :
    error P (lawFromMass m) = shellError (shellMass P) m := by
  rw [error_shellMass hP (lawFromMass_exchangeable m), shellMass_lawFromMass]
  rfl

/-- The complete finite program has a minimizing law represented by only
`n+1` shell masses, with exact shell multiplicities and error normalization. -/
theorem exists_shell_minimizer (P : Word n → ℝ) (hP : exchangeable P)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ m : Fin (n+1) → ℝ, shellFeasible M m ∧
      (∀ r, feasible M r → shellError (shellMass P) m ≤ error P r) ∧
      feasible M (lawFromMass m) ∧
      error P (lawFromMass m) = shellError (shellMass P) m := by
  obtain ⟨q,hq,hs,hmin⟩ := exists_exchangeable_minimizer P hP M hM
  refine ⟨shellMass q, ?_, ?_, ?_, error_lawFromMass hP _⟩
  · apply (lawFromMass_feasible_iff _ _).mp
    rwa [lawFromMass_shellMass hs]
  · intro r hr
    have he := error_lawFromMass hP (shellMass q)
    rw [lawFromMass_shellMass hs] at he
    rw [← he]
    exact hmin r hr
  · rwa [lawFromMass_shellMass hs]

theorem hammingWeight_sum (s : Word n) :
    hammingWeight s = ∑ i, if s i = true then 1 else 0 := by
  simp only [hammingWeight, ones, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem hammingWeight_representative (k : Fin (n+1)) :
    hammingWeight (representative k) = k.val :=
  congrArg Fin.val (level_representative k)

/-- Generating function of the exact Boolean shell-character sums. -/
theorem character_generating (u : Word n) :
    ∑ s : Word n, Polynomial.C (character s u) * Polynomial.X ^ hammingWeight s =
      (1 - Polynomial.X : Polynomial ℝ) ^ hammingWeight u *
        (1 + Polynomial.X) ^ (n - hammingWeight u) := by
  let f : Fin n → Bool → Polynomial ℝ := fun i b =>
    Polynomial.C (bitCharacter b (u i)) * Polynomial.X ^ (if b = true then 1 else 0)
  have hp (s : Word n) :
      Polynomial.C (character s u) * Polynomial.X ^ hammingWeight s = ∏ i, f i (s i) := by
    simp only [f, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
      ← hammingWeight_sum, character]
  simp_rw [hp]
  rw [← Fintype.prod_sum f]
  have hb (i : Fin n) : ∑ b : Bool, f i b =
      if u i = true then 1 - Polynomial.X else 1 + Polynomial.X := by
    cases hu : u i <;> simp [f, hu, bitCharacter, sub_eq_add_neg, add_comm]
  simp_rw [hb]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  have hc : (univ.filter (fun i : Fin n => ¬ u i = true)).card = n - hammingWeight u := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => u i = true)
    change hammingWeight u + _ = _ at h
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [hc]
  rfl

theorem shellCharacter_eq_coeff (k ℓ : Fin (n+1)) :
    shellCharacter k ℓ =
      ((1 - Polynomial.X : Polynomial ℝ) ^ ℓ.val *
        (1 + Polynomial.X) ^ (n - ℓ.val)).coeff k.val := by
  rw [← hammingWeight_representative ℓ, ← character_generating]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    shellCharacter, shell, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  have he : level s = k ↔ k.val = hammingWeight s := by
    rw [Fin.ext_iff]
    exact eq_comm
  simp only [he]

theorem coeff_one_sub_X_pow (a j : ℕ) :
    ((1 - Polynomial.X : Polynomial ℝ) ^ a).coeff j =
      (-1 : ℝ) ^ j * (a.choose j : ℝ) := by
  have he : (1 - Polynomial.X : Polynomial ℝ) ^ a =
      ((1 + Polynomial.X) ^ a).comp (Polynomial.C (-1) * Polynomial.X) := by
    simp [Polynomial.pow_comp, Polynomial.add_comp, sub_eq_add_neg]
  rw [he, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_one_add_X_pow]
  ring

/-- The conventional binomial Krawtchouk entry with shell index `k`
and Fourier weight `ℓ`. -/
def krawtchouk (n k ℓ : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (-1 : ℝ) ^ j * (ℓ.choose j : ℝ) *
    ((n-ℓ).choose (k-j) : ℝ)

theorem shellCharacter_eq_krawtchouk (k ℓ : Fin (n+1)) :
    shellCharacter k ℓ = krawtchouk n k ℓ := by
  rw [shellCharacter_eq_coeff, Polynomial.coeff_mul]
  simp only [coeff_one_sub_X_pow, Polynomial.coeff_one_add_X_pow, krawtchouk]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (-1 : ℝ) ^ i * (ℓ.val.choose i : ℝ) * ((n-ℓ.val).choose j : ℝ)) k.val

/-- The exact weighted Krawtchouk budget, with shell masses normalized by
the input-shell binomial coefficient and multiplicity on Fourier shells. -/
theorem shellBudget_krawtchouk (m : Fin (n+1) → ℝ) :
    shellBudget m = ∑ ℓ : Fin (n+1), (n.choose ℓ : ℝ) *
      |∑ k : Fin (n+1), m k * krawtchouk n k ℓ / (n.choose k : ℝ)| := by
  simp only [shellBudget, shellTransform, shellCharacter_eq_krawtchouk]

theorem sum_shell_character (k : Fin (n+1)) (u : Word n) :
    ∑ s ∈ shell k, character s u = shellCharacter k (level u) := by
  have he : exchangeable (fun s : Word n => if level s = k then (1 : ℝ) else 0) := by
    intro π s
    simp only [level_relabel]
  have h := exchangeable_value (transform_exchangeable he) u
  simpa [transform, shellCharacter, shell, Finset.sum_filter, ite_mul] using h

theorem sum_shell_pair (k ℓ : Fin (n+1)) :
    ∑ s ∈ shell k, ∑ u ∈ shell ℓ, character s u =
      (n.choose k : ℝ) * shellCharacter ℓ k := by
  calc
    ∑ s ∈ shell k, ∑ u ∈ shell ℓ, character s u =
        ∑ s ∈ shell k, shellCharacter ℓ k := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsym : (∑ u ∈ shell ℓ, character s u) = ∑ u ∈ shell ℓ, character u s := by
        exact Finset.sum_congr rfl (fun u _ => character_symm s u)
      rw [hsym, sum_shell_character, (Finset.mem_filter.mp hs).2]
    _ = (n.choose k : ℝ) * shellCharacter ℓ k := by
      simp [card_shell]

theorem shellCharacter_duality (k ℓ : Fin (n+1)) :
    (n.choose ℓ : ℝ) * shellCharacter k ℓ =
      (n.choose k : ℝ) * shellCharacter ℓ k := by
  rw [← sum_shell_pair ℓ k, ← sum_shell_pair k ℓ, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  exact Finset.sum_congr rfl (fun u _ => character_symm u s)

theorem weighted_shellTransform (m : Fin (n+1) → ℝ) (ℓ : Fin (n+1)) :
    (n.choose ℓ : ℝ) * shellTransform m ℓ =
      ∑ k : Fin (n+1), m k * krawtchouk n ℓ k := by
  rw [shellTransform, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← shellCharacter_eq_krawtchouk]
  calc
    (n.choose ℓ : ℝ) * (m k * shellCharacter k ℓ / (n.choose k : ℝ)) =
        m k * ((n.choose ℓ : ℝ) * shellCharacter k ℓ) / (n.choose k : ℝ) := by ring
    _ = m k * ((n.choose k : ℝ) * shellCharacter ℓ k) / (n.choose k : ℝ) := by
      rw [shellCharacter_duality]
    _ = m k * shellCharacter ℓ k := by
      have hpos : (0 : ℝ) < n.choose k := by
        exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
      field_simp

/-- Equivalent unweighted Krawtchouk form. Our shell index counts minus
bits; replacing `k` by `n-j` gives the manuscript's plus-sign convention. -/
theorem shellBudget_unweighted_krawtchouk (m : Fin (n+1) → ℝ) :
    shellBudget m = ∑ ℓ : Fin (n+1),
      |∑ k : Fin (n+1), m k * krawtchouk n ℓ k| := by
  unfold shellBudget
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [← weighted_shellTransform, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ n.choose ℓ from Nat.cast_nonneg _)]

/-- Count law indexed by the number of plus signs, as in the manuscript. -/
def plusMass (q : Word n → ℝ) (j : Fin (n+1)) : ℝ := shellMass q j.rev

def plusKernel (r j : Fin (n+1)) : ℝ := krawtchouk n r (n-j.val)

theorem plusKernel_coeff (r j : Fin (n+1)) :
    plusKernel r j =
      ((1 + Polynomial.X : Polynomial ℝ) ^ j.val *
        (1 - Polynomial.X) ^ (n-j.val)).coeff r.val := by
  have hr : j.rev.val = n - j.val := by simp [Fin.val_rev]
  have hj : n - (n-j.val) = j.val := Nat.sub_sub_self (Nat.le_of_lt_succ j.isLt)
  rw [plusKernel, ← hr, ← shellCharacter_eq_krawtchouk, shellCharacter_eq_coeff, hr, hj,
    mul_comm]

/-- This is exactly the plus-count binomial matrix printed in the paper. -/
theorem plusKernel_binomial (r j : Fin (n+1)) :
    plusKernel r j = ∑ a ∈ Finset.range (r.val+1),
      (-1 : ℝ) ^ (r.val-a) * (j.val.choose a : ℝ) * ((n-j.val).choose (r.val-a) : ℝ) := by
  rw [plusKernel_coeff, Polynomial.coeff_mul]
  simp only [Polynomial.coeff_one_add_X_pow, coeff_one_sub_X_pow]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (j.val.choose a : ℝ) * ((-1 : ℝ) ^ b * ((n-j.val).choose b : ℝ))) r.val]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem plusMass_sum (q : Word n → ℝ) : ∑ j, plusMass q j = ∑ s, q s := by
  rw [← shellMass_sum]
  exact Equiv.sum_comp Fin.revPerm (shellMass q)

theorem plusMass_l1 {p q : Word n → ℝ} (hp : exchangeable p) (hq : exchangeable q) :
    ∑ s, |p s - q s| = ∑ j, |plusMass p j - plusMass q j| := by
  rw [shellMass_l1 hp hq]
  exact (Equiv.sum_comp Fin.revPerm (fun j => |shellMass p j - shellMass q j|)).symm

theorem error_plusMass {P q : Word n → ℝ} (hP : exchangeable P) (hq : exchangeable q) :
    error P q = ((∑ j, |plusMass P j - plusMass q j|) + 1 - ∑ j, plusMass q j) / 2 := by
  rw [error, plusMass_l1 hP hq, plusMass_sum]

theorem budget_plusMass {q : Word n → ℝ} (hq : exchangeable q) :
    fourierBudget q = ∑ r : Fin (n+1),
      |∑ j : Fin (n+1), plusMass q j * plusKernel r j| := by
  rw [budget_shellMass hq, shellBudget_unweighted_krawtchouk]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  have h := Equiv.sum_comp Fin.revPerm
    (fun j : Fin (n+1) => shellMass q j * krawtchouk n r j)
  simpa only [Fin.revPerm_apply, Fin.val_rev, Nat.add_sub_add_right,
    plusMass, plusKernel] using h.symm

theorem shellError_overlap (p m : Fin (n+1) → ℝ) (hp : ∑ j, p j = 1) :
    shellError p m = 1 - ∑ j, min (p j) (m j) := by
  have he (j : Fin (n+1)) : |p j - m j| = p j + m j - 2 * min (p j) (m j) := by
    rcases le_total (p j) (m j) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp only [shellError, he, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp]
  ring

theorem error_plusMass_overlap {P q : Word n → ℝ} (hP : exchangeable P)
    (hq : exchangeable q) (hPmass : ∑ s, P s = 1) :
    error P q = 1 - ∑ j, min (plusMass P j) (plusMass q j) := by
  rw [error_plusMass hP hq]
  exact shellError_overlap _ _ (by rwa [plusMass_sum])

def lawFromPlusMass (m : Fin (n+1) → ℝ) : Word n → ℝ :=
  lawFromMass (fun k => m k.rev)

theorem lawFromPlusMass_exchangeable (m : Fin (n+1) → ℝ) :
    exchangeable (lawFromPlusMass m) := lawFromMass_exchangeable _

theorem plusMass_lawFromPlusMass (m : Fin (n+1) → ℝ) : plusMass (lawFromPlusMass m) = m := by
  funext j
  simp [plusMass, lawFromPlusMass, shellMass_lawFromMass]

theorem lawFromPlusMass_plusMass {q : Word n → ℝ} (hq : exchangeable q) :
    lawFromPlusMass (plusMass q) = q := by
  have he : (fun k : Fin (n+1) => plusMass q k.rev) = shellMass q := by
    funext k
    simp [plusMass]
  rw [lawFromPlusMass, he, lawFromMass_shellMass hq]

def countBudget (m : Fin (n+1) → ℝ) : ℝ :=
  ∑ r : Fin (n+1), |∑ j : Fin (n+1), m j * plusKernel r j|

def countFeasible (M : ℝ) (m : Fin (n+1) → ℝ) : Prop :=
  (∀ j, 0 ≤ m j) ∧ (∑ j, m j) ≤ 1 ∧ countBudget m ≤ M

theorem lawFromPlusMass_mass (m : Fin (n+1) → ℝ) : ∑ s, lawFromPlusMass m s = ∑ j, m j := by
  rw [← plusMass_sum, plusMass_lawFromPlusMass]

theorem lawFromPlusMass_budget (m : Fin (n+1) → ℝ) :
    fourierBudget (lawFromPlusMass m) = countBudget m := by
  rw [budget_plusMass (lawFromPlusMass_exchangeable m), plusMass_lawFromPlusMass]
  rfl

theorem lawFromPlusMass_feasible_iff (M : ℝ) (m : Fin (n+1) → ℝ) :
    feasible M (lawFromPlusMass m) ↔ countFeasible M m := by
  constructor
  · intro hm
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have h := shellMass_nonneg hm.1 j.rev
      change 0 ≤ plusMass (lawFromPlusMass m) j at h
      rwa [plusMass_lawFromPlusMass] at h
    · simpa only [lawFromPlusMass_mass] using hm.2.1
    · simpa only [lawFromPlusMass_budget] using hm.2.2
  · intro hm
    refine ⟨lawFromMass_nonneg (fun k => hm.1 k.rev), ?_, ?_⟩
    · simpa only [lawFromPlusMass_mass] using hm.2.1
    · simpa only [lawFromPlusMass_budget] using hm.2.2

theorem error_lawFromPlusMass {P : Word n → ℝ} (hP : exchangeable P)
    (m : Fin (n+1) → ℝ) :
    error P (lawFromPlusMass m) = shellError (plusMass P) m := by
  rw [error_plusMass hP (lawFromPlusMass_exchangeable m), plusMass_lawFromPlusMass]
  rfl

/-- Exact reduction to the manuscript's `n+1` plus-count variables and
explicit Krawtchouk matrix. The resulting minimizer competes with every
feasible Boolean law, not only the permutation-invariant ones. -/
theorem exists_count_minimizer (P : Word n → ℝ) (hP : exchangeable P)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ m : Fin (n+1) → ℝ, countFeasible M m ∧
      (∀ q, feasible M q → shellError (plusMass P) m ≤ error P q) ∧
      feasible M (lawFromPlusMass m) ∧
      error P (lawFromPlusMass m) = shellError (plusMass P) m := by
  obtain ⟨q,hq,hs,hmin⟩ := exists_exchangeable_minimizer P hP M hM
  refine ⟨plusMass q, ?_, ?_, ?_, error_lawFromPlusMass hP _⟩
  · apply (lawFromPlusMass_feasible_iff _ _).mp
    rwa [lawFromPlusMass_plusMass hs]
  · intro r hr
    have he := error_lawFromPlusMass hP (plusMass q)
    rw [lawFromPlusMass_plusMass hs] at he
    rw [← he]
    exact hmin r hr
  · rwa [lawFromPlusMass_plusMass hs]

end Extensions.BellSymmetry
