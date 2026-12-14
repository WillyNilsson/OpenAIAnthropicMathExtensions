import Extensions.BellFourierFilter
import Extensions.BellSymmetry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Actual independent Bell-sign blocks

Concatenation and repetition use explicit coordinate equivalences. The mass,
Walsh transform, Fourier budget and plus count are derived on those laws.
-/

noncomputable section

namespace Extensions.BellBlockLaws

open Finset BellWalsh BellFourierFilter

theorem plusCount_add_hammingWeight {n : ℕ} (s : Word n) :
    plusCount s + BellSymmetry.hammingWeight s = n := by
  rw [plusCount, BellSymmetry.hammingWeight_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, 1 := by
      apply Finset.sum_congr rfl
      intro i _
      cases s i <;> simp
    _ = n := by simp

theorem plusCount_eq_sub_hammingWeight {n : ℕ} (s : Word n) :
    plusCount s = n - BellSymmetry.hammingWeight s := by
  have h := plusCount_add_hammingWeight s
  omega

theorem plusCount_le {n : ℕ} (s : Word n) : plusCount s ≤ n := by
  have h := plusCount_add_hammingWeight s
  omega

def plusLevel {n : ℕ} (s : Word n) : Fin (n + 1) :=
  ⟨plusCount s, Nat.lt_succ_of_le (plusCount_le s)⟩

theorem plusLevel_eq_rev_level {n : ℕ} (s : Word n) :
    plusLevel s = (BellSymmetry.level s).rev := by
  apply Fin.ext
  simp [plusLevel, BellSymmetry.level, Fin.val_rev, plusCount_eq_sub_hammingWeight]

theorem plusMass_eq_sum_plusLevel {n : ℕ} (μ : Word n → ℝ) (j : Fin (n + 1)) :
    BellSymmetry.plusMass μ j = ∑ s, if plusLevel s = j then μ s else 0 := by
  simp only [BellSymmetry.plusMass, BellSymmetry.shellMass, BellSymmetry.shell,
    Finset.sum_filter, plusLevel_eq_rev_level]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply propext
  constructor
  · intro h
    rw [h, Fin.rev_rev]
  · intro h
    have hr := congrArg Fin.rev h
    simpa using hr

theorem plusMass_expectation {n : ℕ} (μ : Word n → ℝ) (f : Fin (n + 1) → ℝ) :
    ∑ j, BellSymmetry.plusMass μ j * f j = ∑ s, μ s * f (plusLevel s) := by
  simp only [plusMass_eq_sum_plusLevel, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp

def joinEquiv (n m : ℕ) : Word (n + m) ≃ Word n × Word m where
  toFun s := (fun i => s (Fin.castAdd m i), fun j => s (Fin.natAdd n j))
  invFun ab := Fin.addCases ab.1 ab.2
  left_inv := by
    intro s
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  right_inv := by
    intro ab
    apply Prod.ext <;> funext i <;> simp

def joinLaw {n m : ℕ} (μ : Word n → ℝ) (ν : Word m → ℝ) : Word (n + m) → ℝ :=
  fun s => μ ((joinEquiv n m s).1) * ν ((joinEquiv n m s).2)

theorem joinLaw_symm {n m : ℕ} (μ : Word n → ℝ) (ν : Word m → ℝ)
    (ab : Word n × Word m) :
    joinLaw μ ν ((joinEquiv n m).symm ab) = μ ab.1 * ν ab.2 := by
  simp [joinLaw]

theorem joinLaw_nonneg {n m : ℕ} {μ : Word n → ℝ} {ν : Word m → ℝ}
    (hμ : ∀ s, 0 ≤ μ s) (hν : ∀ s, 0 ≤ ν s) (s : Word (n + m)) :
    0 ≤ joinLaw μ ν s := mul_nonneg (hμ _) (hν _)

theorem joinLaw_mass {n m : ℕ} (μ : Word n → ℝ) (ν : Word m → ℝ) :
    ∑ s, joinLaw μ ν s = (∑ s, μ s) * (∑ t, ν t) := by
  calc
    _ = ∑ ab : Word n × Word m, μ ab.1 * ν ab.2 :=
      (joinEquiv n m).sum_comp (fun ab => μ ab.1 * ν ab.2)
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem joinLaw_normalized {n m : ℕ} {μ : Word n → ℝ} {ν : Word m → ℝ}
    (hμ : ∑ s, μ s = 1) (hν : ∑ t, ν t = 1) : ∑ s, joinLaw μ ν s = 1 := by
  rw [joinLaw_mass, hμ, hν, mul_one]

theorem character_join {n m : ℕ} (s u : Word (n + m)) :
    character s u =
      character ((joinEquiv n m s).1) ((joinEquiv n m u).1) *
        character ((joinEquiv n m s).2) ((joinEquiv n m u).2) := by
  exact Fin.prod_univ_add (fun i => bitCharacter (s i) (u i))

theorem plusCount_join {n m : ℕ} (s : Word (n + m)) :
    plusCount s = plusCount ((joinEquiv n m s).1) + plusCount ((joinEquiv n m s).2) := by
  exact Fin.sum_univ_add (fun i => if s i then (0 : ℕ) else 1)

theorem plusCount_join_symm {n m : ℕ} (ab : Word n × Word m) :
    plusCount ((joinEquiv n m).symm ab) = plusCount ab.1 + plusCount ab.2 := by
  rw [plusCount_join, Equiv.apply_symm_apply]

theorem transform_joinLaw {n m : ℕ} (μ : Word n → ℝ) (ν : Word m → ℝ)
    (u : Word (n + m)) :
    transform (joinLaw μ ν) u =
      transform μ ((joinEquiv n m u).1) * transform ν ((joinEquiv n m u).2) := by
  calc
    _ = ∑ s : Word (n + m),
        (μ ((joinEquiv n m s).1) *
          character ((joinEquiv n m s).1) ((joinEquiv n m u).1)) *
        (ν ((joinEquiv n m s).2) *
          character ((joinEquiv n m s).2) ((joinEquiv n m u).2)) := by
      unfold transform joinLaw
      apply Finset.sum_congr rfl
      intro s _
      rw [character_join]
      ring
    _ = ∑ ab : Word n × Word m,
        (μ ab.1 * character ab.1 ((joinEquiv n m u).1)) *
          (ν ab.2 * character ab.2 ((joinEquiv n m u).2)) :=
      (joinEquiv n m).sum_comp (fun ab =>
        (μ ab.1 * character ab.1 ((joinEquiv n m u).1)) *
          (ν ab.2 * character ab.2 ((joinEquiv n m u).2)))
    _ = _ := by simp only [transform, Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem budget_joinLaw {n m : ℕ} (μ : Word n → ℝ) (ν : Word m → ℝ) :
    fourierBudget (joinLaw μ ν) = fourierBudget μ * fourierBudget ν := by
  simp only [fourierBudget, transform_joinLaw, abs_mul]
  calc
    _ = ∑ ab : Word n × Word m, |transform μ ab.1| * |transform ν ab.2| :=
      (joinEquiv n m).sum_comp _
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

def blockEquiv (k m : ℕ) : Word (k * m) ≃ (Fin k → Word m) where
  toFun s i j := s (finProdFinEquiv (i, j))
  invFun a z := a ((finProdFinEquiv.symm z).1) ((finProdFinEquiv.symm z).2)
  left_inv := by
    intro s
    funext z
    change s ((finProdFinEquiv : Fin k × Fin m ≃ Fin (k * m))
      ((finProdFinEquiv : Fin k × Fin m ≃ Fin (k * m)).symm z)) = s z
    rw [Equiv.apply_symm_apply]
  right_inv := by
    intro a
    funext i j
    simp

def repeatLaw {m : ℕ} (μ : Word m → ℝ) (k : ℕ) : Word (k * m) → ℝ :=
  fun s => ∏ i : Fin k, μ (blockEquiv k m s i)

theorem repeatLaw_symm {m : ℕ} (μ : Word m → ℝ) (k : ℕ) (a : Fin k → Word m) :
    repeatLaw μ k ((blockEquiv k m).symm a) = ∏ i, μ (a i) := by
  simp [repeatLaw]

theorem repeatLaw_product_expectation {m : ℕ} (μ : Word m → ℝ) (k : ℕ)
    (f : Fin k → Word m → ℝ) :
    ∑ s, repeatLaw μ k s * ∏ i, f i (blockEquiv k m s i) =
      ∏ i, ∑ t, μ t * f i t := by
  calc
    _ = ∑ s : Word (k * m), ∏ i : Fin k,
        μ (blockEquiv k m s i) * f i (blockEquiv k m s i) := by
      simp only [repeatLaw, Finset.prod_mul_distrib]
    _ = ∑ a : Fin k → Word m, ∏ i, μ (a i) * f i (a i) :=
      (blockEquiv k m).sum_comp (fun a => ∏ i, μ (a i) * f i (a i))
    _ = _ := (Fintype.prod_sum (fun i t => μ t * f i t)).symm

theorem repeatLaw_nonneg {m : ℕ} {μ : Word m → ℝ}
    (hμ : ∀ s, 0 ≤ μ s) (k : ℕ) (s : Word (k * m)) :
    0 ≤ repeatLaw μ k s := Finset.prod_nonneg fun _ _ => hμ _

theorem repeatLaw_mass {m : ℕ} (μ : Word m → ℝ) (k : ℕ) :
    ∑ s, repeatLaw μ k s = (∑ t, μ t) ^ k := by
  calc
    _ = ∑ a : Fin k → Word m, ∏ i : Fin k, μ (a i) :=
      (blockEquiv k m).sum_comp _
    _ = ∏ _i : Fin k, ∑ t : Word m, μ t :=
      (Fintype.prod_sum (fun (_i : Fin k) (t : Word m) => μ t)).symm
    _ = _ := by simp

theorem repeatLaw_normalized {m : ℕ} {μ : Word m → ℝ}
    (hμ : ∑ t, μ t = 1) (k : ℕ) : ∑ s, repeatLaw μ k s = 1 := by
  rw [repeatLaw_mass, hμ, one_pow]

theorem character_block {k m : ℕ} (s u : Word (k * m)) :
    character s u = ∏ i : Fin k, character (blockEquiv k m s i) (blockEquiv k m u i) := by
  calc
    _ = ∏ ij : Fin k × Fin m,
        bitCharacter (s (finProdFinEquiv ij)) (u (finProdFinEquiv ij)) :=
      ((finProdFinEquiv : Fin k × Fin m ≃ Fin (k * m)).prod_comp _).symm
    _ = _ := by rw [Fintype.prod_prod_type]; rfl

theorem plusCount_block {k m : ℕ} (s : Word (k * m)) :
    plusCount s = ∑ i : Fin k, plusCount (blockEquiv k m s i) := by
  calc
    _ = ∑ ij : Fin k × Fin m,
        if s (finProdFinEquiv ij) then (0 : ℕ) else 1 :=
      ((finProdFinEquiv : Fin k × Fin m ≃ Fin (k * m)).sum_comp _).symm
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

theorem plusCount_block_symm {k m : ℕ} (a : Fin k → Word m) :
    plusCount ((blockEquiv k m).symm a) = ∑ i, plusCount (a i) := by
  rw [plusCount_block, Equiv.apply_symm_apply]

theorem transform_repeatLaw {m : ℕ} (μ : Word m → ℝ) (k : ℕ)
    (u : Word (k * m)) :
    transform (repeatLaw μ k) u = ∏ i : Fin k, transform μ (blockEquiv k m u i) := by
  calc
    _ = ∑ s : Word (k * m), ∏ i : Fin k,
        μ (blockEquiv k m s i) *
          character (blockEquiv k m s i) (blockEquiv k m u i) := by
      unfold transform repeatLaw
      simp only [character_block, Finset.prod_mul_distrib]
    _ = ∑ a : Fin k → Word m, ∏ i : Fin k,
        μ (a i) * character (a i) (blockEquiv k m u i) :=
      (blockEquiv k m).sum_comp (fun a =>
        ∏ i : Fin k, μ (a i) * character (a i) (blockEquiv k m u i))
    _ = _ := (Fintype.prod_sum
      (fun (i : Fin k) (t : Word m) => μ t * character t (blockEquiv k m u i))).symm

theorem budget_repeatLaw {m : ℕ} (μ : Word m → ℝ) (k : ℕ) :
    fourierBudget (repeatLaw μ k) = fourierBudget μ ^ k := by
  simp only [fourierBudget, transform_repeatLaw, Finset.abs_prod]
  calc
    _ = ∑ a : Fin k → Word m, ∏ i : Fin k, |transform μ (a i)| :=
      (blockEquiv k m).sum_comp _
    _ = ∏ _i : Fin k, ∑ t : Word m, |transform μ t| :=
      (Fintype.prod_sum (fun (_i : Fin k) (t : Word m) => |transform μ t|)).symm
    _ = _ := by simp

end Extensions.BellBlockLaws
