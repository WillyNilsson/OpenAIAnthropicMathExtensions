import Extensions.ObservationCodedWitness

/-!
# Open two-cycle contractions of the actual coded helper operators

The crossing moment tests use two C cycles and the crossing pairing at D.
Their helper contribution is the trace of a product of the open two-cycle
operators below. These definitions retain the actual flag/data matrices.
-/

open Matrix Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationCrossingMomentOperators

open ObservationCodedOperators ObservationCodedWitness

/-- Contract the two C indices in a two-copy cycle, leaving both D copies
open. This is a literal entry sum, not an assumed contraction value. -/
def pairTrace {C D : Type*} [Fintype C]
    (A : Matrix (C × D) (C × D) ℂ) : Matrix (D × D) (D × D) ℂ :=
  fun x y => ∑ c₀ : C, ∑ c₁ : C,
    A (c₀, x.1) (c₁, y.1) * A (c₁, x.2) (c₀, y.2)

theorem pairTrace_swap {C D : Type*} [Fintype C]
    (A : Matrix (C × D) (C × D) ℂ) (x y : D × D) :
    pairTrace A x.swap y.swap = pairTrace A x y := by
  unfold pairTrace
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c₀ _
  apply Finset.sum_congr rfl
  intro c₁ _
  exact mul_comm _ _

theorem pairTrace_one {C D : Type*} [Fintype C] [DecidableEq C]
    [DecidableEq D] :
    pairTrace (1 : Matrix (C × D) (C × D) ℂ) =
      (Fintype.card C : ℂ) • (1 : Matrix (D × D) (D × D) ℂ) := by
  ext x y
  rcases x with ⟨x₀, x₁⟩
  rcases y with ⟨y₀, y₁⟩
  by_cases h₀ : x₀ = y₀ <;> by_cases h₁ : x₁ = y₁ <;>
    simp [pairTrace, Matrix.one_apply, Prod.ext_iff, h₀, h₁]

/-- The scale of the actual C two-cycle at one raw coordinate. -/
def pairScale (t : Bool) (z : Bit) : ℂ :=
  if z = 0 then 4 else if t then 2 else 4

theorem pairTrace_localOperator (t : Bool) :
    pairTrace (localOperator t) =
      (if t then (2 : ℂ) else 4) • localOperator t := by
  cases t
  · ext x y
    rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
    rcases y with ⟨⟨e,f⟩,⟨g,h⟩⟩
    simp only [pairTrace, localOperator, localSwap, Bool.false_eq_true,
      if_false, Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq,
      Fintype.sum_prod_type]
    by_cases hea : e = a <;> by_cases hfb : f = b <;>
      by_cases hgc : g = c <;> by_cases hhd : h = d <;>
      simp [hea, hfb, hgc, hhd, mul_ite, ite_mul]
    norm_num [sum_bit]
    ring
  · ext x y
    rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
    rcases y with ⟨⟨e,f⟩,⟨g,h⟩⟩
    simp only [pairTrace, localOperator, localSwap, if_true,
      Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq, Fintype.sum_prod_type]
    by_cases hea : e = a <;> by_cases hgc : g = c <;>
      simp [hea, hgc, mul_ite, ite_mul]
    rcases bit_eq_zero_or_one b with rfl | rfl <;>
      rcases bit_eq_zero_or_one d with rfl | rfl <;>
      rcases bit_eq_zero_or_one f with rfl | rfl <;>
      rcases bit_eq_zero_or_one h with rfl | rfl <;>
      norm_num [sum_bit] <;> ring

theorem pairTrace_localPower (t : Bool) (z : Bit) :
    pairTrace (localPower t z) = pairScale t z • localPower t z := by
  rcases bit_eq_zero_or_one z with rfl | rfl
  · rw [localPower_zero, pairTrace_one]
    norm_num [pairScale, LocalHelper, ZMod.card]
  · rw [localPower_one, pairTrace_localOperator]
    norm_num [pairScale]

end Extensions.ObservationCrossingMomentOperators
