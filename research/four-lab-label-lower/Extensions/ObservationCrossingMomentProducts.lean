import Extensions.ObservationCrossingMomentOperators

/-!
# Coordinate products in the crossing-moment test

The two-cycle contraction is taken on actual coded helper matrices. Its
trace factorization reduces to the literal raw-coordinate calculation.
-/

open Matrix Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationCrossingMomentProducts

open ObservationCodedOperators ObservationCodedWitness
open ObservationCrossingMomentOperators

theorem pairTrace_helperProduct {J : Type*} [Fintype J]
    (A : J → Matrix (LocalHelper × LocalHelper) (LocalHelper × LocalHelper) ℂ) :
    pairTrace (helperProduct A) = helperProduct (fun j => pairTrace (A j)) := by
  ext x y
  change (∑ c₀ : Helper J, ∑ c₁ : Helper J,
      (∏ j, A j (c₀ j, x.1 j) (c₁ j, y.1 j)) *
        (∏ j, A j (c₁ j, x.2 j) (c₀ j, y.2 j))) =
    ∏ j, ∑ c₀ : LocalHelper, ∑ c₁ : LocalHelper,
      A j (c₀, x.1 j) (c₁, y.1 j) * A j (c₁, x.2 j) (c₀, y.2 j)
  calc
    _ = ∑ c : Helper J × Helper J,
        (∏ j, A j (c.1 j, x.1 j) (c.2 j, y.1 j)) *
          (∏ j, A j (c.2 j, x.2 j) (c.1 j, y.2 j)) :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ c : J → LocalHelper × LocalHelper,
        ∏ j, A j ((c j).1, x.1 j) ((c j).2, y.1 j) *
          A j ((c j).2, x.2 j) ((c j).1, y.2 j) := by
      rw [← Equiv.sum_comp
        (ObservationTensorBlocks.regroupCopies
          (I := J) (E := LocalHelper) (H := LocalHelper))]
      apply Finset.sum_congr rfl
      intro c _
      exact (Finset.prod_mul_distrib).symm
    _ = ∏ j, ∑ c : LocalHelper × LocalHelper,
        A j (c.1, x.1 j) (c.2, y.1 j) *
          A j (c.2, x.2 j) (c.1, y.2 j) := (Fintype.prod_sum (fun (j : J) (c : LocalHelper × LocalHelper) =>
      A j (c.1, x.1 j) (c.2, y.1 j) *
        A j (c.2, x.2 j) (c.1, y.2 j))).symm
    _ = _ := by simp only [Fintype.sum_prod_type]

theorem localOperator_trace (t : Bool) : Matrix.trace (localOperator t) = 0 := by
  cases t <;>
    norm_num [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
      sum_bit, localOperator, localSwap, sign]

theorem localOperator_mixed_trace :
    Matrix.trace (localOperator false * localOperator true) = 8 := by
  norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, sum_bit, localOperator, localSwap, sign]

theorem localOperator_mixed_trace_rev :
    Matrix.trace (localOperator true * localOperator false) = 8 := by
  rw [Matrix.trace_mul_comm, localOperator_mixed_trace]

/-- Exact raw-bit crossing coefficient. The D flag pairing forces the two
code bits to agree; an active swap reduces the coefficient by four. -/
theorem local_crossing_trace (t s : Bool) (a b : Bit) :
    Matrix.trace (pairTrace (localPower t a) * pairTrace (localPower s b)) =
      if a = b then (if a = 0 ∨ (t = false ∧ s = false) then 256 else 64) else 0 := by
  rw [pairTrace_localPower, pairTrace_localPower]
  rcases bit_eq_zero_or_one a with rfl | rfl <;>
    rcases bit_eq_zero_or_one b with rfl | rfl <;>
    cases t <;> cases s <;>
    norm_num [pairScale, localPower, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_smul, localOperator_mul_self,
      localOperator_trace, localOperator_mixed_trace, localOperator_mixed_trace_rev]

/-- Factorization of the literal helper trace across every raw coordinate. -/
theorem raw_crossing_trace {J : Type*} [Fintype J]
    (t s : Bool) (a b : Bits J) :
    Matrix.trace (pairTrace (rawMatrix t a) * pairTrace (rawMatrix s b)) =
      ∏ j, if a j = b j then
        (if a j = 0 ∨ (t = false ∧ s = false) then 256 else 64) else 0 := by
  change Matrix.trace (pairTrace (helperProduct (fun j => localPower t (a j))) *
    pairTrace (helperProduct (fun j => localPower s (b j)))) = _
  rw [pairTrace_helperProduct, pairTrace_helperProduct, ← helperProduct_mul,
    helperProduct_trace]
  apply Finset.prod_congr rfl
  intro j _
  exact local_crossing_trace t s (a j) (b j)

end Extensions.ObservationCrossingMomentProducts
