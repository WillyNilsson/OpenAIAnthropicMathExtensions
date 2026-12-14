import Extensions.ObservationCrossingMomentTrace

/-!
# Orthogonal labels inside the actual open crossing contraction
-/

open Matrix Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationCrossingMomentBlocks

open ObservationCrossingMomentOperators ObservationCrossingMomentTrace

def leftReindex {C C' D : Type*} (e : C ≃ C')
    (A : Matrix (C × D) (C × D) ℂ) : Matrix (C' × D) (C' × D) ℂ :=
  Matrix.reindex (Equiv.prodCongr e (Equiv.refl D))
    (Equiv.prodCongr e (Equiv.refl D)) A

theorem pairTraceWith_reindexLeft {C C' D : Type*} [Fintype C] [Fintype C']
    (e : C ≃ C') (A B : Matrix (C × D) (C × D) ℂ) :
    pairTraceWith (leftReindex e A) (leftReindex e B) = pairTraceWith A B := by
  ext x y
  change (∑ c₀ : C', ∑ c₁ : C',
    A (e.symm c₀,x.1) (e.symm c₁,y.1) *
      B (e.symm c₁,x.2) (e.symm c₀,y.2)) =
    ∑ c₀ : C, ∑ c₁ : C,
      A (c₀,x.1) (c₁,y.1) * B (c₁,x.2) (c₀,y.2)
  apply Fintype.sum_equiv e.symm
  intro c₀
  exact Equiv.sum_comp e.symm
    (fun c₁ => A (e.symm c₀,x.1) (c₁,y.1) * B (c₁,x.2) (e.symm c₀,y.2))

def cycleLabelBlock {L C D : Type*} (p : L → ℂ)
    (A : L → Matrix (C × D) (C × D) ℂ) :
    Matrix ((L × C) × D) ((L × C) × D) ℂ :=
  fun x y => if x.1.1 = y.1.1 then
    p x.1.1 * A x.1.1 (x.1.2,x.2) (y.1.2,y.2) else 0

/-- A two-cycle uses one literal label twice, so different supplied label
weights occur as their product. The core matrix is unchanged. -/
theorem pairTraceWith_labelBlock {L C D : Type*} [Fintype L] [Fintype C]
    (p q : L → ℂ) (A : L → Matrix (C × D) (C × D) ℂ) :
    pairTraceWith (cycleLabelBlock p A) (cycleLabelBlock q A) =
      ∑ l, (p l * q l) • pairTrace (A l) := by
  ext x y
  simp only [pairTraceWith, cycleLabelBlock, Fintype.sum_prod_type,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pairTrace]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro c₀ _
  simp only [Finset.sum_ite_eq', mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro c₁ _
  ring

end Extensions.ObservationCrossingMomentBlocks
