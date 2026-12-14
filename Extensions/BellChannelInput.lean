import Extensions.BellChannelCore

/-!
# Maximally entangled input projector

Finite-dimensional positivity, normalization, projector identity and the
partial-transpose swap formula for the resource state are proved here.
-/

noncomputable section

namespace Extensions
namespace BellChannelInput

open Matrix Finset BellCompletion BellChannelCore
open scoped MatrixOrder ComplexOrder ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

def bellVector : I × I → ℂ := fun p => if p.1 = p.2 then 1 else 0

def bell : Mat (I × I) :=
  ((Fintype.card I : ℝ)⁻¹) • Matrix.vecMulVec bellVector (star bellVector)

lemma bellVector_inner : (star (bellVector : I × I → ℂ)) ⬝ᵥ bellVector =
    (Fintype.card I : ℂ) := by
  simp only [dotProduct]
  rw [Fintype.sum_prod_type]
  simp [bellVector]

lemma bell_nonneg : 0 ≤ (bell : Mat (I × I)) := by
  exact ((Matrix.posSemidef_vecMulVec_self_star bellVector).smul
    (by positivity : (0 : ℝ) ≤ (Fintype.card I : ℝ)⁻¹)).nonneg

lemma bell_trace [Nonempty I] : (bell : Mat (I × I)).trace = 1 := by
  rw [bell, Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm, bellVector_inner]
  simp

lemma bell_idempotent [Nonempty I] :
    (bell : Mat (I × I)) * bell = bell := by
  let V : Mat (I × I) := Matrix.vecMulVec bellVector (star bellVector)
  have hV : V * V = (Fintype.card I : ℝ) • V := by
    dsimp [V]
    rw [Matrix.vecMulVec_mul_vecMulVec, bellVector_inner]
    ext p q
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply]
    simp [mul_left_comm]
  change ((Fintype.card I : ℝ)⁻¹ • V) * ((Fintype.card I : ℝ)⁻¹ • V) =
    (Fintype.card I : ℝ)⁻¹ • V
  rw [Matrix.smul_mul, Matrix.mul_smul, hV, smul_smul, smul_smul]
  congr 1
  have hd : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma one_sub_bell_nonneg [Nonempty I] : 0 ≤ (1 : Mat (I × I)) - bell := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self ((1 : Mat (I × I)) - bell)).nonneg
  have hherm : (bell : Mat (I × I)).IsHermitian := bell_nonneg.posSemidef.isHermitian
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hherm.eq,
    sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, bell_idempotent] at h
  convert h using 1
  abel

lemma bell_transpose : (bell : Mat (I × I))ᵀ = bell := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [bell, bellVector, Matrix.vecMulVec, Matrix.transpose_apply, mul_comm]
  split_ifs <;> rfl

/-- Partial transpose of the maximally entangled state is the scaled swap. -/
theorem bell_pt : Third.pt (bell : Mat (I × I)) =
    ((Fintype.card I : ℝ)⁻¹) • swap := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Third.pt, Matrix.of_apply, bell, Matrix.smul_apply,
    Matrix.vecMulVec_apply, bellVector, Pi.star_apply, swap, Prod.swap_prod_mk,
    Prod.mk.injEq]
  split_ifs <;> simp_all [eq_comm]

end BellChannelInput

end Extensions
