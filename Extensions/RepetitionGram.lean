import Extensions.Third
import Mathlib.Tactic.FinCases

/-!
# Weighted Gram estimates for the repetition proof

The statements below concern actual finite complex matrices and their action
on vectors. They supply the weighted Hilbert--Schmidt/Gram step in the main
tensor argument, without assuming its conclusion or an operator-norm bound.
The selection and universal covariance constructions remain separate.
-/

noncomputable section
namespace Extensions.RepetitionGram

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {I O S : Type} [Fintype I] [Fintype O]

/-- Squared Euclidean vector norm, avoiding the default supremum norm on functions. -/
def vecSq (v : I → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

theorem vecSq_nonneg (v : I → ℂ) : 0 ≤ vecSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Real quadratic form of an actual complex matrix. -/
def qform (M : Matrix I I ℂ) (v : I → ℂ) : ℝ :=
  (star v ⬝ᵥ (M *ᵥ v)).re

theorem vecSq_eq_dot (v : I → ℂ) : vecSq v = (star v ⬝ᵥ v).re := by
  simp only [vecSq, dotProduct, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.sq_norm, Complex.normSq_apply]

theorem qform_adjoint_mul (A : Matrix O I ℂ) (v : I → ℂ) :
    qform (Aᴴ * A) v = vecSq (A *ᵥ v) := by
  rw [vecSq_eq_dot, qform, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

theorem qform_nonneg (M : Matrix I I ℂ) (hM : 0 ≤ M) (v : I → ℂ) :
    0 ≤ qform M v := hM.posSemidef.re_dotProduct_nonneg v

/-- The Hilbert--Schmidt bound for an actual matrix-vector product. -/
theorem apply_le_hilbertSchmidt (A : Matrix O I ℂ) (v : I → ℂ) :
    vecSq (A *ᵥ v) ≤ Third.rt (A * Aᴴ) * vecSq v := by
  rw [vecSq, Third.rt_sq, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h := norm_sum_le (univ : Finset I) (fun j => A i j * v j)
  simp only [norm_mul] at h
  change ‖∑ j, A i j * v j‖ ^ 2 ≤ _
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- A weight factor and an actual right inverse give the weighted bound. -/
theorem weighted_factor [DecidableEq I]
    (A : Matrix O I ℂ) (R S : Matrix I I ℂ) (v : I → ℂ)
    (hRS : R * S = 1) :
    vecSq (A *ᵥ v) ≤ vecSq (S *ᵥ v) *
      Third.rt ((R * Rᴴ) * (Aᴴ * A)) := by
  have hact : (A * R) *ᵥ (S *ᵥ v) = A *ᵥ v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hRS, Matrix.mul_one]
  have htrace : Third.rt ((A * R) * (A * R)ᴴ) =
      Third.rt ((R * Rᴴ) * (Aᴴ * A)) := by
    change ((A * R) * (A * R)ᴴ).trace.re = _
    rw [Matrix.conjTranspose_mul]
    have he : (A * R) * (Rᴴ * Aᴴ) = A * (R * Rᴴ) * Aᴴ := by
      simp only [Matrix.mul_assoc]
    rw [he, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    rfl
  have h := apply_le_hilbertSchmidt (A * R) (S *ᵥ v)
  rw [hact, htrace, mul_comm] at h
  exact h

/-- The ordinary inverse is constructed by mathlib's nonsingular inverse. -/
theorem weighted_inverse [DecidableEq I]
    (A : Matrix O I ℂ) (R : Matrix I I ℂ) (v : I → ℂ)
    (hR : IsUnit R.det) :
    vecSq (A *ᵥ v) ≤ vecSq (R⁻¹ *ᵥ v) *
      Third.rt ((R * Rᴴ) * (Aᴴ * A)) :=
  weighted_factor A R R⁻¹ v (Matrix.mul_nonsing_inv R hR)

/-- The exact weighted Hilbert--Schmidt estimate for any positive definite
weight, with its actual inverse and quadratic form. -/
theorem weighted_posDef [DecidableEq I]
    (A : Matrix O I ℂ) (J : Matrix I I ℂ) (v : I → ℂ)
    (hJ : J.PosDef) :
    vecSq (A *ᵥ v) ≤ qform J⁻¹ v * Third.rt (J * (Aᴴ * A)) := by
  let R := CFC.sqrt J
  have hr : R.IsHermitian := (CFC.sqrt_nonneg J).posSemidef.isHermitian
  have hrr : R * R = J := CFC.sqrt_mul_sqrt_self J hJ.posSemidef.nonneg
  have hd : IsUnit R.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have he := congrArg Matrix.det hrr
    rw [Matrix.det_mul, hz, zero_mul] at he
    exact (Matrix.isUnit_iff_isUnit_det J |>.mp hJ.isUnit).ne_zero he.symm
  have hinv : R⁻¹ᴴ * R⁻¹ = J⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hr.eq, ← Matrix.mul_inv_rev, hrr]
  have h := weighted_inverse A R v hd
  rw [hr.eq, hrr, ← qform_adjoint_mul R⁻¹ v, hinv] at h
  exact h

/-- A finite family of maps, averaged as actual matrices. -/
def average [Fintype S] (V : S → Matrix O I ℂ) : Matrix O I ℂ :=
  (Fintype.card S : ℂ)⁻¹ • ∑ s, V s

omit [Fintype O] in
theorem average_apply [Fintype S] [Nonempty S]
    (V : S → Matrix O I ℂ) (v : I → ℂ) (w : O → ℂ)
    (h : ∀ s, V s *ᵥ v = w) : average V *ᵥ v = w := by
  classical
  have hsum : (∑ s, V s) *ᵥ v = ∑ s, V s *ᵥ v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul,
      Finset.sum_apply]
    rw [Finset.sum_comm]
  have hc : (Fintype.card S : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [average, Matrix.smul_mulVec, hsum]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ext i
  simp [hc]

/-- Exact expansion of the unnormalized Gram sum. -/
theorem gram_sum [Fintype S] (J : Matrix I I ℂ) (V : S → Matrix O I ℂ) :
    Third.rt (J * (∑ s, V s)ᴴ * ∑ s, V s) =
      ∑ s, ∑ t, Third.rt (J * (V s)ᴴ * V t) := by
  simp only [Matrix.conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul,
    Third.rt, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_comm

/-- The literal average has the expected double Gram expansion. -/
theorem gram_average [Fintype S] (J : Matrix I I ℂ) (V : S → Matrix O I ℂ) :
    Third.rt (J * (average V)ᴴ * average V) =
      (Fintype.card S : ℝ)⁻¹ ^ 2 *
        ∑ s, ∑ t, Third.rt (J * (V s)ᴴ * V t) := by
  have hscalar : star ((Fintype.card S : ℂ)⁻¹) = (Fintype.card S : ℂ)⁻¹ := by
    simp
  simp only [average, Matrix.conjTranspose_smul, hscalar,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [Third.rt, Matrix.trace_smul, smul_eq_mul]
  have hc : (Fintype.card S : ℂ)⁻¹ * (Fintype.card S : ℂ)⁻¹ =
      (((Fintype.card S : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change (Fintype.card S : ℝ)⁻¹ ^ 2 * Third.rt _ = _
  rw [gram_sum]

/-- The weighted averaged Gram inequality, with actual maps sharing one image. -/
theorem averaged_gram_factor [DecidableEq I] [Fintype S] [Nonempty S]
    (V : S → Matrix O I ℂ) (R T : Matrix I I ℂ)
    (v : I → ℂ) (w : O → ℂ) (hRT : R * T = 1)
    (himage : ∀ s, V s *ᵥ v = w) :
    vecSq w ≤ vecSq (T *ᵥ v) *
      ((Fintype.card S : ℝ)⁻¹ ^ 2 *
        ∑ s, ∑ t, Third.rt ((R * Rᴴ) * (V s)ᴴ * V t)) := by
  have h := weighted_factor (average V) R T v hRT
  rw [average_apply V v w himage, ← Matrix.mul_assoc, gram_average] at h
  exact h

/-- Manuscript equation `tn:gram`, stated for actual finite complex maps. -/
theorem averaged_gram [DecidableEq I] [Fintype S] [Nonempty S]
    (V : S → Matrix O I ℂ) (J : Matrix I I ℂ) (hJ : J.PosDef)
    (v : I → ℂ) (w : O → ℂ) (himage : ∀ s, V s *ᵥ v = w) :
    vecSq w ≤ qform J⁻¹ v *
      ((Fintype.card S : ℝ)⁻¹ ^ 2 *
        ∑ s, ∑ t, Third.rt (J * (V s)ᴴ * V t)) := by
  have h := weighted_posDef (average V) J v hJ
  rw [average_apply V v w himage, ← Matrix.mul_assoc, gram_average] at h
  exact h

private theorem pair_sum_bound [Fintype S] (g : S → S → ℝ)
    (d e : ℝ) (hd : ∀ s, g s s ≤ d) (he : ∀ s t, s ≠ t → g s t ≤ e) :
    (∑ s, ∑ t, g s t) ≤
      (Fintype.card S : ℝ) * (d + ((Fintype.card S : ℝ) - 1) * e) := by
  classical
  have hrow (s : S) : (∑ t, if s = t then d else e) =
      d + ((Fintype.card S : ℝ) - 1) * e := by
    have ht (t : S) : (if s = t then d else e) =
        e + if s = t then d - e else 0 := by split_ifs <;> ring
    simp_rw [ht]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  calc
    (∑ s, ∑ t, g s t) ≤ ∑ s, ∑ t, if s = t then d else e := by
      apply Finset.sum_le_sum
      intro s _
      apply Finset.sum_le_sum
      intro t _
      split_ifs with h
      · subst t; exact hd s
      · exact he s t h
    _ = _ := by simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Separate diagonal and off-diagonal estimates retain the exact finite
averaging factors. This is the finite Gram step before any limits. -/
theorem averaged_gram_bound [DecidableEq I] [Fintype S] [Nonempty S]
    (V : S → Matrix O I ℂ) (J : Matrix I I ℂ) (hJ : J.PosDef)
    (v : I → ℂ) (w : O → ℂ) (himage : ∀ s, V s *ᵥ v = w)
    (d e : ℝ)
    (hdiag : ∀ s, Third.rt (J * (V s)ᴴ * V s) ≤ d)
    (hoff : ∀ s t, s ≠ t → Third.rt (J * (V s)ᴴ * V t) ≤ e) :
    vecSq w ≤ qform J⁻¹ v *
      ((1 - (Fintype.card S : ℝ)⁻¹) * e + (Fintype.card S : ℝ)⁻¹ * d) := by
  have hq : 0 ≤ qform J⁻¹ v := qform_nonneg _ hJ.inv.posSemidef.nonneg v
  have hs := pair_sum_bound (fun s t => Third.rt (J * (V s)ᴴ * V t)) d e hdiag hoff
  have hc : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (averaged_gram V J hJ v w himage).trans
  apply mul_le_mul_of_nonneg_left _ hq
  calc
    (Fintype.card S : ℝ)⁻¹ ^ 2 * (∑ s, ∑ t, Third.rt (J * (V s)ᴴ * V t)) ≤
        (Fintype.card S : ℝ)⁻¹ ^ 2 *
          ((Fintype.card S : ℝ) * (d + ((Fintype.card S : ℝ) - 1) * e)) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by field_simp; ring

#print axioms weighted_posDef
#print axioms averaged_gram
#print axioms averaged_gram_bound

end Extensions.RepetitionGram
