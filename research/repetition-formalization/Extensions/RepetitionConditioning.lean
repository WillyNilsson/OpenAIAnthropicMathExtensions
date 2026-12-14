import Extensions.RepetitionUniversal
import Extensions.RepetitionMarginal

/-!
# Actual quantum states conditioned on finite local measurement outcomes

The unnormalized conditional state is the literal partial trace against a
helper effect. Positivity is proved from its square-root instrument; finite
outcome normalization includes zero-probability branches.
-/

noncomputable section
namespace Extensions.RepetitionConditioning

open Matrix Finset ObservationPermutation
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {A B : Type} [Fintype A] [Fintype B]

theorem partialTrace_mul_lift (M : Matrix (A × B) (A × B) ℂ)
    (X : Matrix A A ℂ) :
    partialTrace (M * (X ⊗ₖ (1 : Matrix B B ℂ))) = partialTrace M * X := by
  ext a a'
  simp only [partialTrace, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

theorem partialTrace_pairing (M : Matrix (A × B) (A × B) ℂ)
    (X : Matrix A A ℂ) :
    (partialTrace M * X).trace = (M * (X ⊗ₖ (1 : Matrix B B ℂ))).trace := by
  rw [← partialTrace_mul_lift, RepetitionUniversal.partialTrace_trace]

/-- The state on A before normalization, conditioned on an effect on B. -/
def conditional (ρ : Matrix (A × B) (A × B) ℂ) (E : Matrix B B ℂ) : Matrix A A ℂ :=
  partialTrace (ρ * ((1 : Matrix A A ℂ) ⊗ₖ E))

/-- Exact Born-rule pairing, valid for arbitrary complex matrices. -/
theorem conditional_pairing (ρ : Matrix (A × B) (A × B) ℂ)
    (E : Matrix B B ℂ) (X : Matrix A A ℂ) :
    (conditional ρ E * X).trace = (ρ * (X ⊗ₖ E)).trace := by
  rw [conditional, partialTrace_pairing, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

theorem conditional_one (ρ : Matrix (A × B) (A × B) ℂ) :
    conditional ρ 1 = partialTrace ρ := by
  simp [conditional]

/-- The defining partial trace equals the actual square-root instrument. -/
theorem conditional_eq_sandwich (ρ : Matrix (A × B) (A × B) ℂ)
    (E : Matrix B B ℂ) (hE : 0 ≤ E) :
    conditional ρ E = partialTrace
      (((1 : Matrix A A ℂ) ⊗ₖ CFC.sqrt E) * ρ *
        ((1 : Matrix A A ℂ) ⊗ₖ CFC.sqrt E)ᴴ) := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  rw [conditional_pairing, partialTrace_pairing]
  have hs : (CFC.sqrt E).IsHermitian := (CFC.sqrt_nonneg E).posSemidef.isHermitian
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hs.eq]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm ((1 : Matrix A A ℂ) ⊗ₖ CFC.sqrt E)]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    CFC.sqrt_mul_sqrt_self E hE]

theorem conditional_nonneg (ρ : Matrix (A × B) (A × B) ℂ) (hρ : 0 ≤ ρ)
    (E : Matrix B B ℂ) (hE : 0 ≤ E) : 0 ≤ conditional ρ E := by
  rw [conditional_eq_sandwich ρ E hE]
  exact RepetitionUniversal.partialTrace_nonneg _
    (hρ.posSemidef.mul_mul_conjTranspose_same _).nonneg

theorem conditional_add (ρ : Matrix (A × B) (A × B) ℂ)
    (E F : Matrix B B ℂ) :
    conditional ρ (E + F) = conditional ρ E + conditional ρ F := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  simp only [Matrix.add_mul, Matrix.trace_add, conditional_pairing,
    Matrix.kronecker_add, Matrix.mul_add]

theorem conditional_smul (ρ : Matrix (A × B) (A × B) ℂ)
    (c : ℝ) (E : Matrix B B ℂ) : conditional ρ (c • E) = c • conditional ρ E := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  simp only [conditional_pairing, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.kronecker_smul, Matrix.mul_smul]

theorem conditional_sum {Z : Type} [Fintype Z]
    (ρ : Matrix (A × B) (A × B) ℂ) (E : Z → Matrix B B ℂ) :
    conditional ρ (∑ z, E z) = ∑ z, conditional ρ (E z) := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  have h (X : Matrix A A ℂ) : X ⊗ₖ (∑ z, E z) = ∑ z, X ⊗ₖ E z := by
    ext a b
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  simp only [conditional_pairing, Matrix.sum_mul, Matrix.trace_sum, h, Matrix.mul_sum]

theorem conditional_trace (ρ : Matrix (A × B) (A × B) ℂ)
    (E : Matrix B B ℂ) :
    (conditional ρ E).trace = (ρ * ((1 : Matrix A A ℂ) ⊗ₖ E)).trace :=
  RepetitionUniversal.partialTrace_trace _

omit [Fintype B] in
theorem trace_real (M : Matrix A A ℂ) (hM : M.IsHermitian) :
    (M.trace.re : ℂ) = M.trace := by
  apply Complex.conj_eq_iff_re.mp
  change star M.trace = M.trace
  rw [← Matrix.trace_conjTranspose, hM.eq]

omit [Fintype B] in
/-- A positive matrix with zero mass is actually zero. -/
theorem eq_zero_of_trace_zero (M : Matrix A A ℂ) (hM : 0 ≤ M)
    (ht : Third.rt M = 0) : M = 0 := by
  have hs : (CFC.sqrt M).IsHermitian := (CFC.sqrt_nonneg M).posSemidef.isHermitian
  have hsq : RepetitionPolar.hsSq (CFC.sqrt M) = 0 := by
    rw [RepetitionPolar.hsSq, hs.eq, CFC.sqrt_mul_sqrt_self M hM, ht]
  have hz := (RepetitionPolar.hsSq_eq_zero_iff (CFC.sqrt M)).mp hsq
  rw [← CFC.sqrt_mul_sqrt_self M hM, hz, Matrix.zero_mul]

omit [Fintype B] in
/-- Normalize a positive branch; choose a supplied density on null branches. -/
def normalize (M fallback : Matrix A A ℂ) : Matrix A A ℂ :=
  if Third.rt M = 0 then fallback else (Third.rt M)⁻¹ • M

omit [Fintype B] in
theorem normalize_nonneg (M fallback : Matrix A A ℂ)
    (hM : 0 ≤ M) (hf : 0 ≤ fallback) : 0 ≤ normalize M fallback := by
  unfold normalize
  split
  · exact hf
  · exact (hM.posSemidef.smul (inv_nonneg.mpr (Third.tr_nonneg hM))).nonneg

omit [Fintype B] in
theorem normalize_trace (M fallback : Matrix A A ℂ)
    (hM : 0 ≤ M) (hf : fallback.trace = 1) : (normalize M fallback).trace = 1 := by
  unfold normalize
  split
  · exact hf
  · rename_i hn
    rw [Matrix.trace_smul]
    change ((Third.rt M)⁻¹ : ℝ) • M.trace = 1
    rw [← trace_real M hM.posSemidef.isHermitian]
    change (((Third.rt M)⁻¹ : ℝ) : ℂ) * (Third.rt M : ℂ) = 1
    rw [Complex.ofReal_inv, inv_mul_cancel₀ (by exact_mod_cast hn)]

omit [Fintype B] in
theorem mass_smul_normalize (M fallback : Matrix A A ℂ)
    (hM : 0 ≤ M) : Third.rt M • normalize M fallback = M := by
  unfold normalize
  split
  · rename_i hzero
    rw [hzero, zero_smul, eq_zero_of_trace_zero M hM hzero]
  · rename_i hn
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- Complete local effects produce an actual probability distribution. -/
theorem conditional_weights {Z : Type} [Fintype Z]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : 0 ≤ ρ) (ht : ρ.trace = 1)
    (E : Z → Matrix B B ℂ) (hE : ∀ z, 0 ≤ E z) (hs : ∑ z, E z = 1) :
    (∀ z, 0 ≤ Third.rt (conditional ρ (E z))) ∧
      (∑ z, Third.rt (conditional ρ (E z))) = 1 := by
  refine ⟨fun z => Third.tr_nonneg (conditional_nonneg ρ hρ (E z) (hE z)), ?_⟩
  simp only [Third.rt, ← Complex.re_sum, ← Matrix.trace_sum,
    ← conditional_sum, hs, conditional_one, RepetitionUniversal.partialTrace_trace, ht,
    Complex.one_re]

/-- The probability-weighted normalized branches recover the actual marginal. -/
theorem conditional_barycenter {Z : Type} [Fintype Z]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : 0 ≤ ρ)
    (E : Z → Matrix B B ℂ) (hE : ∀ z, 0 ≤ E z) (hs : ∑ z, E z = 1)
    (fallback : Z → Matrix A A ℂ) :
    (∑ z, Third.rt (conditional ρ (E z)) •
      normalize (conditional ρ (E z)) (fallback z)) = partialTrace ρ := by
  simp only [mass_smul_normalize _ _ (conditional_nonneg ρ hρ _ (hE _)),
    ← conditional_sum, hs, conditional_one]

/-- Conditioning and local measurement obey the exact joint Born rule. -/
theorem normalized_conditional_pairing (ρ : Matrix (A × B) (A × B) ℂ)
    (hρ : 0 ≤ ρ) (E : Matrix B B ℂ) (hE : 0 ≤ E)
    (fallback X : Matrix A A ℂ) :
    Third.rt (conditional ρ E) * Third.rt (normalize (conditional ρ E) fallback * X) =
      Third.rt (ρ * (X ⊗ₖ E)) := by
  have h := congrArg (fun M : Matrix A A ℂ => Third.rt (M * X))
    (mass_smul_normalize (conditional ρ E) fallback (conditional_nonneg ρ hρ E hE))
  simpa only [Third.rt, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    conditional_pairing] using h

omit [Fintype B] in
/-- The full-rank reference density used only on null conditioning branches. -/
def maximallyMixed : Matrix A A ℂ := (Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ)

omit [Fintype B] in
theorem maximallyMixed_nonneg : 0 ≤ (maximallyMixed : Matrix A A ℂ) :=
  ((Matrix.PosSemidef.one (n := A) (R := ℂ)).smul
    (inv_nonneg.mpr (Nat.cast_nonneg _))).nonneg

omit [Fintype B] in
theorem maximallyMixed_trace [Nonempty A] : (maximallyMixed : Matrix A A ℂ).trace = 1 := by
  simp only [maximallyMixed, Matrix.trace_smul, Matrix.trace_one]
  change (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) * (Fintype.card A : ℂ) = 1
  rw [Complex.ofReal_inv]
  exact inv_mul_cancel₀ (by exact_mod_cast (ne_of_gt (Fintype.card_pos (α := A))))

omit [Fintype B] in
/-- Every actual effect between zero and identity tests a Hermitian error by
at most its trace norm. This includes coarse equal-outcome events. -/
theorem effect_error_le_traceNorm (M E : Matrix A A ℂ) (hM : M.IsHermitian)
    (hE : 0 ≤ E) (hE1 : E ≤ 1) :
    |Third.rt (E * M)| ≤ RepetitionMarginal.traceNorm M := by
  have hm : 0 ≤ CFC.abs M - M := by
    rw [CFC.abs_sub_self M hM]
    exact nsmul_nonneg (CFC.negPart_nonneg M) 2
  have hp : 0 ≤ CFC.abs M + M := by
    rw [CFC.abs_add_self M hM]
    exact nsmul_nonneg (CFC.posPart_nonneg M) 2
  have hu := Third.tr_mono hE (sub_nonneg.mp hm)
  have hl := Third.tr_mono hE hp
  have hb := Third.tr_mono (CFC.abs_nonneg M) hE1
  simp only [Third.rt, Matrix.mul_add, Matrix.trace_add, Matrix.mul_zero,
    Matrix.trace_zero, Complex.zero_re, Complex.add_re] at hl
  unfold Third.rt at hb
  rw [Matrix.mul_one, Matrix.trace_mul_comm] at hb
  change (E * CFC.abs M).trace.re ≤ RepetitionMarginal.traceNorm M at hb
  change (E * M).trace.re ≤ (E * CFC.abs M).trace.re at hu
  exact abs_le.mpr ⟨by change -RepetitionMarginal.traceNorm M ≤ (E * M).trace.re; linarith,
    hu.trans hb⟩

end Extensions.RepetitionConditioning
