import Extensions.BellCompletion

/-!
# PPT dilution from the finite completion certificate

The reject output is constructed explicitly.  Its positivity, unit trace,
and the two partially transposed swap-sector inequalities are proved from
`BellCompletion.CompletionCertificate`.
-/

noncomputable section

namespace Extensions
namespace BellDilution

open Matrix Finset BellCompletion
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Maximally mixed state on the output space. -/
def white : Mat (I × I) :=
  ((Fintype.card (I × I) : ℝ)⁻¹) • (1 : Mat (I × I))

lemma white_nonneg : 0 ≤ (white : Mat (I × I)) := by
  exact (Matrix.PosSemidef.one.smul (by positivity :
    (0 : ℝ) ≤ (Fintype.card (I × I) : ℝ)⁻¹)).nonneg

lemma white_trace [Nonempty I] : Third.rt (white : Mat (I × I)) = 1 := by
  rw [white, rt_smul]
  have hcard : (Fintype.card (I × I) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [Third.rt, Matrix.trace_one, Complex.natCast_re]
  exact inv_mul_cancel₀ hcard

omit [Fintype I] in
lemma pt_one : Third.pt (1 : Mat (I × I)) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [Third.pt, Matrix.one_apply, Prod.ext_iff, eq_comm]

lemma white_pt : Third.pt (white : Mat (I × I)) = white := by
  rw [white, pt_smul, pt_one]

lemma rt_sub {J : Type} [Fintype J] (A B : Mat J) :
    Third.rt (A - B) = Third.rt A - Third.rt B := by
  simp [Third.rt, Matrix.trace_sub]

/-- The unnormalized reject operator before adding white noise. -/
def rejectSeed (Y T : Mat (I × I)) (M : ℝ) : Mat (I × I) :=
  (1 / (M ^ 2 - 1)) • (M • T - Y)

/-- The completed reject output of the two-outcome prepare channel. -/
def reject (Y T : Mat (I × I)) (M : ℝ) : Mat (I × I) :=
  rejectSeed Y T M + (1 - Third.rt (rejectSeed Y T M)) • white

/-- Exact positive, trace-one reject output together with both swap-sector
conditions for a completely PPT-preserving dilution channel. -/
theorem reject_conditions [Nonempty I] (Y T : Mat (I × I)) {M : ℝ}
    (hM : 1 < M) (hYtrace : Third.rt Y = 1)
    (hTtrace : Third.rt T ≤ M) (hdom : Y ≤ M • T)
    (hupper : 0 ≤ Third.pt T - Third.pt Y)
    (hlower : 0 ≤ Third.pt T + Third.pt Y) :
    0 ≤ reject Y T M ∧ Third.rt (reject Y T M) = 1 ∧
      0 ≤ (M - 1) • Third.pt (reject Y T M) + Third.pt Y ∧
      0 ≤ (M + 1) • Third.pt (reject Y T M) - Third.pt Y := by
  have hM0 : 0 ≤ M := by linarith
  have hden : 0 < M ^ 2 - 1 := by nlinarith
  have hplus : 0 < M + 1 := by linarith
  have hminus : 0 < M - 1 := by linarith
  have hZ : 0 ≤ rejectSeed Y T M :=
    ((Matrix.le_iff.mp hdom).smul (div_nonneg (by norm_num) (le_of_lt hden))).nonneg
  have hZtrace : Third.rt (rejectSeed Y T M) ≤ 1 := by
    rw [rejectSeed, rt_smul, rt_sub, rt_smul, hYtrace]
    have hh := mul_le_mul_of_nonneg_left hTtrace hM0
    rw [one_div_mul_eq_div, div_le_one hden]
    nlinarith
  have hfill : 0 ≤ 1 - Third.rt (rejectSeed Y T M) := sub_nonneg.mpr hZtrace
  have htau : 0 ≤ reject Y T M :=
    add_nonneg hZ (white_nonneg.posSemidef.smul hfill).nonneg
  have htauTrace : Third.rt (reject Y T M) = 1 := by
    rw [reject, rt_add, rt_smul, white_trace]
    ring
  have hc1 : (M - 1) * (1 / (M ^ 2 - 1)) * M = M / (M + 1) := by
    field_simp
    ring
  have hc2 : 1 - (M - 1) * (1 / (M ^ 2 - 1)) = M / (M + 1) := by
    field_simp
    ring
  have hc3 : (M + 1) * (1 / (M ^ 2 - 1)) * M = M / (M - 1) := by
    field_simp
    ring
  have hc4 : (M + 1) * (1 / (M ^ 2 - 1)) + 1 = M / (M - 1) := by
    field_simp
    ring
  have he1 : (M - 1) • Third.pt (rejectSeed Y T M) + Third.pt Y =
      (M / (M + 1)) • (Third.pt T + Third.pt Y) := by
    rw [rejectSeed, pt_smul, pt_sub, pt_smul]
    calc
      _ = ((M - 1) * (1 / (M ^ 2 - 1)) * M) • Third.pt T +
          (1 - (M - 1) * (1 / (M ^ 2 - 1))) • Third.pt Y := by module
      _ = _ := by rw [hc1, hc2, smul_add]
  have he2 : (M + 1) • Third.pt (rejectSeed Y T M) - Third.pt Y =
      (M / (M - 1)) • (Third.pt T - Third.pt Y) := by
    rw [rejectSeed, pt_smul, pt_sub, pt_smul]
    calc
      _ = ((M + 1) * (1 / (M ^ 2 - 1)) * M) • Third.pt T -
          ((M + 1) * (1 / (M ^ 2 - 1)) + 1) • Third.pt Y := by module
      _ = _ := by rw [hc3, hc4, smul_sub]
  refine ⟨htau, htauTrace, ?_, ?_⟩
  · have hh := add_nonneg
      (hlower.posSemidef.smul (div_nonneg hM0 (le_of_lt hplus))).nonneg
      (white_nonneg.posSemidef.smul (mul_nonneg (le_of_lt hminus) hfill)).nonneg
    rw [← he1] at hh
    convert hh using 1
    rw [reject, pt_add, pt_smul, white_pt]
    module
  · have hh := add_nonneg
      (hupper.posSemidef.smul (div_nonneg hM0 (le_of_lt hminus))).nonneg
      (white_nonneg.posSemidef.smul (mul_nonneg (le_of_lt hplus) hfill)).nonneg
    rw [← he2] at hh
    convert hh using 1
    rw [reject, pt_add, pt_smul, white_pt]
    module

theorem CompletionCertificate.dilution [Nonempty I]
    {C : Matrix I I ℝ} {M : ℝ}
    (h : CompletionCertificate C M) (hM : 1 < M) :
    ∃ tau : Mat (I × I), 0 ≤ tau ∧ Third.rt tau = 1 ∧
      0 ≤ (M - 1) • Third.pt tau + Third.pt h.state ∧
      0 ≤ (M + 1) • Third.pt tau - Third.pt h.state := by
  exact ⟨reject h.state h.cover M,
    reject_conditions h.state h.cover hM h.state_trace h.cover_trace
      h.domination h.pt_upper h.pt_lower⟩

end BellDilution

end Extensions
