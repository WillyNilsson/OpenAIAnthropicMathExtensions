import Extensions.PPTDistillationFinite
import Extensions.BellSwapWitness

/-!
# Bell overlap from an actual partial-transpose majorant

This module reuses the operational finite Rains theorem and the generic
PSD-decomposition trace inequality from the quantum-completion project.
The input laboratory dimensions may differ. The channel is an actual
complex-linear map, completely positive at every finite ancilla, trace
preserving on every matrix, and completely positive after conjugation by
the input and output partial transposes.

The main bound takes the two concrete matrix inequalities `Q ± pt rho ≥ 0`.
It does not assume a fidelity bound, a trace-norm bound, an abstract
monotonicity axiom, or membership in an unspecified operational class.
Bell overlap is squared fidelity with the pure normalized Bell target.
-/

noncomputable section

namespace Extensions.ObservationPPTBound

open Matrix Finset BellCompletion BellChannelInput
open BellChannelRepresentation (CompletelyPositive)
open PPTDistillationChannel (transposeConjugate)
open PPTChannelDual (dual)
open scoped MatrixOrder ComplexOrder ComplexConjugate

variable {A B K : Type} [Fintype A] [Fintype B] [Fintype K]
  [DecidableEq A] [DecidableEq B] [DecidableEq K]

/-- A positive-minus-positive decomposition of the actual partial transpose
bounds the Bell overlap of every operational completely PPT-preserving
trace-preserving channel. -/
theorem bell_overlap_le_decomposition [Nonempty K]
    (F : Mat (A × B) →ₗ[ℂ] Mat (K × K))
    (hcp : CompletelyPositive F)
    (htp : ∀ X, (F X).trace = X.trace)
    (hppt : CompletelyPositive (transposeConjugate F))
    (rho P N : Mat (A × B))
    (hP : 0 ≤ P) (hN : 0 ≤ N) (hdecomp : Third.pt rho = P - N) :
    Third.rt ((bell : Mat (K × K)) * F rho) ≤
      (Third.rt P + Third.rt N) / (Fintype.card K : ℝ) := by
  obtain ⟨hT, hpair⟩ := PPTDistillationFinite.test_of_channel F hcp htp hppt
  let d : ℝ := Fintype.card K
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Fintype.card_pos
  have hd0 : d ≠ 0 := ne_of_gt hd
  let W : Mat (A × B) := d • Third.pt (dual F bell)
  have hlo : -1 ≤ W := by
    apply sub_nonneg.mp
    have h := ((sub_nonneg.mpr hT.2.2.1).posSemidef.smul hd.le).nonneg
    change 0 ≤ d • (Third.pt (dual F bell) - -(d⁻¹ • (1 : Mat (A × B)))) at h
    simpa only [smul_sub, smul_neg, smul_smul, mul_inv_cancel₀ hd0,
      one_smul] using h
  have hhi : W ≤ 1 := by
    apply sub_nonneg.mp
    have h := ((sub_nonneg.mpr hT.2.2.2).posSemidef.smul hd.le).nonneg
    change 0 ≤ d • (d⁻¹ • (1 : Mat (A × B)) - Third.pt (dual F bell)) at h
    simpa only [smul_sub, smul_smul, mul_inv_cancel₀ hd0,
      one_smul] using h
  have he : Third.rt (Third.pt (dual F bell) * Third.pt rho) =
      Third.rt (dual F bell * rho) := by
    exact congrArg Complex.re
      ((PPTChannelDual.pt_trace_pairing (dual F bell) (Third.pt rho)).trans
        (by rw [Third.pt_twice]))
  have hscale : Third.rt (W * (P - N)) =
      d * Third.rt ((bell : Mat (K × K)) * F rho) := by
    rw [← hdecomp]
    change Third.rt ((d • Third.pt (dual F bell)) * Third.pt rho) = _
    rw [Matrix.smul_mul]
    calc
      Third.rt (d • (Third.pt (dual F bell) * Third.pt rho)) =
          d * Third.rt (Third.pt (dual F bell) * Third.pt rho) := by
            simp [Third.rt, Matrix.trace_smul]
      _ = d * Third.rt ((bell : Mat (K × K)) * F rho) := by rw [he, hpair]
  have hb := BellSwapWitness.trace_bound_of_decomposition W P N hP hN hlo hhi
  rw [hscale] at hb
  apply (le_div_iff₀ hd).mpr
  simpa only [mul_comm] using hb

/-- An explicit two-sided PSD cover of the actual partial transpose gives
the universal Bell overlap upper bound `tr Q / target dimension`. -/
theorem bell_overlap_le_majorant [Nonempty K]
    (F : Mat (A × B) →ₗ[ℂ] Mat (K × K))
    (hcp : CompletelyPositive F)
    (htp : ∀ X, (F X).trace = X.trace)
    (hppt : CompletelyPositive (transposeConjugate F))
    (rho Q : Mat (A × B))
    (hplus : 0 ≤ Q + Third.pt rho) (hminus : 0 ≤ Q - Third.pt rho) :
    Third.rt ((bell : Mat (K × K)) * F rho) ≤
      Third.rt Q / (Fintype.card K : ℝ) := by
  let P : Mat (A × B) := (1 / 2 : ℝ) • (Q + Third.pt rho)
  let N : Mat (A × B) := (1 / 2 : ℝ) • (Q - Third.pt rho)
  have hP : 0 ≤ P := (hplus.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).nonneg
  have hN : 0 ≤ N := (hminus.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).nonneg
  have hdecomp : Third.pt rho = P - N := by
    dsimp [P, N]
    module
  have htrace : Third.rt P + Third.rt N = Third.rt Q := by
    simp [P, N, Third.rt, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub]
    ring
  have h := bell_overlap_le_decomposition F hcp htp hppt rho P N hP hN hdecomp
  rwa [htrace] at h

/-- Convenient form when the concrete cover's trace has already been
bounded by the target dimension times the desired scalar. -/
theorem bell_overlap_le_of_majorant_trace [Nonempty K]
    (F : Mat (A × B) →ₗ[ℂ] Mat (K × K))
    (hcp : CompletelyPositive F)
    (htp : ∀ X, (F X).trace = X.trace)
    (hppt : CompletelyPositive (transposeConjugate F))
    (rho Q : Mat (A × B))
    (hplus : 0 ≤ Q + Third.pt rho) (hminus : 0 ≤ Q - Third.pt rho)
    (b : ℝ) (htrace : Third.rt Q ≤ (Fintype.card K : ℝ) * b) :
    Third.rt ((bell : Mat (K × K)) * F rho) ≤ b := by
  apply (bell_overlap_le_majorant F hcp htp hppt rho Q hplus hminus).trans
  have hd : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hd).mpr
  simpa only [mul_comm] using htrace

end Extensions.ObservationPPTBound
