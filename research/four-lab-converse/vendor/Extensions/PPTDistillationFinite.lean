import Extensions.PPTDistillationChannel
import Extensions.PPTChannelDual
import Extensions.PPTTestCompactness

/-!
# The finite Rains program and arbitrary operational channels

The test variable is an actual effect on arbitrary input laboratories
`A × B`; the target has Schmidt rank `card K`. This file proves the
converse using the actual Heisenberg dual and combines it with the
constructive channel. The result is Rains's known finite theorem, not the
new analytic envelope or its asymptotic completeness.
-/

noncomputable section

namespace Extensions.PPTDistillationFinite

open Matrix Finset BellCompletion BellChannelInput PPTChannelDual
open BellChannelRepresentation (CompletelyPositive)
open PPTDistillationChannel (testFeasible testMap transposeConjugate)
open scoped MatrixOrder ComplexOrder ComplexConjugate

variable {A B K : Type} [Fintype A] [Fintype B] [Fintype K]
  [DecidableEq A] [DecidableEq B] [DecidableEq K]

/-- The partial transpose of the actual normalized Bell projector lies
between the signed inverse-dimension identity operators. -/
theorem bell_partialTranspose_bounds :
    -((Fintype.card K : ℝ)⁻¹ • (1 : Mat (K × K))) ≤ Third.pt bell ∧
      Third.pt bell ≤ (Fintype.card K : ℝ)⁻¹ • (1 : Mat (K × K)) := by
  rw [bell_pt]
  have hm : 0 ≤ (Fintype.card K : ℝ)⁻¹ := by positivity
  have hp := ((one_add_swap_nonneg (I := K)).posSemidef.smul hm).nonneg
  have hn := ((one_sub_swap_nonneg (I := K)).posSemidef.smul hm).nonneg
  rw [smul_sub] at hn
  refine ⟨?_, sub_nonneg.mp hn⟩
  apply sub_nonneg.mp
  convert hp using 1
  rw [smul_add]
  module

/-- Pulling the Bell target back through an arbitrary completely
PPT-preserving CPTP map gives a feasible Rains effect. The signed bounds
are derived from positivity of the actual transpose-conjugate dual. -/
theorem test_of_channel [Nonempty K]
    (F : Mat (A × B) →ₗ[ℂ] Mat (K × K))
    (hcp : CompletelyPositive F) (htp : ∀ rho, (F rho).trace = rho.trace)
    (hppt : CompletelyPositive (transposeConjugate F)) :
    testFeasible (Fintype.card K : ℝ) (dual F bell) ∧
      ∀ rho : Mat (A × B), Third.rt (dual F bell * rho) =
        Third.rt ((bell : Mat (K × K)) * F rho) := by
  let G := transposeConjugate F
  have hG (rho : Mat (A × B)) : G rho = Third.pt (F (Third.pt rho)) := rfl
  have hGtp : ∀ rho : Mat (A × B), (G rho).trace = rho.trace :=
    transpose_trace_preserving F G hG htp
  have he : dual G (Third.pt (bell : Mat (K × K))) = Third.pt (dual F bell) := by
    simpa only [Third.pt_twice] using dual_partialTranspose F G hG
      (Third.pt (bell : Mat (K × K)))
  have hp : 0 ≤ dual F (bell : Mat (K × K)) := dual_nonneg F hcp _ bell_nonneg
  have ht : dual F (bell : Mat (K × K)) ≤ 1 := by
    have h := dual_mono F hcp (sub_nonneg.mp (one_sub_bell_nonneg (I := K)))
    rwa [dual_one F htp] at h
  obtain ⟨hlo, hhi⟩ := bell_partialTranspose_bounds (K := K)
  have hl := dual_mono G hppt hlo
  have hh := dual_mono G hppt hhi
  rw [map_neg, (dual G).map_smul_of_tower, dual_one G hGtp, he] at hl
  rw [(dual G).map_smul_of_tower, dual_one G hGtp, he] at hh
  refine ⟨⟨hp, ht, hl, hh⟩, ?_⟩
  intro rho
  exact congrArg Complex.re (trace_pairing F bell rho)

/-- Exact equality of attainable overlap values between the finite Rains
test program and all operationally allowed distillation channels. -/
theorem operational_fidelity_iff [Nontrivial K] (rho : Mat (A × B)) (f : ℝ) :
    (∃ F : Mat (A × B) →ₗ[ℂ] Mat (K × K),
      CompletelyPositive F ∧ (∀ X, (F X).trace = X.trace) ∧
      CompletelyPositive (transposeConjugate F) ∧
      Third.rt ((bell : Mat (K × K)) * F rho) = f) ↔
    ∃ T : Mat (A × B), testFeasible (Fintype.card K : ℝ) T ∧ Third.rt (T * rho) = f := by
  constructor
  · rintro ⟨F, hcp, htp, hppt, hf⟩
    obtain ⟨hT, he⟩ := test_of_channel F hcp htp hppt
    exact ⟨dual F bell, hT, (he rho).trans hf⟩
  · rintro ⟨T, hT, hf⟩
    obtain ⟨hcp, htp, hppt, he⟩ := PPTDistillationChannel.channel_of_test T hT
    exact ⟨testMap T, hcp, htp, hppt, (he rho).trans hf⟩

/-- Every feasible effect produces an ordinary probability on every
normalized positive input state. -/
theorem objective_mem_unitInterval (M : ℝ) (T rho : Mat (A × B))
    (hT : testFeasible M T) (hrho : 0 ≤ rho) (htrace : Third.rt rho = 1) :
    0 ≤ Third.rt (T * rho) ∧ Third.rt (T * rho) ≤ 1 := by
  have hlo := Third.tr_mono hrho hT.1
  have hhi := Third.tr_mono hrho hT.2.1
  simp only [mul_zero, mul_one, Third.rt, Matrix.trace_zero, Complex.zero_re,
    Matrix.trace_mul_comm rho T] at hlo hhi
  exact ⟨hlo, hhi.trans_eq htrace⟩

/-- Rains's exact finite distillation theorem for all separate finite input
laboratory dimensions and every target rank `M ≥ 2`. The optimal actual
channel and the optimal semidefinite test both exist and have equal
squared Bell-overlap fidelity. -/
theorem rains_finite_optimum (M : ℕ) (hM : 2 ≤ M) (rho : Mat (A × B))
    (hrho : 0 ≤ rho) (htrace : Third.rt rho = 1) :
    ∃ (T : Mat (A × B)) (F : Mat (A × B) →ₗ[ℂ] Mat (Fin M × Fin M)),
      testFeasible (M : ℝ) T ∧
      CompletelyPositive F ∧ (∀ X, (F X).trace = X.trace) ∧
      CompletelyPositive (transposeConjugate F) ∧
      Third.rt ((bell : Mat (Fin M × Fin M)) * F rho) = Third.rt (T * rho) ∧
      0 ≤ Third.rt (T * rho) ∧ Third.rt (T * rho) ≤ 1 ∧
      (∀ S : Mat (A × B), testFeasible (M : ℝ) S →
        Third.rt (S * rho) ≤ Third.rt (T * rho)) ∧
      (∀ G : Mat (A × B) →ₗ[ℂ] Mat (Fin M × Fin M),
        CompletelyPositive G → (∀ X, (G X).trace = X.trace) →
        CompletelyPositive (transposeConjugate G) →
        Third.rt ((bell : Mat (Fin M × Fin M)) * G rho) ≤ Third.rt (T * rho)) := by
  have hcard : 1 < Fintype.card (Fin M) := by
    simpa using (Nat.lt_of_lt_of_le (by decide : 1 < 2) hM)
  let : Nontrivial (Fin M) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨T, hT, hmax⟩ := PPTTestCompactness.exists_maximizer (M : ℝ) (by positivity) rho
  have hTcard : testFeasible (Fintype.card (Fin M) : ℝ) T := by simpa using hT
  obtain ⟨hcp, htp, hppt, he⟩ := PPTDistillationChannel.channel_of_test (K := Fin M) T hTcard
  obtain ⟨hlo, hhi⟩ := objective_mem_unitInterval (M : ℝ) T rho hT hrho htrace
  refine ⟨T, testMap T, hT, hcp, htp, hppt, he rho, hlo, hhi, hmax, ?_⟩
  intro G hGcp hGtp hGppt
  obtain ⟨hGT, hGe⟩ := test_of_channel G hGcp hGtp hGppt
  have hGT' : testFeasible (M : ℝ) (dual G bell) := by simpa using hGT
  rw [← hGe rho]
  exact hmax _ hGT'

omit [Fintype A] [Fintype B] in
private lemma pt_one_input : Third.pt (1 : Mat (A × B)) = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [Third.pt, Matrix.one_apply, eq_comm]

private lemma rankOne_bell_ppt : 0 ≤ Third.pt (bell : Mat (Fin 1 × Fin 1)) := by
  have hs : (swap : Mat (Fin 1 × Fin 1)) = 1 := by
    ext p q
    have hpq : p = q := Subsingleton.elim _ _
    subst q
    have hsq : p.swap = p := Subsingleton.elim _ _
    simp [swap, hsq]
  rw [bell_pt, hs]
  norm_num

/-- At rank one, the identity test and constant preparation both attain
fidelity one. No division by `M²-1` appears in this endpoint. -/
theorem rank_one_optimum (rho : Mat (A × B))
    (hrho : 0 ≤ rho) (htrace : Third.rt rho = 1) :
    testFeasible 1 (1 : Mat (A × B)) ∧ Third.rt ((1 : Mat (A × B)) * rho) = 1 ∧
      (∀ T : Mat (A × B), testFeasible 1 T → Third.rt (T * rho) ≤ 1) ∧
      ∃ F : Mat (A × B) →ₗ[ℂ] Mat (Fin 1 × Fin 1),
        CompletelyPositive F ∧ (∀ X, (F X).trace = X.trace) ∧
        CompletelyPositive (transposeConjugate F) ∧
        Third.rt ((bell : Mat (Fin 1 × Fin 1)) * F rho) = 1 ∧
        ∀ G : Mat (A × B) →ₗ[ℂ] Mat (Fin 1 × Fin 1),
          CompletelyPositive G → (∀ X, (G X).trace = X.trace) →
          CompletelyPositive (transposeConjugate G) →
          Third.rt ((bell : Mat (Fin 1 × Fin 1)) * G rho) ≤ 1 := by
  have hI : testFeasible 1 (1 : Mat (A × B)) := by
    refine ⟨zero_le_one, le_rfl, ?_, ?_⟩
    · simpa only [inv_one, one_smul, pt_one_input] using
        (neg_le_self (show (0 : Mat (A × B)) ≤ 1 from zero_le_one))
    · simp [pt_one_input]
  refine ⟨hI, by simpa only [one_mul] using htrace,
    fun T hT => (objective_mem_unitInterval 1 T rho hT hrho htrace).2, ?_⟩
  let F : Mat (A × B) →ₗ[ℂ] Mat (Fin 1 × Fin 1) :=
    PPTDistillationChannel.constantMap bell
  obtain ⟨hcp, htp, hppt⟩ := PPTDistillationChannel.constant_channel
    (A := A) (B := B) (bell : Mat (Fin 1 × Fin 1)) bell_nonneg bell_trace rankOne_bell_ppt
  refine ⟨F, hcp, htp, hppt, ?_, ?_⟩
  · dsimp [F]
    rw [PPTDistillationChannel.constantMap_action, Matrix.mul_smul, bell_idempotent]
    simpa [Third.rt, Matrix.trace_smul, bell_trace] using htrace
  · intro G hGcp hGtp hGppt
    obtain ⟨hT, he⟩ := test_of_channel G hGcp hGtp hGppt
    have hT' : testFeasible 1 (dual G bell) := by simpa using hT
    rw [← he rho]
    exact (objective_mem_unitInterval 1 _ rho hT' hrho htrace).2

end Extensions.PPTDistillationFinite
