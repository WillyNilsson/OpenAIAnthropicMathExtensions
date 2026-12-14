import Extensions.BellTraceNorm
import Extensions.BellChannelNegativity
import Extensions.BellWalshChannel
import Extensions.BellSwapWitness
import Extensions.BellProgramCompactness
import Extensions.BellChannelRepresentation

/-!
# Operational finite Bell formation

The error in this module is the actual matrix trace distance. The positive
and negative decomposition of an arbitrary completely PPT-preserving
channel output supplies the converse resource bound.
-/

noncomputable section

namespace Extensions.BellFormationOptimum

open Matrix Finset BellChannelInput BellPPTChannel BellTraceNorm BellWalsh
open BellProgramCompactness (feasible error)
open BellChannelRepresentation (CompletelyPositive transposeConjugate)
open scoped MatrixOrder ComplexOrder ComplexConjugate

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- Every allowed finite channel obeys the actual partial-transpose trace
norm bound, with resource dimension one included. -/
theorem channel_partialTranspose_traceNorm_bound [Nonempty K]
    (L : PPTChannel (K := K) (I := I)) :
    traceNorm (Third.pt (L.map bell)) ≤ (Fintype.card K : ℝ) := by
  obtain ⟨P, N, hp, hn, hd, ht⟩ := BellChannelNegativity.arbitrary_channel_decomposition L
  exact (traceNorm_le_of_psd_decomposition _ P N hp hn hd).trans_eq ht

/-- Actual channel trace-distance contractivity on Hermitian inputs. -/
theorem channel_traceDistance_contracts
    (L : PPTChannel (K := K) (I := I))
    (rho sigma : Mat (K × K)) (hrho : rho.IsHermitian) (hsigma : sigma.IsHermitian) :
    traceDistance (L.map rho) (L.map sigma) ≤ traceDistance rho sigma := by
  have hpos (A : Mat (K × K)) (hA : 0 ≤ A) : 0 ≤ L.map A :=
    BellChannelNegativity.fromChoi_nonneg _ L.positive _ hA
  have htrace (A : Mat (K × K)) : Third.rt (L.map A) = Third.rt A := by
    unfold Third.rt
    rw [L.trace_preserving]
  have h := positive_trace_preserving_contracts L.map hpos htrace (rho - sigma)
    (hrho.sub hsigma)
  simp only [map_sub] at h
  exact div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)

section BellProgram

variable {n : ℕ} [Nonempty K]

/-- Observing any allowed channel output gives a feasible law of the
literal Boolean Fourier program. No output-support restriction is imposed. -/
theorem channel_born_feasible (L : PPTChannel (K := K) (I := Word n)) :
    feasible (Fintype.card K : ℝ) (born (L.map bell)) := by
  refine ⟨born_nonneg (BellChannelNegativity.output_nonneg L), ?_,
    BellSwapWitness.fourier_budget_of_channel L⟩
  exact (sum_born_le (BellChannelNegativity.output_nonneg L)).trans_eq
    (BellChannelNegativity.output_trace L)

/-- The finite objective lower-bounds the actual error of every channel,
including its probability mass outside the Bell-sign support. -/
theorem channel_error_lower (p : Word n → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hpsum : ∑ s, p s = 1)
    (L : PPTChannel (K := K) (I := Word n)) :
    error p (born (L.map bell)) ≤ traceDistance (mixture p) (L.map bell) := by
  simpa only [error, mixture, weighted, born] using
    traceDistance_measurement_lower bellProjector bellProjector_nonneg bellProjector_mul
      bellProjector_rt p hp hpsum (L.map bell)
      (BellChannelNegativity.output_nonneg L) (BellChannelNegativity.output_trace L)

/-- Every feasible subnormalized Boolean law has a physical completion
whose actual trace distance equals the finite objective exactly. -/
theorem feasible_error_achievable (hn : 0 < n) (p q : Word n → ℝ)
    (hq : feasible (Fintype.card K : ℝ) q) :
    ∃ L : PPTChannel (K := K) (I := Word n),
      traceDistance (mixture p) (L.map bell) = error p q ∧
      born (L.map bell) = q := by
  obtain ⟨L, -, ht, hD, hPD, hborn⟩ := BellWalshChannel.formation_channel
    (K := K) hn q hq.1 hq.2.1 hq.2.2
  refine ⟨L, ?_, funext hborn⟩
  simpa only [mixture, weighted, error] using
    traceDistance_completion bellProjector bellProjector_nonneg bellProjector_mul
      bellProjector_rt p q (L.map bell) ht hD hPD

/-- Exact operational error-threshold equivalence for all finite resources,
all probability laws on a nonempty Boolean register, and every real threshold. -/
theorem finite_error_iff (hn : 0 < n) (p : Word n → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hpsum : ∑ s, p s = 1) (eps : ℝ) :
    (∃ L : PPTChannel (K := K) (I := Word n),
      traceDistance (mixture p) (L.map bell) ≤ eps) ↔
    ∃ q, feasible (Fintype.card K : ℝ) q ∧ error p q ≤ eps := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨born (L.map bell), channel_born_feasible L,
      (channel_error_lower p hp hpsum L).trans hL⟩
  · rintro ⟨q, hq, herr⟩
    obtain ⟨L, he, -⟩ := feasible_error_achievable hn p q hq
    exact ⟨L, he ▸ herr⟩

/-- Both minima are attained, and they agree: an actual completely
PPT-preserving channel and a feasible finite Fourier law have the same
error and simultaneously minimize their respective full optimization sets. -/
theorem finite_optimum_attained (hn : 0 < n) (p : Word n → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hpsum : ∑ s, p s = 1) :
    ∃ (q : Word n → ℝ) (L : PPTChannel (K := K) (I := Word n)),
      feasible (Fintype.card K : ℝ) q ∧
      traceDistance (mixture p) (L.map bell) = error p q ∧
      (∀ r, feasible (Fintype.card K : ℝ) r → error p q ≤ error p r) ∧
      (∀ L' : PPTChannel (K := K) (I := Word n),
        error p q ≤ traceDistance (mixture p) (L'.map bell)) := by
  obtain ⟨q, hq, hmin⟩ := BellProgramCompactness.exists_minimizer p
    (Fintype.card K : ℝ) (by positivity)
  obtain ⟨L, he, -⟩ := feasible_error_achievable hn p q hq
  refine ⟨q, L, hq, he, hmin, ?_⟩
  intro L'
  exact (hmin _ (channel_born_feasible L')).trans (channel_error_lower p hp hpsum L')

end BellProgram

section Operational

variable {n : ℕ}

/-- The exact finite error-threshold statement over all complex-linear
completely positive, trace-preserving maps whose partial-transpose conjugates
are completely positive on every finite ancillary system. -/
theorem operational_finite_error_iff (hn : 0 < n) (M : ℕ) (hM : 1 ≤ M)
    (p : Word n → ℝ) (hp : ∀ s, 0 ≤ p s) (hpsum : ∑ s, p s = 1) (eps : ℝ) :
    (∃ F : Mat (Fin M × Fin M) →ₗ[ℂ] Mat (Word n × Word n),
      CompletelyPositive F ∧ (∀ rho, (F rho).trace = rho.trace) ∧
      CompletelyPositive (transposeConjugate F) ∧
      traceDistance (mixture p) (F bell) ≤ eps) ↔
    ∃ q, feasible (M : ℝ) q ∧ error p q ≤ eps := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  constructor
  · rintro ⟨F, hcp, htp, hppt, herr⟩
    obtain ⟨L, hL⟩ := BellChannelRepresentation.operational_channel F hcp htp hppt
    have h := (finite_error_iff (K := Fin M) hn p hp hpsum eps).mp
      ⟨L, by simpa only [hL] using herr⟩
    simpa only [Fintype.card_fin] using h
  · intro h
    have h' : ∃ q, feasible (Fintype.card (Fin M) : ℝ) q ∧ error p q ≤ eps := by
      simpa only [Fintype.card_fin] using h
    obtain ⟨L, herr⟩ := (finite_error_iff (K := Fin M) hn p hp hpsum eps).mpr h'
    exact ⟨L.map, BellChannelRepresentation.represented_completelyPositive L,
      L.trace_preserving, BellChannelRepresentation.represented_ppt L, herr⟩

/-- Exact finite Bell-formation optimum, including attained quantum and
classical minima, over the full operational channel class. The resource is
the normalized maximally entangled projector of every integer dimension
`M ≥ 1`; the target is every probability law on `n ≥ 1` Boolean signs. -/
theorem operational_finite_optimum (hn : 0 < n) (M : ℕ) (hM : 1 ≤ M)
    (p : Word n → ℝ) (hp : ∀ s, 0 ≤ p s) (hpsum : ∑ s, p s = 1) :
    ∃ (q : Word n → ℝ)
      (F : Mat (Fin M × Fin M) →ₗ[ℂ] Mat (Word n × Word n)),
      feasible (M : ℝ) q ∧
      CompletelyPositive F ∧ (∀ rho, (F rho).trace = rho.trace) ∧
      CompletelyPositive (transposeConjugate F) ∧
      traceDistance (mixture p) (F bell) = error p q ∧
      (∀ r, feasible (M : ℝ) r → error p q ≤ error p r) ∧
      (∀ G : Mat (Fin M × Fin M) →ₗ[ℂ] Mat (Word n × Word n),
        CompletelyPositive G → (∀ rho, (G rho).trace = rho.trace) →
        CompletelyPositive (transposeConjugate G) →
        error p q ≤ traceDistance (mixture p) (G bell)) := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨q, L, hq, he, hmin, hchannels⟩ := finite_optimum_attained
    (K := Fin M) hn p hp hpsum
  refine ⟨q, L.map, ?_, BellChannelRepresentation.represented_completelyPositive L,
    L.trace_preserving, BellChannelRepresentation.represented_ppt L, he, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using hq
  · simpa only [Fintype.card_fin] using hmin
  · intro G hcp htp hppt
    obtain ⟨L', hL'⟩ := BellChannelRepresentation.operational_channel G hcp htp hppt
    simpa only [hL'] using hchannels L'

/-- Exact preparation is equivalent to the target Fourier budget. This
zero-error endpoint is a consistency benchmark for the finite theorem,
not an additional novelty claim. -/
theorem operational_zero_error_iff (hn : 0 < n) (M : ℕ) (hM : 1 ≤ M)
    (p : Word n → ℝ) (hp : ∀ s, 0 ≤ p s) (hpsum : ∑ s, p s = 1) :
    (∃ F : Mat (Fin M × Fin M) →ₗ[ℂ] Mat (Word n × Word n),
      CompletelyPositive F ∧ (∀ rho, (F rho).trace = rho.trace) ∧
      CompletelyPositive (transposeConjugate F) ∧
      traceDistance (mixture p) (F bell) = 0) ↔ fourierBudget p ≤ (M : ℝ) := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  constructor
  · rintro ⟨F, hcp, htp, hppt, herr⟩
    obtain ⟨L, hL⟩ := BellChannelRepresentation.operational_channel F hcp htp hppt
    have hstate : F bell = mixture p := (traceDistance_eq_zero_iff _ _).mp herr |>.symm
    have hborn : born (L.map bell) = p := by
      rw [hL, hstate]
      exact funext (born_mixture p)
    have h := BellSwapWitness.fourier_budget_of_channel L
    simpa only [hborn, Fintype.card_fin] using h
  · intro hb
    have hfeas : feasible (Fintype.card (Fin M) : ℝ) p :=
      ⟨hp, hpsum.le, by simpa only [Fintype.card_fin] using hb⟩
    obtain ⟨L, he, -⟩ := feasible_error_achievable hn p p hfeas
    refine ⟨L.map, BellChannelRepresentation.represented_completelyPositive L,
      L.trace_preserving, BellChannelRepresentation.represented_ppt L, ?_⟩
    simpa [error, hpsum] using he

end Operational

end Extensions.BellFormationOptimum
