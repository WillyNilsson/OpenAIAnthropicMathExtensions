import Extensions.BellTraceNorm

/-!
# Uhlmann fidelity from all finite purifications

The squared fidelity is the supremum of squared overlaps of actual purification
amplitudes, over every finite ancilla dimension. Rectangular matrices `A` encode
pure vectors by their entries; `A * Aᴴ` is exactly the reduced density matrix.
Reindexing proves that using `Fin k` includes every finite ancillary space.

A binary measurement bound is proved directly by splitting amplitudes with the
positive square roots of `E` and `1 - E` and applying matrix Cauchy--Schwarz.
No fidelity monotonicity or scalar surrogate is assumed.
-/

noncomputable section

namespace Extensions.BellFidelity

open Matrix Finset
open scoped MatrixOrder ComplexOrder ComplexConjugate

abbrev Mat (I : Type) := Matrix I I ℂ

section Purifications

variable {I K : Type} [Fintype I] [Fintype K]

/-- Squared overlap of the two vectors encoded by rectangular amplitude
matrices. Taking the complex norm makes either inner-product convention equal. -/
def purificationOverlap (A B : Matrix I K ℂ) : ℝ := ‖(A * Bᴴ).trace‖ ^ 2

/-- All squared overlaps of purifications sharing any finite ancilla. -/
def purificationValues (rho sigma : Mat I) : Set ℝ :=
  {r | ∃ k : ℕ, ∃ A B : Matrix I (Fin k) ℂ,
    A * Aᴴ = rho ∧ B * Bᴴ = sigma ∧ r = purificationOverlap A B}

/-- Squared Uhlmann fidelity, defined by its purification variational formula.
The ancilla dimension is unrestricted, not fixed to the system dimension. -/
def squaredFidelity (rho sigma : Mat I) : ℝ := sSup (purificationValues rho sigma)

theorem purificationOverlap_nonneg (A B : Matrix I K ℂ) :
    0 ≤ purificationOverlap A B := sq_nonneg _

/-- The literal matrix Cauchy--Schwarz bound for every finite ancilla. -/
theorem purificationOverlap_le (A B : Matrix I K ℂ) :
    purificationOverlap A B ≤ Third.rt (A * Aᴴ) * Third.rt (B * Bᴴ) :=
  Third.trace_cauchy A B

omit [Fintype I] in
private lemma reindex_amplitude_product (A B : Matrix I K ℂ) :
    (A.submatrix id (Fintype.equivFin K).symm) *
      (B.submatrix id (Fintype.equivFin K).symm)ᴴ = A * Bᴴ := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rfl

/-- Every finite ancillary index type is represented in the defining set;
`Fin k` does not restrict the permitted purifications. -/
theorem purificationOverlap_mem (rho sigma : Mat I) (A B : Matrix I K ℂ)
    (hA : A * Aᴴ = rho) (hB : B * Bᴴ = sigma) :
    purificationOverlap A B ∈ purificationValues rho sigma := by
  refine ⟨Fintype.card K, A.submatrix id (Fintype.equivFin K).symm,
    B.submatrix id (Fintype.equivFin K).symm, ?_, ?_, ?_⟩
  · simpa only [reindex_amplitude_product] using hA
  · simpa only [reindex_amplitude_product] using hB
  · simp only [purificationOverlap, reindex_amplitude_product]

/-- Positive states have common finite purifications, including singular states. -/
theorem purificationValues_nonempty [DecidableEq I] (rho sigma : Mat I)
    (hrho : 0 ≤ rho) (hsigma : 0 ≤ sigma) :
    (purificationValues rho sigma).Nonempty := by
  have hr : (CFC.sqrt rho)ᴴ = CFC.sqrt rho :=
    (CFC.sqrt_nonneg rho).posSemidef.isHermitian.eq
  have hs : (CFC.sqrt sigma)ᴴ = CFC.sqrt sigma :=
    (CFC.sqrt_nonneg sigma).posSemidef.isHermitian.eq
  refine ⟨purificationOverlap (CFC.sqrt rho) (CFC.sqrt sigma),
    purificationOverlap_mem rho sigma _ _ ?_ ?_⟩
  · rw [hr, CFC.sqrt_mul_sqrt_self rho hrho]
  · rw [hs, CFC.sqrt_mul_sqrt_self sigma hsigma]

/-- The supremum is bounded over all ancillary dimensions at once. -/
theorem purificationValues_bddAbove (rho sigma : Mat I) :
    BddAbove (purificationValues rho sigma) := by
  refine ⟨Third.rt rho * Third.rt sigma, ?_⟩
  rintro r ⟨k, A, B, hA, hB, rfl⟩
  simpa only [hA, hB] using purificationOverlap_le A B

theorem purificationOverlap_le_squaredFidelity (rho sigma : Mat I)
    (A B : Matrix I K ℂ) (hA : A * Aᴴ = rho) (hB : B * Bᴴ = sigma) :
    purificationOverlap A B ≤ squaredFidelity rho sigma :=
  le_csSup (purificationValues_bddAbove rho sigma)
    (purificationOverlap_mem rho sigma A B hA hB)

theorem squaredFidelity_nonneg [DecidableEq I] (rho sigma : Mat I)
    (hrho : 0 ≤ rho) (hsigma : 0 ≤ sigma) :
    0 ≤ squaredFidelity rho sigma := by
  obtain ⟨r, hr⟩ := purificationValues_nonempty rho sigma hrho hsigma
  obtain ⟨k, A, B, _, _, rfl⟩ := hr
  exact (purificationOverlap_nonneg A B).trans
    (purificationOverlap_le_squaredFidelity rho sigma A B ‹_› ‹_›)

theorem squaredFidelity_le_trace_product [DecidableEq I] (rho sigma : Mat I)
    (hrho : 0 ≤ rho) (hsigma : 0 ≤ sigma) :
    squaredFidelity rho sigma ≤ Third.rt rho * Third.rt sigma := by
  apply csSup_le (purificationValues_nonempty rho sigma hrho hsigma)
  rintro r ⟨k, A, B, hA, hB, rfl⟩
  simpa only [hA, hB] using purificationOverlap_le A B

theorem squaredFidelity_le_one [DecidableEq I] (rho sigma : Mat I)
    (hrho : 0 ≤ rho) (hsigma : 0 ≤ sigma)
    (htrho : Third.rt rho = 1) (htsigma : Third.rt sigma = 1) :
    squaredFidelity rho sigma ≤ 1 := by
  simpa only [htrho, htsigma, one_mul] using
    squaredFidelity_le_trace_product rho sigma hrho hsigma

end Purifications

section Tests

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]

/-- An actual effect has a probability in `[0,1]` on a density matrix. -/
theorem effect_probability (E rho : Mat I) (hE : 0 ≤ E) (hE1 : E ≤ 1)
    (hrho : 0 ≤ rho) (htrho : Third.rt rho = 1) :
    0 ≤ Third.rt (E * rho) ∧ Third.rt (E * rho) ≤ 1 := by
  constructor
  · have h := Third.tr_mono hE hrho
    simpa [Third.rt] using h
  · have h := Third.tr_mono hrho hE1
    change (rho * E).trace.re ≤ (rho * 1).trace.re at h
    rw [Matrix.mul_one, Matrix.trace_mul_comm] at h
    change Third.rt (E * rho) ≤ Third.rt rho at h
    simpa only [htrho] using h

omit [DecidableEq I] in
private lemma amplitude_sandwich_trace (T : Mat I) (hT : T.IsHermitian)
    (A B : Matrix I K ℂ) :
    ((T * A) * (T * B)ᴴ).trace = ((T * T) * (A * Bᴴ)).trace := by
  rw [Matrix.conjTranspose_mul, hT.eq]
  calc
    (T * A * (Bᴴ * T)).trace = ((T * (A * Bᴴ)) * T).trace := by
      simp only [Matrix.mul_assoc]
    _ = (T * T * (A * Bᴴ)).trace := Matrix.trace_mul_cycle _ _ _

/-- Binary measurement overlap bound, proved on the actual purification
vectors for arbitrary finite ancillas and every effect `0 ≤ E ≤ 1`. -/
theorem purification_binary_test (rho sigma E : Mat I)
    (hE : 0 ≤ E) (hE1 : E ≤ 1) (A B : Matrix I K ℂ)
    (hA : A * Aᴴ = rho) (hB : B * Bᴴ = sigma) :
    ‖(A * Bᴴ).trace‖ ≤
      Real.sqrt (Third.rt (E * rho) * Third.rt (E * sigma)) +
      Real.sqrt (Third.rt ((1 - E) * rho) * Third.rt ((1 - E) * sigma)) := by
  let T := CFC.sqrt E
  let S := CFC.sqrt (1 - E)
  have hEc : 0 ≤ (1 : Mat I) - E := sub_nonneg.mpr hE1
  have hT : T.IsHermitian := (CFC.sqrt_nonneg E).posSemidef.isHermitian
  have hS : S.IsHermitian := (CFC.sqrt_nonneg (1 - E)).posSemidef.isHermitian
  have hTT : T * T = E := CFC.sqrt_mul_sqrt_self E hE
  have hSS : S * S = 1 - E := CFC.sqrt_mul_sqrt_self (1 - E) hEc
  have htraceT (U V : Matrix I K ℂ) :
      ((T * U) * (T * V)ᴴ).trace = (E * (U * Vᴴ)).trace := by
    rw [amplitude_sandwich_trace T hT, hTT]
  have htraceS (U V : Matrix I K ℂ) :
      ((S * U) * (S * V)ᴴ).trace = ((1 - E) * (U * Vᴴ)).trace := by
    rw [amplitude_sandwich_trace S hS, hSS]
  have hsplit : (A * Bᴴ).trace =
      ((T * A) * (T * B)ᴴ).trace + ((S * A) * (S * B)ᴴ).trace := by
    rw [htraceT, htraceS, ← Matrix.trace_add, ← Matrix.add_mul]
    simp
  have hleft := Third.trace_cauchy (T * A) (T * B)
  have hright := Third.trace_cauchy (S * A) (S * B)
  simp only [Third.rt, htraceT, htraceS, hA, hB] at hleft hright
  calc
    ‖(A * Bᴴ).trace‖ =
        ‖((T * A) * (T * B)ᴴ).trace + ((S * A) * (S * B)ᴴ).trace‖ := by rw [hsplit]
    _ ≤ ‖((T * A) * (T * B)ᴴ).trace‖ + ‖((S * A) * (S * B)ᴴ).trace‖ := norm_add_le _ _
    _ ≤ _ := by
      simpa only [htraceT, htraceS, Third.rt] using
        add_le_add (Real.le_sqrt_of_sq_le hleft) (Real.le_sqrt_of_sq_le hright)

/-- Squared Uhlmann fidelity is at most the squared classical fidelity of
the two-outcome distributions produced by any actual quantum effect. -/
theorem squaredFidelity_binary_test (rho sigma E : Mat I)
    (hrho : 0 ≤ rho) (hsigma : 0 ≤ sigma) (hE : 0 ≤ E) (hE1 : E ≤ 1) :
    squaredFidelity rho sigma ≤
      (Real.sqrt (Third.rt (E * rho) * Third.rt (E * sigma)) +
       Real.sqrt (Third.rt ((1 - E) * rho) * Third.rt ((1 - E) * sigma))) ^ 2 := by
  apply csSup_le (purificationValues_nonempty rho sigma hrho hsigma)
  rintro r ⟨k, A, B, hA, hB, rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (purification_binary_test rho sigma E hE hE1 A B hA hB) 2

/-- A distinguishing binary test gives a fidelity bound in terms of its
false acceptance and false rejection probabilities. All quantities are
computed from actual density matrices and the actual effect. -/
theorem squaredFidelity_le_twice_test_error (rho sigma E : Mat I)
    (hrho : 0 ≤ rho) (hsigma : 0 ≤ sigma)
    (htrho : Third.rt rho = 1) (htsigma : Third.rt sigma = 1)
    (hE : 0 ≤ E) (hE1 : E ≤ 1) :
    squaredFidelity rho sigma ≤
      2 * (Third.rt (E * sigma) + Third.rt ((1 - E) * rho)) := by
  have hEc : 0 ≤ (1 : Mat I) - E := sub_nonneg.mpr hE1
  have hEc1 : (1 : Mat I) - E ≤ 1 := sub_le_self _ hE
  obtain ⟨ha0, ha1⟩ := effect_probability E rho hE hE1 hrho htrho
  obtain ⟨hb0, _⟩ := effect_probability E sigma hE hE1 hsigma htsigma
  obtain ⟨hc0, _⟩ := effect_probability (1 - E) rho hEc hEc1 hrho htrho
  obtain ⟨_, hd1⟩ := effect_probability (1 - E) sigma hEc hEc1 hsigma htsigma
  have hleft : Real.sqrt (Third.rt (E * rho) * Third.rt (E * sigma)) ≤
      Real.sqrt (Third.rt (E * sigma)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_of_le_one_left hb0 ha1
  have hright : Real.sqrt (Third.rt ((1 - E) * rho) * Third.rt ((1 - E) * sigma)) ≤
      Real.sqrt (Third.rt ((1 - E) * rho)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_of_le_one_right hc0 hd1
  calc
    squaredFidelity rho sigma ≤ _ := squaredFidelity_binary_test rho sigma E hrho hsigma hE hE1
    _ ≤ (Real.sqrt (Third.rt (E * sigma)) + Real.sqrt (Third.rt ((1 - E) * rho))) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (add_le_add hleft hright) 2
    _ ≤ _ := by
      have h := sq_nonneg (Real.sqrt (Third.rt (E * sigma)) -
        Real.sqrt (Third.rt ((1 - E) * rho)))
      nlinarith [Real.sq_sqrt hb0, Real.sq_sqrt hc0]

end Tests

end Extensions.BellFidelity
