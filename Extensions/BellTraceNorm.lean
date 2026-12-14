import Extensions.BellPPTChannel

/-!
# Actual finite trace norms and measurements

The norm used here is the trace of the positive square root of `Aᴴ * A`.
Its Hermitian spectral formula, positive-decomposition bound and measurement
contractivity connect the finite Bell program to quantum trace distance.
-/

noncomputable section

namespace Extensions.BellTraceNorm

open Matrix Finset
open scoped MatrixOrder ComplexOrder ComplexConjugate

abbrev Mat (I : Type) := Matrix I I ℂ

variable {I J : Type} [Fintype I] [DecidableEq I]

/-- The Schatten trace norm: the ordinary, unnormalized trace of
the positive square root of `Aᴴ * A`. -/
def traceNorm (A : Mat I) : ℝ := Third.rt (CFC.abs A)

/-- The usual trace distance between finite matrices. -/
def traceDistance (A B : Mat I) : ℝ := traceNorm (A - B) / 2

theorem traceNorm_eq_sqrt (A : Mat I) :
    traceNorm A = (CFC.sqrt (Aᴴ * A)).trace.re := rfl

theorem traceNorm_nonneg (A : Mat I) : 0 ≤ traceNorm A :=
  Third.tr_nonneg (CFC.abs_nonneg A)

theorem traceNorm_of_nonneg (A : Mat I) (hA : 0 ≤ A) :
    traceNorm A = Third.rt A := by
  rw [traceNorm, CFC.abs_of_nonneg A hA]

theorem traceNorm_neg (A : Mat I) : traceNorm (-A) = traceNorm A := by
  simp [traceNorm]

/-- The spectral trace norm is definite on all complex matrices. -/
theorem traceNorm_eq_zero_iff (A : Mat I) : traceNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hp := CFC.abs_nonneg A
    have ht : (CFC.abs A).trace = 0 := by
      apply Complex.ext
      · exact h
      · exact (Complex.nonneg_iff.mp hp.posSemidef.trace_nonneg).2.symm
    have hz := hp.posSemidef.trace_eq_zero_iff.mp ht
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    calc
      Aᴴ * A = CFC.abs A * CFC.abs A := (CFC.abs_mul_abs A).symm
      _ = 0 := by rw [hz, mul_zero]
  · rintro rfl
    simp [traceNorm, Third.rt]

theorem traceDistance_nonneg (A B : Mat I) : 0 ≤ traceDistance A B :=
  div_nonneg (traceNorm_nonneg _) (by norm_num)

/-- Zero trace distance means equality of the actual finite matrices. -/
theorem traceDistance_eq_zero_iff (A B : Mat I) : traceDistance A B = 0 ↔ A = B := by
  simp [traceDistance, div_eq_zero_iff, traceNorm_eq_zero_iff, sub_eq_zero]

omit [DecidableEq I] in
private lemma rt_add (A B : Mat I) : Third.rt (A + B) = Third.rt A + Third.rt B := by
  simp [Third.rt, Matrix.trace_add]

omit [DecidableEq I] in
private lemma rt_sub (A B : Mat I) : Third.rt (A - B) = Third.rt A - Third.rt B := by
  simp [Third.rt, Matrix.trace_sub]

omit [DecidableEq I] in
private lemma rt_smul (r : ℝ) (A : Mat I) : Third.rt (r • A) = r * Third.rt A := by
  simp [Third.rt, Matrix.trace_smul]

omit [DecidableEq I] in
private lemma rt_sum {S : Type} [Fintype S] (A : S → Mat I) :
    Third.rt (∑ s, A s) = ∑ s, Third.rt (A s) := by
  simp [Third.rt, Matrix.trace_sum, Complex.re_sum]

private lemma rt_unitary_conjugate (U : Matrix.unitaryGroup I ℂ) (A : Mat I) :
    Third.rt ((U : Mat I) * A * star (U : Mat I)) = Third.rt A := by
  rw [Third.rt, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  rfl

/-- On Hermitian matrices this is exactly the sum of absolute eigenvalues,
including multiplicity, rather than a scalar objective given a norm name. -/
theorem traceNorm_eq_sum_abs_eigenvalues (A : Mat I) (hA : A.IsHermitian) :
    traceNorm A = ∑ i, |hA.eigenvalues i| := by
  rw [traceNorm, CFC.abs_eq_cfcₙ_norm A hA, cfcₙ_eq_cfc,
    hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    rt_unitary_conjugate]
  simp [Third.rt, Matrix.trace_diagonal, Complex.re_sum, Function.comp_def,
    Real.norm_eq_abs]

omit [DecidableEq I] in
private lemma rt_diag_sum (A : Mat I) : Third.rt A = ∑ i, (A i i).re := by
  simp [Third.rt, Matrix.trace, Matrix.diag, Complex.re_sum]

/-- Every positive decomposition bounds the actual trace norm. This is the
finite operator statement needed for arbitrary-channel converses. -/
theorem traceNorm_le_of_psd_decomposition (A P N : Mat I)
    (hP : 0 ≤ P) (hN : 0 ≤ N) (hA : A = P - N) :
    traceNorm A ≤ Third.rt P + Third.rt N := by
  have hAH : A.IsHermitian := hA ▸ hP.posSemidef.isHermitian.sub hN.posSemidef.isHermitian
  let U := star hAH.eigenvectorUnitary
  let P' : Mat I := (U : Mat I) * P * star (U : Mat I)
  let N' : Mat I := (U : Mat I) * N * star (U : Mat I)
  have hp : 0 ≤ P' := (hP.posSemidef.mul_mul_conjTranspose_same (U : Mat I)).nonneg
  have hn : 0 ≤ N' := (hN.posSemidef.mul_mul_conjTranspose_same (U : Mat I)).nonneg
  have hd : P' - N' = Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) := by
    calc
      P' - N' = Unitary.conjStarAlgAut ℂ (Mat I) U A := by
        simp only [P', N', Unitary.conjStarAlgAut_apply, hA, mul_sub, sub_mul]
      _ = _ := hAH.conjStarAlgAut_star_eigenvectorUnitary
  have he (i : I) : hAH.eigenvalues i = (P' i i).re - (N' i i).re := by
    have hh := congrArg (fun B : Mat I => (B i i).re) hd
    simpa using hh.symm
  rw [traceNorm_eq_sum_abs_eigenvalues A hAH,
    ← rt_unitary_conjugate U P, ← rt_unitary_conjugate U N]
  change (∑ i, |hAH.eigenvalues i|) ≤ Third.rt P' + Third.rt N'
  rw [rt_diag_sum, rt_diag_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [he i]
  have hp' : 0 ≤ (P' i i).re := Complex.re_le_re hp.posSemidef.diag_nonneg
  have hn' : 0 ≤ (N' i i).re := Complex.re_le_re hn.posSemidef.diag_nonneg
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hp', abs_of_nonneg hn'])

/-- The spectral positive and negative parts attain the positive-decomposition
bound, with no nonsingularity assumption. -/
theorem jordan_decomposition (A : Mat I) (hA : A.IsHermitian) :
    0 ≤ A⁺ ∧ 0 ≤ A⁻ ∧ A = A⁺ - A⁻ ∧
      traceNorm A = Third.rt A⁺ + Third.rt A⁻ := by
  refine ⟨CFC.posPart_nonneg A, CFC.negPart_nonneg A,
    (CFC.posPart_sub_negPart A hA).symm, ?_⟩
  rw [traceNorm, ← CFC.posPart_add_negPart A hA, rt_add]

private lemma rt_mul_nonneg (A B : Mat I) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ Third.rt (A * B) := by
  simpa [Third.rt] using Third.tr_mono hA hB

/-- Positive trace-preserving linear maps contract the literal spectral
trace norm on every Hermitian input. Complete positivity is not needed. -/
theorem positive_trace_preserving_contracts [Fintype J] [DecidableEq J]
    (L : Mat I →ₗ[ℂ] Mat J)
    (hpos : ∀ A, 0 ≤ A → 0 ≤ L A)
    (htrace : ∀ A, Third.rt (L A) = Third.rt A)
    (A : Mat I) (hA : A.IsHermitian) : traceNorm (L A) ≤ traceNorm A := by
  obtain ⟨hp, hn, hd, ht⟩ := jordan_decomposition A hA
  calc
    traceNorm (L A) ≤ Third.rt (L A⁺) + Third.rt (L A⁻) :=
      traceNorm_le_of_psd_decomposition _ _ _ (hpos _ hp) (hpos _ hn)
        (by conv_lhs => rw [hd, map_sub])
    _ = Third.rt A⁺ + Third.rt A⁻ := by rw [htrace, htrace]
    _ = traceNorm A := ht.symm

/-- Any finite positive-operator measurement contracts Hermitian trace norm
to the ordinary real `ℓ₁` norm of its outcome weights. -/
theorem measurement_l1_le {S : Type} [Fintype S]
    (E : S → Mat I) (hE : ∀ s, 0 ≤ E s) (hcomplete : ∑ s, E s = 1)
    (A : Mat I) (hA : A.IsHermitian) :
    (∑ s, |Third.rt (E s * A)|) ≤ traceNorm A := by
  obtain ⟨hp, hn, hd, ht⟩ := jordan_decomposition A hA
  calc
    (∑ s, |Third.rt (E s * A)|) ≤
        ∑ s, (Third.rt (E s * A⁺) + Third.rt (E s * A⁻)) := by
      apply Finset.sum_le_sum
      intro s _
      conv_lhs => rw [hd, mul_sub, rt_sub]
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (rt_mul_nonneg _ _ (hE s) hp),
          abs_of_nonneg (rt_mul_nonneg _ _ (hE s) hn)])
    _ = Third.rt A⁺ + Third.rt A⁻ := by
      rw [Finset.sum_add_distrib, ← rt_sum, ← rt_sum,
        ← Finset.sum_mul, ← Finset.sum_mul, hcomplete, one_mul, one_mul]
    _ = traceNorm A := ht.symm

/-- A submeasurement is completed by its actual positive remainder effect.
The final absolute value retains probability outside the target support. -/
theorem submeasurement_l1_le {S : Type} [Fintype S]
    (E : S → Mat I) (hE : ∀ s, 0 ≤ E s) (hcomplete : ∑ s, E s ≤ 1)
    (A : Mat I) (hA : A.IsHermitian) :
    (∑ s, |Third.rt (E s * A)|) + |Third.rt ((1 - ∑ s, E s) * A)| ≤
      traceNorm A := by
  let F : Option S → Mat I := fun o => o.elim (1 - ∑ s, E s) E
  have hF (o : Option S) : 0 ≤ F o := by
    cases o with
    | none => exact sub_nonneg.mpr hcomplete
    | some s => exact hE s
  have hf : ∑ o, F o = 1 := by
    simp [F, Fintype.sum_option]
  simpa [F, Fintype.sum_option, add_comm] using measurement_l1_le F hF hf A hA

section Orthogonal
variable {S : Type} [Fintype S] [DecidableEq S]

/-- A real linear combination of an explicitly supplied finite projector
family. The family identities are proved for physical Bell projectors in
the Walsh construction, rather than built into this definition. -/
def weighted (P : S → Mat I) (c : S → ℝ) : Mat I := ∑ s, c s • P s

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
private lemma weighted_adjoint (P : S → Mat I) (hP : ∀ s, (P s).IsHermitian)
    (c : S → ℝ) : (weighted P c)ᴴ = weighted P c := by
  simp [weighted, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, fun s => (hP s).eq]

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
private lemma weighted_nonneg (P : S → Mat I) (hP : ∀ s, 0 ≤ P s)
    (c : S → ℝ) (hc : ∀ s, 0 ≤ c s) : 0 ≤ weighted P c := by
  exact Finset.sum_nonneg fun s _ => ((hP s).posSemidef.smul (hc s)).nonneg

private lemma weighted_mul (P : S → Mat I)
    (horth : ∀ s t, P s * P t = if s = t then P s else 0)
    (c d : S → ℝ) :
    weighted P c * weighted P d = weighted P (fun s => c s * d s) := by
  simp [weighted, Finset.sum_mul, Finset.mul_sum, horth, smul_smul, mul_comm]

omit [DecidableEq S] in
private lemma weighted_mul_zero (P : S → Mat I) (D : Mat I)
    (hPD : ∀ s, P s * D = 0) (c : S → ℝ) : weighted P c * D = 0 := by
  simp [weighted, Finset.sum_mul, hPD]

omit [DecidableEq S] in
private lemma mul_weighted_zero (P : S → Mat I) (D : Mat I)
    (hDP : ∀ s, D * P s = 0) (c : S → ℝ) : D * weighted P c = 0 := by
  simp [weighted, Finset.mul_sum, hDP]

/-- The exact absolute value of a signed spectral sum plus a positive
operator on the orthogonal complement. No trace-norm identity is assumed. -/
theorem abs_weighted_sub_orthogonal (P : S → Mat I)
    (hP : ∀ s, 0 ≤ P s)
    (horth : ∀ s t, P s * P t = if s = t then P s else 0)
    (D : Mat I) (hD : 0 ≤ D) (hPD : ∀ s, P s * D = 0)
    (c : S → ℝ) :
    CFC.abs (weighted P c - D) = weighted P (fun s => |c s|) + D := by
  have hPH (s : S) := (hP s).posSemidef.isHermitian
  have hDH := hD.posSemidef.isHermitian
  have hDP (s : S) : D * P s = 0 := by
    simpa [Matrix.conjTranspose_mul, (hPH s).eq, hDH.eq] using
      congrArg Matrix.conjTranspose (hPD s)
  have habs : weighted P (fun s => |c s|) * weighted P (fun s => |c s|) =
      weighted P c * weighted P c := by
    rw [weighted_mul P horth, weighted_mul P horth]
    congr 1
    funext s
    nlinarith [sq_abs (c s)]
  apply CFC.sqrt_unique (hb := add_nonneg
    (weighted_nonneg P hP _ (fun s => abs_nonneg (c s))) hD)
  change (weighted P (fun s => |c s|) + D) * (weighted P (fun s => |c s|) + D) =
    (weighted P c - D)ᴴ * (weighted P c - D)
  rw [Matrix.conjTranspose_sub, weighted_adjoint P hPH, hDH.eq,
    add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub,
    weighted_mul_zero P D hPD, mul_weighted_zero P D hDP,
    weighted_mul_zero P D hPD, mul_weighted_zero P D hDP, habs]
  abel

/-- The exact trace-distance ingredient for Bell outputs: a signed sum of
orthogonal unit-trace projectors and positive mass on its complement. -/
theorem traceNorm_weighted_sub_orthogonal (P : S → Mat I)
    (hP : ∀ s, 0 ≤ P s)
    (horth : ∀ s t, P s * P t = if s = t then P s else 0)
    (htrace : ∀ s, Third.rt (P s) = 1)
    (D : Mat I) (hD : 0 ≤ D) (hPD : ∀ s, P s * D = 0)
    (c : S → ℝ) :
    traceNorm (weighted P c - D) = (∑ s, |c s|) + Third.rt D := by
  rw [traceNorm, abs_weighted_sub_orthogonal P hP horth D hD hPD c, rt_add]
  simp [weighted, rt_sum, rt_smul, htrace]

/-- Orthogonal positive projectors form a submeasurement on the actual
matrix space; the orthogonal-complement effect is positive. -/
theorem sum_projectors_le_one (P : S → Mat I)
    (hP : ∀ s, 0 ≤ P s)
    (horth : ∀ s t, P s * P t = if s = t then P s else 0) :
    ∑ s, P s ≤ 1 := by
  let Q := ∑ s, P s
  have hQ : Q.IsHermitian := (Finset.sum_nonneg fun s _ => hP s).posSemidef.isHermitian
  have hQQ : Q * Q = Q := by
    simpa [weighted, Q] using weighted_mul P horth (fun _ => 1) (fun _ => 1)
  have h := (Matrix.posSemidef_conjTranspose_mul_self (1 - Q)).nonneg
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ.eq,
    sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hQQ] at h
  have hh : 0 ≤ 1 - Q := by convert h using 1; abel
  exact sub_nonneg.mp hh

omit [DecidableEq I] [DecidableEq S] in
private lemma rt_weighted (P : S → Mat I) (c : S → ℝ)
    (htrace : ∀ s, Third.rt (P s) = 1) :
    Third.rt (weighted P c) = ∑ s, c s := by
  simp [weighted, rt_sum, rt_smul, htrace]

/-- Measuring an orthogonal unit-trace projector mixture reads its actual
coefficients, even when those coefficients have mixed signs. -/
theorem weighted_measurement (P : S → Mat I)
    (horth : ∀ s t, P s * P t = if s = t then P s else 0)
    (htrace : ∀ s, Third.rt (P s) = 1) (c : S → ℝ) (s : S) :
    Third.rt (P s * weighted P c) = c s := by
  simp [weighted, Finset.mul_sum, horth, rt_smul, htrace]

/-- Exact trace distance for a subnormalized spectral mixture completed by
positive mass orthogonal to its spectral projectors. -/
theorem traceDistance_completion (P : S → Mat I)
    (hP : ∀ s, 0 ≤ P s)
    (horth : ∀ s t, P s * P t = if s = t then P s else 0)
    (htrace : ∀ s, Third.rt (P s) = 1)
    (p q : S → ℝ) (Y : Mat I) (hYtrace : Third.rt Y = 1)
    (hD : 0 ≤ Y - weighted P q)
    (hPD : ∀ s, P s * (Y - weighted P q) = 0) :
    traceDistance (weighted P p) Y =
      ((∑ s, |p s - q s|) + 1 - ∑ s, q s) / 2 := by
  have he : weighted P p - Y =
      weighted P (fun s => p s - q s) - (Y - weighted P q) := by
    simp only [weighted, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [traceDistance, he,
    traceNorm_weighted_sub_orthogonal P hP horth htrace _ hD hPD,
    rt_sub, hYtrace, rt_weighted P q htrace]
  ring

/-- Measuring a positive normalized state in an orthogonal projector family
and its complement gives the full finite Bell-program error as a lower
bound on actual trace distance. -/
theorem traceDistance_measurement_lower (P : S → Mat I)
    (hP : ∀ s, 0 ≤ P s)
    (horth : ∀ s t, P s * P t = if s = t then P s else 0)
    (htrace : ∀ s, Third.rt (P s) = 1)
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hpsum : ∑ s, p s = 1)
    (Y : Mat I) (hY : 0 ≤ Y) (hYtrace : Third.rt Y = 1) :
    ((∑ s, |p s - Third.rt (P s * Y)|) + 1 - ∑ s, Third.rt (P s * Y)) / 2 ≤
      traceDistance (weighted P p) Y := by
  have htotal := sum_projectors_le_one P hP horth
  have hA : (weighted P p - Y).IsHermitian :=
    (weighted_nonneg P hP p hp).posSemidef.isHermitian.sub hY.posSemidef.isHermitian
  have hw (s : S) : Third.rt (P s * (weighted P p - Y)) =
      p s - Third.rt (P s * Y) := by
    rw [mul_sub, rt_sub, weighted_measurement P horth htrace]
  have hrem : Third.rt ((1 - ∑ s, P s) * (weighted P p - Y)) =
      -(1 - ∑ s, Third.rt (P s * Y)) := by
    simp only [mul_sub, sub_mul, one_mul, rt_sub, Finset.sum_mul, rt_sum]
    simp only [weighted_measurement P horth htrace, rt_weighted P p htrace, hpsum, hYtrace]
    ring
  have hmass : 0 ≤ 1 - ∑ s, Third.rt (P s * Y) := by
    have hh := rt_mul_nonneg (1 - ∑ s, P s) Y (sub_nonneg.mpr htotal) hY
    simpa [sub_mul, one_mul, rt_sub, Finset.sum_mul, rt_sum, hYtrace] using hh
  have h := submeasurement_l1_le P hP htotal (weighted P p - Y) hA
  simp only [hw, hrem, abs_neg, abs_of_nonneg hmass] at h
  unfold traceDistance
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  linarith

end Orthogonal

end Extensions.BellTraceNorm
