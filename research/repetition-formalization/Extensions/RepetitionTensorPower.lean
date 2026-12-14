import Extensions.RepetitionPrefactor
import Mathlib.Analysis.Matrix.PosDef

/-!
# Actual tensor-power local norms

The sequence in this file is the positive local Hilbert--Schmidt norm of
the literal regrouped matrix tensor powers. Products of actual positive
normalized local tests give its supermultiplicativity.
-/

noncomputable section

namespace Extensions.RepetitionTensorPower

open Matrix Finset
open RepetitionPolar RepetitionPrefactor
open scoped Classical MatrixOrder ComplexOrder Kronecker

section MatrixReindex

variable {I J : Type} [Fintype I] [Fintype J]

theorem trace_submatrix_equiv (e : I ≃ J) (A : Matrix J J ℂ) :
    (A.submatrix e e).trace = A.trace := e.sum_comp (fun j => A j j)

theorem rt_submatrix_equiv (e : I ≃ J) (A : Matrix J J ℂ) :
    Third.rt (A.submatrix e e) = Third.rt A := by
  simp only [Third.rt, trace_submatrix_equiv]

theorem hsSq_submatrix_equiv (e : I ≃ J) (A : Matrix J J ℂ) :
    hsSq (A.submatrix e e) = hsSq A := by
  rw [hsSq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    rt_submatrix_equiv]
  rfl

theorem rt_mul_nonneg (A B : Matrix I I ℂ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ Third.rt (A * B) := by
  simpa only [Matrix.mul_zero, Third.rt, Matrix.trace_zero, Complex.zero_re] using
    Third.tr_mono hA hB

theorem trace_mul_im_eq_zero (A B : Matrix I I ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star ((A * B).trace) = (A * B).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
    Matrix.trace_mul_comm]

end MatrixReindex

/-- A nonnegative scalar can be passed through a finite upper-bound argument
for a real supremum, without assuming existence of a maximizing test. -/
theorem mul_sSup_le {s : Set ℝ} (hs : s.Nonempty) (c N : ℝ)
    (hc : 0 ≤ c) (hN : 0 ≤ N) (h : ∀ a ∈ s, c * a ≤ N) : c * sSup s ≤ N := by
  by_cases hz : c = 0
  · simpa only [hz, zero_mul] using hN
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hz)
  have hb : sSup s ≤ N / c := csSup_le hs fun a ha =>
    (le_div_iff₀ hcpos).mpr (by simpa only [mul_comm] using h a ha)
  simpa only [mul_comm] using (le_div_iff₀ hcpos).mp hb

section LocalNorm

variable {L : Type} [Fintype L] [DecidableEq L]
  {H G : L → Type} [∀ l, Fintype (H l)] [∀ l, Fintype (G l)]

omit [DecidableEq L] [∀ l, Fintype (H l)] [∀ l, Fintype (G l)] in
theorem productMatrix_submatrix (e : ∀ l, G l ≃ H l)
    (A : ∀ l, Matrix (H l) (H l) ℂ) :
    (productMatrix A).submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e) =
      productMatrix (fun l => (A l).submatrix (e l) (e l)) := rfl

theorem positiveLocalNorm_reindex_le (e : ∀ l, G l ≃ H l)
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    positiveLocalNorm (Ω.submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e)) ≤
      positiveLocalNorm Ω := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro r (rfl | ⟨A, hA, hunit, rfl⟩)
  · exact positiveLocalNorm_nonneg Ω
  let B : ∀ l, Matrix (H l) (H l) ℂ := fun l => (A l).submatrix (e l).symm (e l).symm
  have hB (l : L) : 0 ≤ B l := ((hA l).posSemidef.submatrix _).nonneg
  have hBu (l : L) : hsSq (B l) = 1 :=
    (hsSq_submatrix_equiv (e l).symm (A l)).trans (hunit l)
  have he : (productMatrix B).submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e) =
      productMatrix A := by
    ext x y
    change (∏ l, A l ((e l).symm (e l (x l))) ((e l).symm (e l (y l)))) = _
    simp only [Equiv.symm_apply_apply, productMatrix]
  rw [← he, Matrix.submatrix_mul_equiv, rt_submatrix_equiv]
  exact positiveLocalNorm_bound Ω B hB hBu

/-- Independent equivalences of the local basis sets preserve the actual
variational supremum, including degenerate local spaces. -/
theorem positiveLocalNorm_reindex (e : ∀ l, G l ≃ H l)
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    positiveLocalNorm (Ω.submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e)) =
      positiveLocalNorm Ω := by
  apply le_antisymm (positiveLocalNorm_reindex_le e Ω)
  have h := positiveLocalNorm_reindex_le (fun l => (e l).symm)
    (Ω.submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e))
  have he : (Ω.submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e)).submatrix
      (Equiv.piCongrRight (fun l => (e l).symm))
      (Equiv.piCongrRight (fun l => (e l).symm)) = Ω := by
    ext x y
    change Ω (fun l => e l ((e l).symm (x l))) (fun l => e l ((e l).symm (y l))) = Ω x y
    simp only [Equiv.apply_symm_apply]
  rwa [he] at h

theorem positiveLocalNorm_le_sqrt_hsSq
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    positiveLocalNorm Ω ≤ Real.sqrt (hsSq Ω) := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro r (rfl | ⟨A, _, hunit, rfl⟩)
  · exact Real.sqrt_nonneg _
  · exact (Complex.re_le_norm _).trans (normalized_trace_bound Ω A hunit)

theorem rt_smul_real {I : Type} [Fintype I] (c : ℝ) (A : Matrix I I ℂ) :
    Third.rt (c • A) = c * Third.rt A := by
  simp only [Third.rt, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Positive real homogeneity follows from the actual local test supremum. -/
theorem positiveLocalNorm_smul (c : ℝ) (hc : 0 ≤ c)
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    positiveLocalNorm (c • Ω) = c * positiveLocalNorm Ω := by
  apply le_antisymm
  · apply csSup_le (Set.insert_nonempty _ _)
    rintro r (rfl | ⟨A, hA, hunit, rfl⟩)
    · exact mul_nonneg hc (positiveLocalNorm_nonneg Ω)
    · rw [Matrix.smul_mul, rt_smul_real]
      exact mul_le_mul_of_nonneg_left (positiveLocalNorm_bound Ω A hA hunit) hc
  · apply mul_sSup_le (Set.insert_nonempty _ _) c (positiveLocalNorm (c • Ω)) hc
      (positiveLocalNorm_nonneg _)
    rintro r (rfl | ⟨A, hA, hunit, rfl⟩)
    · simpa only [mul_zero] using positiveLocalNorm_nonneg (c • Ω)
    · have h := positiveLocalNorm_bound (c • Ω) A hA hunit
      simpa only [Matrix.smul_mul, rt_smul_real] using h

end LocalNorm

section LocalTensor

variable {L : Type} [Fintype L] [DecidableEq L]
  {H G : L → Type} [∀ l, Fintype (H l)] [∀ l, Fintype (G l)]

def pairEquiv : (∀ l, H l × G l) ≃ ((∀ l, H l) × (∀ l, G l)) where
  toFun x := (fun l => (x l).1, fun l => (x l).2)
  invFun x l := (x.1 l, x.2 l)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two operators tensor together while the laboratories remain grouped. -/
def localTensor (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Ψ : Matrix (∀ l, G l) (∀ l, G l) ℂ) :
    Matrix (∀ l, H l × G l) (∀ l, H l × G l) ℂ :=
  (Ω ⊗ₖ Ψ).submatrix pairEquiv pairEquiv

omit [DecidableEq L] in
theorem localTensor_nonneg (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Ψ : Matrix (∀ l, G l) (∀ l, G l) ℂ) (hΩ : 0 ≤ Ω) (hΨ : 0 ≤ Ψ) :
    0 ≤ localTensor Ω Ψ :=
  ((hΩ.posSemidef.kronecker hΨ.posSemidef).submatrix _).nonneg

omit [DecidableEq L] [∀ l, Fintype (H l)] [∀ l, Fintype (G l)] in
theorem productMatrix_kronecker (A : ∀ l, Matrix (H l) (H l) ℂ)
    (B : ∀ l, Matrix (G l) (G l) ℂ) :
    productMatrix (fun l => A l ⊗ₖ B l) =
      (productMatrix A ⊗ₖ productMatrix B).submatrix pairEquiv pairEquiv := by
  ext x y
  change (∏ l, A l (x l).1 (y l).1 * B l (x l).2 (y l).2) =
    (∏ l, A l (x l).1 (y l).1) * ∏ l, B l (x l).2 (y l).2
  exact Finset.prod_mul_distrib

theorem trace_localTensor_tests
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Ψ : Matrix (∀ l, G l) (∀ l, G l) ℂ)
    (A : ∀ l, Matrix (H l) (H l) ℂ) (B : ∀ l, Matrix (G l) (G l) ℂ) :
    (localTensor Ω Ψ * productMatrix (fun l => A l ⊗ₖ B l)).trace =
      (Ω * productMatrix A).trace * (Ψ * productMatrix B).trace := by
  rw [localTensor, productMatrix_kronecker, Matrix.submatrix_mul_equiv,
    trace_submatrix_equiv, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

theorem rt_localTensor_tests
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Ψ : Matrix (∀ l, G l) (∀ l, G l) ℂ)
    (A : ∀ l, Matrix (H l) (H l) ℂ) (B : ∀ l, Matrix (G l) (G l) ℂ)
    (hΩ : Ω.IsHermitian) (hA : (productMatrix A).IsHermitian) :
    Third.rt (localTensor Ω Ψ * productMatrix (fun l => A l ⊗ₖ B l)) =
      Third.rt (Ω * productMatrix A) * Third.rt (Ψ * productMatrix B) := by
  simp only [Third.rt, trace_localTensor_tests, Complex.mul_re,
    trace_mul_im_eq_zero Ω (productMatrix A) hΩ hA, zero_mul, sub_zero]

/-- Products of actual positive normalized local tests witness
supermultiplicativity, with no optimizer-existence assumption. -/
theorem positiveLocalNorm_localTensor
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Ψ : Matrix (∀ l, G l) (∀ l, G l) ℂ) (hΩ : 0 ≤ Ω) :
    positiveLocalNorm Ω * positiveLocalNorm Ψ ≤ positiveLocalNorm (localTensor Ω Ψ) := by
  rw [mul_comm]
  apply mul_sSup_le (Set.insert_nonempty _ _) (positiveLocalNorm Ψ)
    (positiveLocalNorm (localTensor Ω Ψ)) (positiveLocalNorm_nonneg _)
    (positiveLocalNorm_nonneg _)
  rintro a (rfl | ⟨A, hA, hAu, rfl⟩)
  · simpa only [mul_zero] using positiveLocalNorm_nonneg (localTensor Ω Ψ)
  rw [mul_comm]
  apply mul_sSup_le (Set.insert_nonempty _ _) (Third.rt (Ω * productMatrix A))
    (positiveLocalNorm (localTensor Ω Ψ))
    (rt_mul_nonneg Ω _ hΩ (productMatrix_nonneg A hA)) (positiveLocalNorm_nonneg _)
  rintro b (rfl | ⟨B, hB, hBu, rfl⟩)
  · simpa only [mul_zero] using positiveLocalNorm_nonneg (localTensor Ω Ψ)
  rw [← rt_localTensor_tests Ω Ψ A B hΩ.posSemidef.isHermitian
    (productMatrix_nonneg A hA).posSemidef.isHermitian]
  apply positiveLocalNorm_bound
  · intro l
    exact ((hA l).posSemidef.kronecker (hB l).posSemidef).nonneg
  · intro l
    rw [hsSq_kronecker, hAu l, hBu l, mul_one]

end LocalTensor

section Copies

variable {L K R : Type} [Fintype L] [Fintype K] [Fintype R]
  [DecidableEq L] [DecidableEq K] [DecidableEq R]
  {H : L → Type} [∀ l, Fintype (H l)]

omit [Fintype L] [DecidableEq L] [DecidableEq K] [DecidableEq R]
  [∀ l, Fintype (H l)] in
/-- Reindex the actual copy labels, independently at every laboratory. -/
theorem copies_equiv (e : K ≃ R) (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    copies (K := K) Ω = (copies (K := R) Ω).submatrix
      (Equiv.piCongrRight (fun l => Equiv.arrowCongr e (Equiv.refl (H l))))
      (Equiv.piCongrRight (fun l => Equiv.arrowCongr e (Equiv.refl (H l)))) := by
  ext x y
  change (∏ i : K, Ω (fun l => x l i) (fun l => y l i)) =
    ∏ i : R, Ω (fun l => x l (e.symm i)) (fun l => y l (e.symm i))
  exact (e.symm.prod_comp (fun i => Ω (fun l => x l i) (fun l => y l i))).symm

theorem copies_norm_equiv (e : K ≃ R) (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    positiveLocalNorm (copies (K := K) Ω) = positiveLocalNorm (copies (K := R) Ω) := by
  rw [copies_equiv e Ω, positiveLocalNorm_reindex]

omit [Fintype L] [DecidableEq L] [DecidableEq K] [DecidableEq R]
  [∀ l, Fintype (H l)] in
/-- Splitting a disjoint sum of copy labels gives the literal local tensor
of the two corresponding copied operators. -/
theorem copies_sum (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    copies (K := K ⊕ R) Ω =
      (localTensor (copies (K := K) Ω) (copies (K := R) Ω)).submatrix
        (Equiv.piCongrRight (fun l => Equiv.sumArrowEquivProdArrow K R (H l)))
        (Equiv.piCongrRight (fun l => Equiv.sumArrowEquivProdArrow K R (H l))) := by
  ext x y
  change (∏ i : K ⊕ R, Ω (fun l => x l i) (fun l => y l i)) =
    (∏ i : K, Ω (fun l => x l (Sum.inl i)) (fun l => y l (Sum.inl i))) *
      ∏ i : R, Ω (fun l => x l (Sum.inr i)) (fun l => y l (Sum.inr i))
  exact Fintype.prod_sum_type _

theorem copies_norm_supermultiplicative
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω) :
    positiveLocalNorm (copies (K := K) Ω) * positiveLocalNorm (copies (K := R) Ω) ≤
      positiveLocalNorm (copies (K := K ⊕ R) Ω) := by
  rw [copies_sum, positiveLocalNorm_reindex]
  exact positiveLocalNorm_localTensor _ _ (copies_nonneg Ω hΩ)

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq K] [DecidableEq R]
  [∀ l, Fintype (H l)] in
theorem copies_smul_real (c : ℝ) (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    copies (K := K) (c • Ω) = c ^ Fintype.card K • copies (K := K) Ω := by
  ext x y
  simp only [copies, Matrix.smul_apply, Complex.real_smul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Complex.ofReal_pow]

end Copies

section Sequence

variable {L : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)]

/-- The actual local variational norm of the regrouped n-copy operator. -/
def powerNorm (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (n : ℕ) : ℝ :=
  positiveLocalNorm (copies (K := Fin n) Ω)

theorem copies_norm_eq_powerNorm {K : Type} [Fintype K] [DecidableEq K]
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    positiveLocalNorm (copies (K := K) Ω) = powerNorm Ω (Fintype.card K) :=
  copies_norm_equiv (Fintype.equivFin K) Ω

theorem powerNorm_nonneg (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (n : ℕ) :
    0 ≤ powerNorm Ω n := positiveLocalNorm_nonneg _

theorem powerNorm_supermultiplicative
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω) (m n : ℕ) :
    powerNorm Ω m * powerNorm Ω n ≤ powerNorm Ω (m + n) := by
  change positiveLocalNorm (copies (K := Fin m) Ω) *
    positiveLocalNorm (copies (K := Fin n) Ω) ≤
    positiveLocalNorm (copies (K := Fin (m + n)) Ω)
  exact (copies_norm_supermultiplicative (L := L) (H := H) (K := Fin m) (R := Fin n) Ω hΩ).trans_eq
    (copies_norm_equiv (L := L) (H := H)
      (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)) Ω)

theorem powerNorm_one (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    powerNorm Ω 1 = positiveLocalNorm Ω := by
  have he : copies (K := Fin 1) Ω =
      Ω.submatrix (Equiv.piCongrRight (fun l => Equiv.funUnique (Fin 1) (H l)))
        (Equiv.piCongrRight (fun l => Equiv.funUnique (Fin 1) (H l))) := by
    ext x y
    simp only [copies, Fin.prod_univ_one]
    rfl
  rw [powerNorm, he, positiveLocalNorm_reindex]

theorem positiveLocalNorm_one_of_unique [∀ l, Unique (H l)] :
    positiveLocalNorm (1 : Matrix (∀ l, H l) (∀ l, H l) ℂ) = 1 := by
  have hhs (l : L) : hsSq (1 : Matrix (H l) (H l) ℂ) = 1 := by
    simp [hsSq, Third.rt]
  have hglobal : hsSq (1 : Matrix (∀ l, H l) (∀ l, H l) ℂ) = 1 := by
    simp [hsSq, Third.rt]
  apply le_antisymm
  · simpa only [hglobal, Real.sqrt_one] using
      positiveLocalNorm_le_sqrt_hsSq (1 : Matrix (∀ l, H l) (∀ l, H l) ℂ)
  · have hP : productMatrix (fun l => (1 : Matrix (H l) (H l) ℂ)) = 1 := by
      ext x y
      have he : x = y := Subsingleton.elim _ _
      subst y
      simp [productMatrix]
    have h := positiveLocalNorm_bound (1 : Matrix (∀ l, H l) (∀ l, H l) ℂ)
      (fun l => (1 : Matrix (H l) (H l) ℂ)) (fun _ => zero_le_one) hhs
    simpa [hP, Third.rt] using h

theorem powerNorm_zero (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    powerNorm Ω 0 = 1 := by
  have he : copies (K := Fin 0) Ω =
      (1 : Matrix (∀ l, Fin 0 → H l) (∀ l, Fin 0 → H l) ℂ) := by
    ext x y
    have hxy : x = y := Subsingleton.elim _ _
    subst y
    simp [copies]
  rw [powerNorm, he]
  have hhs : hsSq (1 : Matrix (∀ l, Fin 0 → H l) (∀ l, Fin 0 → H l) ℂ) = 1 := by
    simp [hsSq, Third.rt]
  apply le_antisymm
  · simpa only [hhs, Real.sqrt_one] using
      positiveLocalNorm_le_sqrt_hsSq
        (1 : Matrix (∀ l, Fin 0 → H l) (∀ l, Fin 0 → H l) ℂ)
  · have hP : productMatrix (fun l => (1 : Matrix (Fin 0 → H l) (Fin 0 → H l) ℂ)) = 1 := by
      ext x y
      have hxy : x = y := Subsingleton.elim _ _
      subst y
      simp [productMatrix]
    have hunit (l : L) : hsSq (1 : Matrix (Fin 0 → H l) (Fin 0 → H l) ℂ) = 1 := by
      simp [hsSq, Third.rt]
    have htest := positiveLocalNorm_bound
      (1 : Matrix (∀ l, Fin 0 → H l) (∀ l, Fin 0 → H l) ℂ)
      (fun l => (1 : Matrix (Fin 0 → H l) (Fin 0 → H l) ℂ)) (fun _ => zero_le_one) hunit
    simpa [hP, Third.rt, Fintype.card_pi] using htest

theorem powerNorm_smul (c : ℝ) (hc : 0 ≤ c)
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (n : ℕ) :
    powerNorm (c • Ω) n = c^n * powerNorm Ω n := by
  rw [powerNorm, copies_smul_real, positiveLocalNorm_smul _ (pow_nonneg hc _)]
  simp only [Fintype.card_fin, powerNorm]

theorem positiveLocalNorm_zero :
    positiveLocalNorm (0 : Matrix (∀ l, H l) (∀ l, H l) ℂ) = 0 := by
  simpa only [zero_smul, zero_mul] using
    positiveLocalNorm_smul 0 (le_refl 0) (0 : Matrix (∀ l, H l) (∀ l, H l) ℂ)

theorem powerNorm_zero_operator (n : ℕ) :
    powerNorm (0 : Matrix (∀ l, H l) (∀ l, H l) ℂ) n = 0^n := by
  cases n with
  | zero => simp [powerNorm_zero]
  | succ n =>
    have hz : copies (K := Fin (n + 1)) (0 : Matrix (∀ l, H l) (∀ l, H l) ℂ) = 0 := by
      ext x y
      simp [copies]
    rw [powerNorm, hz, positiveLocalNorm_zero]
    simp

theorem one_copy_power_le_powerNorm
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω) (n : ℕ) :
    positiveLocalNorm Ω ^ n ≤ powerNorm Ω n := by
  induction n with
  | zero => simp [powerNorm_zero]
  | succ n ih =>
    calc
      positiveLocalNorm Ω ^ (n + 1) = positiveLocalNorm Ω ^ n * powerNorm Ω 1 := by
        rw [pow_succ, powerNorm_one]
      _ ≤ powerNorm Ω n * powerNorm Ω 1 :=
        mul_le_mul_of_nonneg_right ih (powerNorm_nonneg Ω 1)
      _ ≤ powerNorm Ω (n + 1) := powerNorm_supermultiplicative Ω hΩ n 1

omit [DecidableEq L] [∀ l, Fintype (H l)] in
theorem productMatrix_single (e : ∀ l, H l) :
    productMatrix (fun l => Matrix.single (e l) (e l) (1 : ℂ)) = Matrix.single e e 1 := by
  ext x y
  simp only [productMatrix, Matrix.single_apply, Fintype.prod_boole,
    forall_and, ← funext_iff]

/-- A nonzero positive operator has an actual positive normalized local
basis-projector test with strictly positive score. -/
theorem positiveLocalNorm_pos (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hΩ : 0 ≤ Ω) (hne : Ω ≠ 0) : 0 < positiveLocalNorm Ω := by
  have ht := Complex.nonneg_iff.mp hΩ.posSemidef.trace_nonneg
  have hn : Ω.trace.re ≠ 0 := by
    intro hr
    apply hne
    apply hΩ.posSemidef.trace_eq_zero_iff.mp
    apply Complex.ext
    · exact hr
    · exact ht.2.symm
  have hp : 0 < Ω.trace.re := lt_of_le_of_ne ht.1 (Ne.symm hn)
  have hd (x : ∀ l, H l) : 0 ≤ (Ω x x).re :=
    (Complex.nonneg_iff.mp (show 0 ≤ Ω x x from hΩ.posSemidef.diag_nonneg)).1
  have hsum : 0 < ∑ x, (Ω x x).re := by
    simpa only [Matrix.trace, Matrix.diag, Complex.re_sum] using hp
  obtain ⟨e, _, he⟩ := (Finset.sum_pos_iff_of_nonneg (fun x _ => hd x)).mp hsum
  let A : ∀ l, Matrix (H l) (H l) ℂ := fun l => Matrix.single (e l) (e l) 1
  have hA (l : L) : 0 ≤ A l := by
    have h := (Matrix.posSemidef_self_mul_conjTranspose (A l)).nonneg
    simpa only [A, Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same,
      mul_one] using h
  have hAu (l : L) : hsSq (A l) = 1 := by
    simp only [A, hsSq, Third.rt, Matrix.conjTranspose_single, star_one,
      Matrix.single_mul_single_same, mul_one, Matrix.trace_single_eq_same, Complex.one_re]
  have htest := positiveLocalNorm_bound Ω A hA hAu
  have hscore : Third.rt (Ω * productMatrix A) = (Ω e e).re := by
    simp only [A, productMatrix_single, Third.rt, Matrix.trace_mul_single,
      MulOpposite.op_one, one_smul]
  rw [hscore] at htest
  exact he.trans_le htest

theorem powerNorm_pos (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hΩ : 0 ≤ Ω) (hne : Ω ≠ 0) (n : ℕ) : 0 < powerNorm Ω n :=
  (pow_pos (positiveLocalNorm_pos Ω hΩ hne) n).trans_le
    (one_copy_power_le_powerNorm Ω hΩ n)

end Sequence

end Extensions.RepetitionTensorPower
