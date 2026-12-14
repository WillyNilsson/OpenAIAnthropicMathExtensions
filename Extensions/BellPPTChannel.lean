import Extensions.BellCoefficient
import Extensions.BellChannelInput

/-!
# A completely PPT-preserving formation channel

The measure-and-prepare map is represented by its explicit Choi matrix.
Ordinary complete positivity, trace preservation and complete positivity
after partial-transpose conjugation follow from separately proved matrix
identities and the Kraus theorem in `BellChannelCore`.
-/

noncomputable section

namespace Extensions
namespace BellPPTChannel

open Matrix Finset BellCompletion BellDilution BellChannelCore BellChannelInput
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker

section General
variable {In Out : Type} [Fintype In] [Fintype Out]

omit [Fintype In] in
lemma outputTrace_add (A B : Mat (In × Out)) :
    outputTrace (A + B) = outputTrace A + outputTrace B := by
  ext i j
  simp [outputTrace, Finset.sum_add_distrib]

omit [Fintype In] in
lemma outputTrace_kronecker (A : Mat In) (B : Mat Out) :
    outputTrace (A ⊗ₖ B) = B.trace • A := by
  ext i j
  simp only [outputTrace, Matrix.of_apply, Matrix.kronecker_apply,
    Matrix.smul_apply, Matrix.trace, Matrix.diag, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

omit [Fintype Out] in
lemma fromChoi_add (A B : Mat (In × Out)) (rho : Mat In) :
    fromChoi (A + B) rho = fromChoi A rho + fromChoi B rho := by
  ext a b
  simp [fromChoi, add_mul, Finset.sum_add_distrib]

omit [Fintype Out] in
lemma fromChoi_kronecker (A : Mat In) (B : Mat Out) (rho : Mat In) :
    fromChoi (A ⊗ₖ B) rho = (Aᵀ * rho).trace • B := by
  ext a b
  simp only [fromChoi, Matrix.of_apply, Matrix.kronecker_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The matrix action is a complex linear map. -/
def fromChoiLinear (J : Mat (In × Out)) : Mat In →ₗ[ℂ] Mat Out where
  toFun := fromChoi J
  map_add' rho sigma := by
    ext a b
    simp [fromChoi, mul_add, Finset.sum_add_distrib]
  map_smul' z rho := by
    ext a b
    simp [fromChoi, Finset.mul_sum, mul_left_comm]

end General

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- Partial transpose on the first input and first output laboratories of
the Choi matrix, in input-output index order. -/
def pptChoi (J : Mat ((K × K) × (I × I))) : Mat ((K × K) × (I × I)) :=
  Matrix.of fun p q =>
    J ((q.1.1,p.1.2),(q.2.1,p.2.2)) ((p.1.1,q.1.2),(p.2.1,q.2.2))

omit [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] in
lemma pptChoi_add (A B : Mat ((K × K) × (I × I))) :
    pptChoi (A + B) = pptChoi A + pptChoi B := rfl

omit [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] in
lemma pptChoi_kronecker (A : Mat (K × K)) (B : Mat (I × I)) :
    pptChoi (A ⊗ₖ B) = Third.pt A ⊗ₖ Third.pt B := rfl

omit [DecidableEq K] [Fintype I] [DecidableEq I] in
/-- The Choi partial transpose is exactly the partial-transpose conjugate
of the physical input-output map. -/
theorem pptChoi_action (J : Mat ((K × K) × (I × I))) (rho : Mat (K × K)) :
    fromChoi (pptChoi J) rho = Third.pt (fromChoi J (Third.pt rho)) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [fromChoi, pptChoi, Third.pt, Matrix.of_apply, Fintype.sum_prod_type]
  calc
    _ = ∑ ib : K, ∑ ia : K, ∑ ja : K, ∑ jb : K,
        J ((ja,ib),(c,b)) ((ia,jb),(a,d)) * rho (ia,ib) (ja,jb) := Finset.sum_comm
    _ = ∑ ib : K, ∑ ja : K, ∑ ia : K, ∑ jb : K,
        J ((ja,ib),(c,b)) ((ia,jb),(a,d)) * rho (ia,ib) (ja,jb) := by
      apply Finset.sum_congr rfl
      intro ib _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Choi matrix of the resource-projector test followed by preparation of
`Y` on acceptance and `tau` on rejection. -/
def prepareChoi (Y tau : Mat (I × I)) : Mat ((K × K) × (I × I)) :=
  (bell : Mat (K × K)) ⊗ₖ Y + ((1 : Mat (K × K)) - bell) ⊗ₖ tau

omit [DecidableEq I] in
lemma prepareChoi_nonneg [Nonempty K] (Y tau : Mat (I × I))
    (hY : 0 ≤ Y) (htau : 0 ≤ tau) : 0 ≤ (prepareChoi Y tau : Mat ((K × K) × (I × I))) := by
  exact add_nonneg (bell_nonneg.posSemidef.kronecker hY.posSemidef).nonneg
    (one_sub_bell_nonneg.posSemidef.kronecker htau.posSemidef).nonneg

omit [DecidableEq I] in
lemma prepareChoi_outputTrace (Y tau : Mat (I × I))
    (hY : 0 ≤ Y) (htau : 0 ≤ tau) (hYn : Third.rt Y = 1) (htaun : Third.rt tau = 1) :
    outputTrace (prepareChoi Y tau : Mat ((K × K) × (I × I))) = 1 := by
  rw [prepareChoi, outputTrace_add, outputTrace_kronecker, outputTrace_kronecker,
    trace_eq_one_of_nonneg Y hY hYn, trace_eq_one_of_nonneg tau htau htaun]
  simp

omit [Fintype I] [DecidableEq I] in
lemma prepareChoi_on_bell [Nonempty K] (Y tau : Mat (I × I)) :
    fromChoi (prepareChoi Y tau : Mat ((K × K) × (I × I))) bell = Y := by
  rw [prepareChoi, fromChoi_add, fromChoi_kronecker, fromChoi_kronecker,
    bell_transpose, Matrix.transpose_sub, Matrix.transpose_one, bell_transpose,
    bell_idempotent, bell_trace, sub_mul, one_mul, bell_idempotent, sub_self]
  simp

omit [DecidableEq I] in
/-- Positive swap sectors give a positive partially transposed Choi matrix.
This establishes the actual PPT condition on the complete channel. -/
theorem prepareChoi_ppt [Nonempty K] (Y tau : Mat (I × I))
    (hplus : 0 ≤ ((Fintype.card K : ℝ) - 1) • Third.pt tau + Third.pt Y)
    (hminus : 0 ≤ ((Fintype.card K : ℝ) + 1) • Third.pt tau - Third.pt Y) :
    0 ≤ pptChoi (prepareChoi Y tau : Mat ((K × K) × (I × I))) := by
  have hsector := add_nonneg
    ((one_add_swap_nonneg (I := K)).posSemidef.kronecker hplus.posSemidef).nonneg
    ((one_sub_swap_nonneg (I := K)).posSemidef.kronecker hminus.posSemidef).nonneg
  have h := (hsector.posSemidef.smul
    (by positivity : (0 : ℝ) ≤ (2 * (Fintype.card K : ℝ))⁻¹)).nonneg
  convert h using 1
  rw [prepareChoi, pptChoi_add, pptChoi_kronecker, pptChoi_kronecker,
    bell_pt, pt_sub, BellDilution.pt_one, bell_pt]
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply]
  simp only [Complex.real_smul]
  push_cast
  have hd : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  ring

/-- A finite quantum channel with positive ordinary and partially transposed
Choi matrices. Its actual amplified positivity is proved below. -/
structure PPTChannel where
  choi : Mat ((K × K) × (I × I))
  positive : 0 ≤ choi
  normalized : outputTrace choi = 1
  ppt_positive : 0 ≤ pptChoi choi

namespace PPTChannel

def map (L : PPTChannel (K := K) (I := I)) : Mat (K × K) →ₗ[ℂ] Mat (I × I) :=
  fromChoiLinear L.choi

omit [DecidableEq I] in
theorem trace_preserving (L : PPTChannel (K := K) (I := I)) (rho : Mat (K × K)) :
    (L.map rho).trace = rho.trace := BellChannelCore.trace_preserving _ L.normalized _

theorem completely_positive {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    (L : PPTChannel (K := K) (I := I)) (rho : Mat (Anc × (K × K))) (h : 0 ≤ rho) :
    0 ≤ amplify L.choi rho := BellChannelCore.completely_positive _ L.positive _ h

theorem transpose_completely_positive {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    (L : PPTChannel (K := K) (I := I)) (rho : Mat (Anc × (K × K))) (h : 0 ≤ rho) :
    0 ≤ amplify (pptChoi L.choi) rho :=
  BellChannelCore.completely_positive _ L.ppt_positive _ h

omit [DecidableEq I] in
theorem transpose_action (L : PPTChannel (K := K) (I := I)) (rho : Mat (K × K)) :
    fromChoi (pptChoi L.choi) rho = Third.pt (L.map (Third.pt rho)) := pptChoi_action _ _

end PPTChannel

/-- Every completion certificate with resource dimension greater than one
produces an actual completely PPT-preserving trace-preserving channel. -/
theorem channel_of_completion_gt_one [Nontrivial K] [Nonempty I]
    {C : Matrix I I ℝ} (h : CompletionCertificate C (Fintype.card K : ℝ)) :
    ∃ L : PPTChannel (K := K) (I := I), L.map bell = h.state := by
  have hM : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨tau, htau, htaun, hp, hm⟩ := CompletionCertificate.dilution h hM
  refine ⟨{
    choi := prepareChoi h.state tau
    positive := prepareChoi_nonneg _ _ h.state_nonneg htau
    normalized := prepareChoi_outputTrace _ _ h.state_nonneg htau h.state_trace htaun
    ppt_positive := prepareChoi_ppt _ _ hp hm
  }, ?_⟩
  exact prepareChoi_on_bell _ _

/-- At resource dimension one, trace saturation forces the positive cover
to equal the state. Thus the state itself is PPT; no singular dilution
denominator is used at this endpoint. -/
theorem completion_one_ppt {C : Matrix I I ℝ} {M : ℝ}
    (h : CompletionCertificate C M) (hM : M = 1) : 0 ≤ Third.pt h.state := by
  have hdom : h.state ≤ h.cover := by simpa [hM] using h.domination
  have hpos : 0 ≤ h.cover - h.state := sub_nonneg.mpr hdom
  have hzeroR : Third.rt (h.cover - h.state) = 0 := by
    have hp := Third.tr_nonneg hpos
    have ht : Third.rt h.cover ≤ 1 := h.cover_trace.trans (le_of_eq hM)
    rw [rt_sub, h.state_trace] at hp ⊢
    linarith
  have hzeroC : (h.cover - h.state).trace = 0 := by
    apply Complex.ext
    · exact hzeroR
    · exact (Complex.nonneg_iff.mp hpos.posSemidef.trace_nonneg).2.symm
  have heq : h.cover = h.state :=
    sub_eq_zero.mp (hpos.posSemidef.trace_eq_zero_iff.mp hzeroC)
  have hp := h.pt_lower
  rw [heq] at hp
  have hh := (hp.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).nonneg
  convert hh using 1
  module

/-- Constant preparation of a PPT state is a completely PPT-preserving
channel in every nonzero input dimension. -/
def constantChannel (Y : Mat (I × I)) (hY : 0 ≤ Y) (hn : Third.rt Y = 1)
    (hpt : 0 ≤ Third.pt Y) : PPTChannel (K := K) (I := I) where
  choi := (1 : Mat (K × K)) ⊗ₖ Y
  positive := (Matrix.PosSemidef.one.kronecker hY.posSemidef).nonneg
  normalized := by
    rw [outputTrace_kronecker, trace_eq_one_of_nonneg Y hY hn, one_smul]
  ppt_positive := by
    rw [pptChoi_kronecker, BellDilution.pt_one]
    exact (Matrix.PosSemidef.one.kronecker hpt.posSemidef).nonneg

omit [DecidableEq I] in
theorem constantChannel_on_bell [Nonempty K] (Y : Mat (I × I))
    (hY : 0 ≤ Y) (hn : Third.rt Y = 1) (hpt : 0 ≤ Third.pt Y) :
    (constantChannel (K := K) Y hY hn hpt).map bell = Y := by
  change fromChoi ((1 : Mat (K × K)) ⊗ₖ Y) bell = Y
  rw [fromChoi_kronecker, Matrix.transpose_one, one_mul, bell_trace, one_smul]

/-- Physical preparation for every positive integer resource dimension,
including the constant-channel endpoint at dimension one. -/
theorem channel_of_completion [Nonempty K] [Nonempty I]
    {C : Matrix I I ℝ} (h : CompletionCertificate C (Fintype.card K : ℝ)) :
    ∃ L : PPTChannel (K := K) (I := I), L.map bell = h.state := by
  by_cases hdim : (1 : ℝ) < Fintype.card K
  · have hn : 1 < Fintype.card K := by exact_mod_cast hdim
    let : Nontrivial K := Fintype.one_lt_card_iff_nontrivial.mp hn
    exact channel_of_completion_gt_one h
  · have hlo : (1 : ℝ) ≤ Fintype.card K := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := K)))
    have heq : (Fintype.card K : ℝ) = 1 := by linarith
    have hpt := completion_one_ppt h heq
    exact ⟨constantChannel h.state h.state_nonneg h.state_trace hpt,
      constantChannel_on_bell _ _ _ _⟩

/-- Finite physical achievability from the real constant-diagonal,
uniform-absolute-row data of a Bell-sign coefficient matrix. -/
theorem formation_channel [Nonempty K] [Nontrivial I]
    (C : Matrix I I ℝ) (hC : 0 ≤ C.map Complex.ofReal)
    (hs : ∀ i j, C j i = C i j) {a b : ℝ}
    (hd : ∀ i, C i i = a) (ha : 0 ≤ a)
    (hrow : ∀ i, ∑ j, |C i j| = b)
    (hmass : (Fintype.card I : ℝ) * a ≤ 1)
    (hbudget : budget C ≤ Fintype.card K) :
    ∃ L : PPTChannel (K := K) (I := I),
      0 ≤ L.map bell ∧ Third.rt (L.map bell) = 1 ∧
      (∀ i j, L.map bell (i,i) (j,j) = (C i j : ℂ)) ∧
      0 ≤ L.map bell - core C ∧
      ∀ p q, p ≠ q → L.map bell p q = core C p q := by
  have hM : (1 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := K)))
  obtain ⟨h⟩ := BellCoefficient.completion_of_uniform_rows C hC hs hd ha hrow hmass hM hbudget
  obtain ⟨L, hL⟩ := channel_of_completion h
  refine ⟨L, ?_⟩
  rw [hL]
  exact ⟨h.state_nonneg, h.state_trace, h.equal_entries, h.added_nonneg, h.off_diagonal⟩

end BellPPTChannel

end Extensions
