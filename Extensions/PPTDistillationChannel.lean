import Extensions.BellChannelRepresentation

/-!
# The constructive Rains distillation test

The input laboratories have arbitrary, independently chosen finite index
types `A` and `B`. A feasible Rains effect defines an actual completely
PPT-preserving trace-preserving channel to a maximally entangled target.
This is the finite test theorem of Rains, not a new asymptotic result.
-/

noncomputable section

namespace Extensions.PPTDistillationChannel

open Matrix Finset BellCompletion BellChannelCore BellChannelInput BellPPTChannel
open BellChannelRepresentation (CompletelyPositive)
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker

section PartialTranspose

variable {A B C D : Type}

/-- Actual partial transpose on the first of two arbitrary laboratories. -/
def ptLinear : Mat (A × B) →ₗ[ℂ] Mat (A × B) where
  toFun := Third.pt
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Partial-transpose conjugation without equating either pair of local
dimensions or the input and output spaces. -/
def transposeConjugate (F : Mat (A × B) →ₗ[ℂ] Mat (C × D)) :
    Mat (A × B) →ₗ[ℂ] Mat (C × D) :=
  ptLinear.comp (F.comp ptLinear)

/-- Partial transpose on the input first laboratory and output first
laboratory of a Choi matrix, in input-output index order. -/
def pptChoi (J : Mat ((A × B) × (C × D))) : Mat ((A × B) × (C × D)) :=
  Matrix.of fun p q =>
    J ((q.1.1,p.1.2),(q.2.1,p.2.2)) ((p.1.1,q.1.2),(p.2.1,q.2.2))

private lemma pptChoi_add (X Y : Mat ((A × B) × (C × D))) :
    pptChoi (X + Y) = pptChoi X + pptChoi Y := rfl

private lemma pptChoi_kronecker (X : Mat (A × B)) (Y : Mat (C × D)) :
    pptChoi (X ⊗ₖ Y) = Third.pt X ⊗ₖ Third.pt Y := rfl

private lemma pt_add (X Y : Mat (A × B)) : Third.pt (X + Y) = Third.pt X + Third.pt Y := rfl
private lemma pt_sub (X Y : Mat (A × B)) : Third.pt (X - Y) = Third.pt X - Third.pt Y := rfl
private lemma pt_smul (t : ℝ) (X : Mat (A × B)) : Third.pt (t • X) = t • Third.pt X := rfl
private lemma pt_transpose (X : Mat (A × B)) : Third.pt Xᵀ = (Third.pt X)ᵀ := rfl

variable [DecidableEq A] [DecidableEq B]

private lemma pt_one : Third.pt (1 : Mat (A × B)) = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [Third.pt, Matrix.one_apply, eq_comm]

variable [Fintype A] [Fintype B]

omit [DecidableEq A] [DecidableEq B] in
/-- Choi partial transpose is exactly the unrestricted operational conjugate. -/
theorem pptChoi_action (J : Mat ((A × B) × (C × D))) (rho : Mat (A × B)) :
    fromChoi (pptChoi J) rho = Third.pt (fromChoi J (Third.pt rho)) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [fromChoi, pptChoi, Third.pt, Matrix.of_apply, Fintype.sum_prod_type]
  calc
    _ = ∑ ib : B, ∑ ia : A, ∑ ja : A, ∑ jb : B,
        J ((ja,ib),(c,b)) ((ia,jb),(a,d)) * rho (ia,ib) (ja,jb) := Finset.sum_comm
    _ = ∑ ib : B, ∑ ja : A, ∑ ia : A, ∑ jb : B,
        J ((ja,ib),(c,b)) ((ia,jb),(a,d)) * rho (ia,ib) (ja,jb) := by
      apply Finset.sum_congr rfl
      intro ib _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [DecidableEq A] [DecidableEq B] in
theorem transposeConjugate_fromChoi (J : Mat ((A × B) × (C × D))) :
    transposeConjugate (fromChoiLinear J) = fromChoiLinear (pptChoi J) := by
  ext rho p q
  exact congrArg (fun X : Mat (C × D) => X p q) (pptChoi_action J rho).symm

end PartialTranspose

variable {A B K : Type} [Fintype A] [Fintype B] [Fintype K]
  [DecidableEq A] [DecidableEq B] [DecidableEq K]

/-- The literal finite Rains semidefinite constraints. -/
def testFeasible (M : ℝ) (T : Mat (A × B)) : Prop :=
  0 ≤ T ∧ T ≤ 1 ∧ -(M⁻¹ • (1 : Mat (A × B))) ≤ Third.pt T ∧
    Third.pt T ≤ M⁻¹ • (1 : Mat (A × B))

/-- The normalized complement of the maximally entangled target. -/
def orthogonalState : Mat (K × K) :=
  (((Fintype.card K : ℝ) ^ 2 - 1)⁻¹) • (1 - bell)

theorem orthogonalState_nonneg [Nontrivial K] : 0 ≤ (orthogonalState : Mat (K × K)) := by
  have hM : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  exact (one_sub_bell_nonneg.posSemidef.smul
    (inv_nonneg.mpr (by nlinarith : 0 ≤ (Fintype.card K : ℝ) ^ 2 - 1))).nonneg

theorem orthogonalState_trace [Nontrivial K] :
    (orthogonalState : Mat (K × K)).trace = 1 := by
  have hM : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hden : (Fintype.card K : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hdenC : (Fintype.card K : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hden
  rw [orthogonalState, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, bell_trace]
  simp only [Fintype.card_prod, Nat.cast_mul, Complex.real_smul]
  push_cast
  field_simp [hdenC]

theorem bell_mul_orthogonalState [Nonempty K] :
    (bell : Mat (K × K)) * orthogonalState = 0 := by
  rw [orthogonalState, Matrix.mul_smul, mul_sub, mul_one, bell_idempotent, sub_self, smul_zero]

/-- Choi matrix of testing `T` and preparing either the Bell target or its
normalized orthogonal complement. -/
def testChoi (T : Mat (A × B)) : Mat ((A × B) × (K × K)) :=
  Tᵀ ⊗ₖ bell + (1 - Tᵀ) ⊗ₖ orthogonalState

def testMap (T : Mat (A × B)) : Mat (A × B) →ₗ[ℂ] Mat (K × K) :=
  fromChoiLinear (testChoi T)

theorem testChoi_nonneg [Nontrivial K] (T : Mat (A × B)) (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    0 ≤ (testChoi T : Mat ((A × B) × (K × K))) := by
  have hcomp : 0 ≤ (1 : Mat (A × B)) - Tᵀ := by
    simpa only [Matrix.transpose_sub, Matrix.transpose_one] using
      (Matrix.le_iff.mp hT1).transpose.nonneg
  exact add_nonneg (hT.posSemidef.transpose.kronecker bell_nonneg.posSemidef).nonneg
    (hcomp.posSemidef.kronecker orthogonalState_nonneg.posSemidef).nonneg

omit [Fintype A] [Fintype B] in
theorem testChoi_normalized [Nontrivial K] (T : Mat (A × B)) :
    outputTrace (testChoi T : Mat ((A × B) × (K × K))) = 1 := by
  rw [testChoi, outputTrace_add, outputTrace_kronecker, outputTrace_kronecker,
    bell_trace, orthogonalState_trace]
  simp

/-- The actual channel action, with traces of the physical test outcomes. -/
theorem testMap_action (T rho : Mat (A × B)) :
    (testMap T rho : Mat (K × K)) =
      (T * rho).trace • bell + ((1 - T) * rho).trace • orthogonalState := by
  change fromChoi (testChoi T) rho = _
  rw [testChoi, fromChoi_add, fromChoi_kronecker, fromChoi_kronecker,
    Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_transpose]

/-- Squared Bell overlap is exactly the Rains objective, for every input
matrix; no density normalization is smuggled into this identity. -/
theorem testMap_overlap [Nonempty K] (T rho : Mat (A × B)) :
    Third.rt ((bell : Mat (K × K)) * testMap T rho) = Third.rt (T * rho) := by
  rw [testMap_action, mul_add, Matrix.mul_smul, Matrix.mul_smul,
    bell_idempotent, bell_mul_orthogonalState, smul_zero, add_zero]
  simp [Third.rt, Matrix.trace_smul, bell_trace]

omit [Fintype A] [Fintype B] in
private lemma signed_transpose_sectors (T : Mat (A × B)) {M : ℝ} (hM : 0 < M)
    (hlo : -(M⁻¹ • (1 : Mat (A × B))) ≤ Third.pt T)
    (hhi : Third.pt T ≤ M⁻¹ • (1 : Mat (A × B))) :
    0 ≤ (1 : Mat (A × B)) + M • (Third.pt T)ᵀ ∧
      0 ≤ (1 : Mat (A × B)) - M • (Third.pt T)ᵀ := by
  have hp := ((Matrix.le_iff.mp hlo).transpose.smul hM.le).nonneg
  have hn := ((Matrix.le_iff.mp hhi).transpose.smul hM.le).nonneg
  rw [Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_smul,
    Matrix.transpose_one, smul_sub, smul_neg, smul_smul, mul_inv_cancel₀ hM.ne',
    one_smul, sub_neg_eq_add] at hp
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    smul_sub, smul_smul, mul_inv_cancel₀ hM.ne', one_smul] at hn
  exact ⟨by simpa only [add_comm] using hp, hn⟩

/-- Positivity of the actual partially transposed Choi matrix follows from
the two signed semidefinite test constraints. -/
theorem testChoi_ppt [Nontrivial K] (T : Mat (A × B))
    (hlo : -((Fintype.card K : ℝ)⁻¹ • (1 : Mat (A × B))) ≤ Third.pt T)
    (hhi : Third.pt T ≤ (Fintype.card K : ℝ)⁻¹ • (1 : Mat (A × B))) :
    0 ≤ pptChoi (testChoi T : Mat ((A × B) × (K × K))) := by
  have hM : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hM0 : (0 : ℝ) < Fintype.card K := by positivity
  obtain ⟨hp, hn⟩ := signed_transpose_sectors T hM0 hlo hhi
  have hcplus : 0 ≤ (2 * (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) + 1))⁻¹ := by
    positivity
  have hcminus : 0 ≤ (2 * (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1))⁻¹ := by
    apply inv_nonneg.mpr
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hM.le)
  have h := add_nonneg
    ((hp.posSemidef.smul hcplus).kronecker (one_add_swap_nonneg (I := K)).posSemidef).nonneg
    ((hn.posSemidef.smul hcminus).kronecker (one_sub_swap_nonneg (I := K)).posSemidef).nonneg
  convert h using 1
  rw [testChoi, pptChoi_add, pptChoi_kronecker, pptChoi_kronecker,
    pt_transpose, pt_sub, pt_one, pt_transpose, bell_pt,
    orthogonalState, pt_smul, pt_sub, pt_one, bell_pt]
  ext p q
  simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Complex.real_smul]
  push_cast
  have hm : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hp : (Fintype.card K : ℂ) + 1 ≠ 0 := by
    have hh : (Fintype.card K : ℝ) + 1 ≠ 0 := by positivity
    exact_mod_cast hh
  have hn : (Fintype.card K : ℂ) - 1 ≠ 0 := by
    have hh : (Fintype.card K : ℝ) - 1 ≠ 0 := by linarith
    exact_mod_cast hh
  have hden : (Fintype.card K : ℂ) ^ 2 - 1 ≠ 0 := by
    have hh : (Fintype.card K : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    exact_mod_cast hh
  field_simp [hm, hp, hn, hden]
  ring

/-- Constructive direction of the finite Rains theorem on arbitrary input
laboratories. Complete positivity is quantified over every finite ancilla. -/
theorem channel_of_test [Nontrivial K] (T : Mat (A × B))
    (hT : testFeasible (Fintype.card K : ℝ) T) :
    CompletelyPositive (testMap T : Mat (A × B) →ₗ[ℂ] Mat (K × K)) ∧
      (∀ rho : Mat (A × B), (testMap T rho : Mat (K × K)).trace = rho.trace) ∧
      CompletelyPositive (transposeConjugate
        (testMap T : Mat (A × B) →ₗ[ℂ] Mat (K × K))) ∧
      ∀ rho : Mat (A × B), Third.rt ((bell : Mat (K × K)) * testMap T rho) =
        Third.rt (T * rho) := by
  refine ⟨BellChannelRepresentation.completelyPositive_fromChoi _
    (testChoi_nonneg T hT.1 hT.2.1),
    fun rho => BellChannelCore.trace_preserving _ (testChoi_normalized T) rho, ?_,
    testMap_overlap T⟩
  change CompletelyPositive (transposeConjugate (fromChoiLinear (testChoi T)))
  rw [transposeConjugate_fromChoi]
  exact BellChannelRepresentation.completelyPositive_fromChoi _
    (testChoi_ppt T hT.2.2.1 hT.2.2.2)

/-- Constant preparation on arbitrary input laboratories. This also handles
the rank-one target endpoint without a singular complement denominator. -/
def constantMap (Y : Mat (K × K)) : Mat (A × B) →ₗ[ℂ] Mat (K × K) :=
  fromChoiLinear ((1 : Mat (A × B)) ⊗ₖ Y)

omit [Fintype K] [DecidableEq K] in
theorem constantMap_action (Y : Mat (K × K)) (rho : Mat (A × B)) :
    constantMap Y rho = rho.trace • Y := by
  change fromChoi ((1 : Mat (A × B)) ⊗ₖ Y) rho = _
  rw [fromChoi_kronecker, Matrix.transpose_one, one_mul]

/-- A positive, normalized PPT state can be prepared from every arbitrary
bipartite input space by an operationally completely PPT-preserving channel. -/
theorem constant_channel (Y : Mat (K × K)) (hY : 0 ≤ Y) (htrace : Y.trace = 1)
    (hpt : 0 ≤ Third.pt Y) :
    CompletelyPositive (constantMap Y : Mat (A × B) →ₗ[ℂ] Mat (K × K)) ∧
      (∀ rho : Mat (A × B), (constantMap Y rho).trace = rho.trace) ∧
      CompletelyPositive (transposeConjugate
        (constantMap Y : Mat (A × B) →ₗ[ℂ] Mat (K × K))) := by
  have hJ : 0 ≤ ((1 : Mat (A × B)) ⊗ₖ Y) :=
    (Matrix.PosSemidef.one.kronecker hY.posSemidef).nonneg
  refine ⟨BellChannelRepresentation.completelyPositive_fromChoi _ hJ, ?_, ?_⟩
  · intro rho
    rw [constantMap_action, Matrix.trace_smul, htrace]
    simp
  · change CompletelyPositive (transposeConjugate
      (fromChoiLinear ((1 : Mat (A × B)) ⊗ₖ Y)))
    rw [transposeConjugate_fromChoi, pptChoi_kronecker, pt_one]
    exact BellChannelRepresentation.completelyPositive_fromChoi _
      (Matrix.PosSemidef.one.kronecker hpt.posSemidef).nonneg

end Extensions.PPTDistillationChannel
