import Extensions.ObservationPPTBound

/-!
# Explicit finite local operations inside the operational PPT class

Kraus maps below are actual matrix congruence sums, including every
outcome. Completeness is an operator identity. Complete positivity is
proved for every finite ancilla, and partial-transpose conjugation of
product Kraus operators is computed explicitly.

These statements concern finite outcome spaces and finite dimensional
laboratories. They make no assertion about continuous instruments.
-/

noncomputable section

namespace Extensions.ObservationLocalOperations

open Matrix Finset BellCompletion
open BellChannelRepresentation (CompletelyPositive amplifyLinear)
open PPTDistillationChannel (transposeConjugate)
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker

section LinearOperations

variable {In Out Mid S : Type} [Fintype In] [Fintype Out] [Fintype Mid]
  [DecidableEq In] [DecidableEq Out] [DecidableEq Mid] [Fintype S]

/-- A single actual Kraus branch; it need not preserve trace. -/
def sandwich (V : Matrix Out In ℂ) : Mat In →ₗ[ℂ] Mat Out where
  toFun X := V * X * Vᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' z X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

omit [Fintype Out] [DecidableEq In] [DecidableEq Out] in
@[simp] theorem sandwich_apply (V : Matrix Out In ℂ) (X : Mat In) :
    sandwich V X = V * X * Vᴴ := rfl

omit [Fintype Out] [DecidableEq In] [DecidableEq Out] in
theorem amplify_sandwich {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    (V : Matrix Out In ℂ) (X : Mat (Anc × In)) :
    amplifyLinear (sandwich V) X =
      ((1 : Mat Anc) ⊗ₖ V) * X * ((1 : Mat Anc) ⊗ₖ V)ᴴ := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [amplifyLinear, sandwich, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Fintype.sum_prod_type]

omit [DecidableEq In] [DecidableEq Out] in
/-- Every Kraus congruence is completely positive at every finite ancilla. -/
theorem sandwich_completelyPositive (V : Matrix Out In ℂ) :
    CompletelyPositive (sandwich V) := by
  intro Anc _ _ X hX
  rw [amplify_sandwich]
  exact (hX.posSemidef.mul_mul_conjTranspose_same _).nonneg

omit [Fintype In] [Fintype Out] [DecidableEq In] [DecidableEq Out] in
theorem completelyPositive_sum (F : S → Mat In →ₗ[ℂ] Mat Out)
    (hF : ∀ s, CompletelyPositive (F s)) : CompletelyPositive (∑ s, F s) := by
  intro Anc _ _ X hX
  have he : amplifyLinear (∑ s, F s) X = ∑ s, amplifyLinear (F s) X := by
    ext p q
    simp [amplifyLinear, Matrix.sum_apply]
  rw [he]
  exact Finset.sum_nonneg fun s _ => hF s Anc X hX

omit [Fintype In] [Fintype Out] [Fintype Mid]
  [DecidableEq In] [DecidableEq Out] [DecidableEq Mid] in
theorem completelyPositive_comp (G : Mat Mid →ₗ[ℂ] Mat Out)
    (F : Mat In →ₗ[ℂ] Mat Mid)
    (hG : CompletelyPositive G) (hF : CompletelyPositive F) :
    CompletelyPositive (G.comp F) := by
  intro Anc _ _ X hX
  have he : amplifyLinear (G.comp F) X =
      amplifyLinear G (amplifyLinear F X) := rfl
  rw [he]
  exact hG Anc _ (hF Anc X hX)

/-- The unconditional map retaining the sum of all Kraus branches. -/
def krausMap (V : S → Matrix Out In ℂ) : Mat In →ₗ[ℂ] Mat Out :=
  ∑ s, sandwich (V s)

omit [Fintype Out] [DecidableEq In] [DecidableEq Out] in
@[simp] theorem krausMap_apply (V : S → Matrix Out In ℂ) (X : Mat In) :
    krausMap V X = ∑ s, V s * X * (V s)ᴴ := by
  simp [krausMap]

omit [DecidableEq In] [DecidableEq Out] in
theorem krausMap_completelyPositive (V : S → Matrix Out In ℂ) :
    CompletelyPositive (krausMap V) :=
  completelyPositive_sum _ fun s => sandwich_completelyPositive (V s)

omit [DecidableEq Out] in
theorem krausMap_trace (V : S → Matrix Out In ℂ)
    (hcomplete : ∑ s, (V s)ᴴ * V s = 1) (X : Mat In) :
    (krausMap V X).trace = X.trace := by
  rw [krausMap_apply, Matrix.trace_sum]
  calc
    ∑ s, (V s * X * (V s)ᴴ).trace =
        ∑ s, (((V s)ᴴ * V s) * X).trace := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Matrix.trace_mul_cycle]
    _ = ((∑ s, (V s)ᴴ * V s) * X).trace := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = X.trace := by rw [hcomplete, one_mul]

end LinearOperations

section Bipartite

variable {A B C D E G S : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq E] [DecidableEq G] [Fintype S]

/-- The fully specified operational class used by the Bell bound. -/
def IsPPTChannel (F : Mat (A × B) →ₗ[ℂ] Mat (C × D)) : Prop :=
  CompletelyPositive F ∧ (∀ X, (F X).trace = X.trace) ∧
    CompletelyPositive (transposeConjugate F)

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq E] [DecidableEq G] in
theorem transposeConjugate_comp
    (F : Mat (A × B) →ₗ[ℂ] Mat (C × D))
    (L : Mat (C × D) →ₗ[ℂ] Mat (E × G)) :
    transposeConjugate (L.comp F) =
      (transposeConjugate L).comp (transposeConjugate F) := by
  ext X p q
  change Third.pt (L (F (Third.pt X))) p q =
    Third.pt (L (Third.pt (Third.pt (F (Third.pt X))))) p q
  rw [Third.pt_twice]

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem transposeConjugate_sum (F : S → Mat (A × B) →ₗ[ℂ] Mat (C × D)) :
    transposeConjugate (∑ s, F s) = ∑ s, transposeConjugate (F s) := by
  ext X p q
  simp [transposeConjugate, PPTDistillationChannel.ptLinear]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq E] [DecidableEq G] in
/-- Sequential composition preserves all three operational conditions. -/
theorem IsPPTChannel.comp
    {F : Mat (A × B) →ₗ[ℂ] Mat (C × D)}
    {L : Mat (C × D) →ₗ[ℂ] Mat (E × G)}
    (hL : IsPPTChannel L) (hF : IsPPTChannel F) :
    IsPPTChannel (L.comp F) := by
  refine ⟨completelyPositive_comp L F hL.1 hF.1, ?_, ?_⟩
  · intro X
    exact (hL.2.1 (F X)).trans (hF.2.1 X)
  · rw [transposeConjugate_comp]
    exact completelyPositive_comp _ _ hL.2.2 hF.2.2

omit [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] in
/-- Partial-transpose conjugation of one product branch conjugates the
first local Kraus matrix entrywise. -/
theorem transposeConjugate_product_sandwich
    (L : Matrix C A ℂ) (R : Matrix D B ℂ) :
    transposeConjugate (sandwich (L ⊗ₖ R)) =
      sandwich (L.map star ⊗ₖ R) := by
  ext X p q
  change Third.pt ((L ⊗ₖ R) * Third.pt X * (L ⊗ₖ R)ᴴ) p q = _
  rw [Third.pt_filter, Third.pt_twice]
  rfl

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem product_sandwich_ppt
    (L : Matrix C A ℂ) (R : Matrix D B ℂ) :
    CompletelyPositive (transposeConjugate (sandwich (L ⊗ₖ R))) := by
  rw [transposeConjugate_product_sandwich]
  exact sandwich_completelyPositive _

omit [DecidableEq C] [DecidableEq D] in
/-- A complete product Kraus family, with arbitrary unequal local input
and output dimensions, is an actual completely PPT-preserving channel.
Product Kraus form alone is not asserted to characterize LOCC. -/
theorem product_kraus_isPPTChannel
    (L : S → Matrix C A ℂ) (R : S → Matrix D B ℂ)
    (hcomplete : ∑ s, (L s ⊗ₖ R s)ᴴ * (L s ⊗ₖ R s) = 1) :
    IsPPTChannel (krausMap fun s => L s ⊗ₖ R s) := by
  refine ⟨krausMap_completelyPositive _, krausMap_trace _ hcomplete, ?_⟩
  unfold krausMap
  rw [transposeConjugate_sum]
  exact completelyPositive_sum _ fun s => product_sandwich_ppt (L s) (R s)

end Bipartite

end Extensions.ObservationLocalOperations
