import Extensions.RectangularHelper
import Extensions.InstrumentRefinement

/-! Complete local decoding of an actual finite orthonormal embedding.
The successful Kraus operator is the adjoint embedding. Rows of the
orthogonal-complement projection give a concrete complete failure family.
The module also composes finite local instruments on actual bipartite vectors.

Mathematical and technical work: ChatGPT. Research direction and orchestration:
Willy Nilsson.
-/

namespace Extensions.TerminalCorrection
open Finset Matrix ComplexConjugate StarEntropy SchmidtEntropy RectangularHelper
open InstrumentRefinement
open scoped Matrix
noncomputable section

def imageProjection {A I : Type*} [Fintype I] (U : Matrix A I ℂ) : Matrix A A ℂ :=
  U * Uᴴ

def complement {A I : Type*} [Fintype I] [DecidableEq A]
    (U : Matrix A I ℂ) : Matrix A A ℂ := 1 - imageProjection U

theorem projection_self_adjoint {A I : Type*} [Fintype I] (U : Matrix A I ℂ) :
    (imageProjection U)ᴴ = imageProjection U := by
  simp [imageProjection, Matrix.conjTranspose_mul]

theorem projection_idempotent {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    {U : Matrix A I ℂ} (hU : ortho U) : imageProjection U * imageProjection U = imageProjection U := by
  unfold imageProjection
  calc
    _ = U * (Uᴴ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [ortho_gram hU, Matrix.mul_one]

theorem complement_self_adjoint {A I : Type*} [Fintype I] [DecidableEq A]
    (U : Matrix A I ℂ) : (complement U)ᴴ = complement U := by
  rw [complement, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, projection_self_adjoint]

theorem complement_effect {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] {U : Matrix A I ℂ} (hU : ortho U) :
    (complement U)ᴴ * complement U = complement U := by
  rw [complement_self_adjoint, complement, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, projection_idempotent hU, sub_self, sub_zero]

theorem complement_action {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] {U : Matrix A I ℂ} (hU : ortho U) :
    complement U * U = 0 := by
  rw [complement, Matrix.sub_mul, Matrix.one_mul, imageProjection, Matrix.mul_assoc,
    ortho_gram hU, Matrix.mul_one, sub_self]

def anchor (I : Type*) [Nonempty I] : I := Classical.choice inferInstance

/-- A local instrument with one decoding outcome and explicit failure
outcomes, all taking values in the same actual target space. -/
def kraus {A I : Type*} [Fintype I] [DecidableEq A] [DecidableEq I] [Nonempty I]
    (U : Matrix A I ℂ) : Unit ⊕ A → Matrix I A ℂ
  | Sum.inl _ => Uᴴ
  | Sum.inr a => fun i b => if i = anchor I then complement U a b else 0

theorem failure_effects {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] [Nonempty I] (U : Matrix A I ℂ) :
    (∑ a, (kraus U (Sum.inr a))ᴴ * kraus U (Sum.inr a)) =
      (complement U)ᴴ * complement U := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply sum_congr rfl
  intro c _
  rw [sum_eq_single (anchor I)]
  · simp [kraus]
  · intro i _ hi
    simp [kraus, hi]
  · simp

theorem effects {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] [Nonempty I] (U : Matrix A I ℂ) :
    (∑ z, (kraus U z)ᴴ * kraus U z) = imageProjection U +
      (complement U)ᴴ * complement U := by
  have hs : (kraus U (Sum.inl ()))ᴴ * kraus U (Sum.inl ()) = imageProjection U := by
    change (Uᴴ)ᴴ * Uᴴ = U * Uᴴ
    rw [Matrix.conjTranspose_conjTranspose]
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  change (kraus U (Sum.inl ()))ᴴ * kraus U (Sum.inl ()) +
    (∑ a, (kraus U (Sum.inr a))ᴴ * kraus U (Sum.inr a)) = _
  rw [hs, failure_effects]

/-- Completeness holds on the whole input space, not just on the encoded
subspace used by a successful matching branch. -/
theorem complete {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] [Nonempty I] {U : Matrix A I ℂ} (hU : ortho U) :
    CompleteMatrix (kraus U) := by
  unfold CompleteMatrix
  rw [effects, complement_effect hU, complement]
  rw [add_comm, sub_add_cancel]

theorem decode {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] [Nonempty I] {U : Matrix A I ℂ} (hU : ortho U) :
    kraus U (Sum.inl ()) * U = 1 := ortho_gram hU

theorem failure_zero {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] [Nonempty I] {U : Matrix A I ℂ}
    (hU : ortho U) (a : A) : kraus U (Sum.inr a) * U = 0 := by
  ext i j
  change (∑ b, kraus U (Sum.inr a) i b * U b j) = 0
  by_cases hi : i = anchor I
  · have h := congrFun (congrFun (complement_action hU) a) j
    change (∑ b, complement U a b * U b j) = 0 at h
    simpa [kraus, hi] using h
  · simp [kraus, hi]

/-- With zero successful map, the same explicit family is a complete reset
instrument. This is used on publicly flagged helper failures. -/
def reset (A I : Type*) [Fintype I] [DecidableEq A] [DecidableEq I] [Nonempty I] :
    Unit ⊕ A → Matrix I A ℂ := kraus (0 : Matrix A I ℂ)

theorem reset_complete (A I : Type*) [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] [Nonempty I] : CompleteMatrix (reset A I) := by
  unfold reset CompleteMatrix
  rw [effects]
  simp [imageProjection, complement]

/-- Actual local coefficient action composes with a supplied expansion;
this algebraic identity does not assert the existence of such an expansion. -/
theorem local_synthesis_action {A B C D I : Type*} [Fintype A] [Fintype B]
    [Fintype I] [DecidableEq I] (L : Matrix C A ℂ) (R : Matrix D B ℂ)
    (U : Matrix A I ℂ) (V : Matrix B I ℂ) (c : I → ℂ) :
    localAction L R (synthesis (joint U V) c) =
      synthesis (joint (L * U) (R * V)) c := by
  have h : coefficient (localAction L R (synthesis (joint U V) c)) =
      coefficient (synthesis (joint (L * U) (R * V)) c) := by
    rw [coefficient_localAction, coefficient_synthesis, coefficient_synthesis,
      Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  funext e
  exact congrFun (congrFun h e.1) e.2

/-- Both successful local decoders recover the exact coefficient diagonal. -/
theorem decode_pair {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq A] [DecidableEq B] [DecidableEq I] [Nonempty I]
    {U : Matrix A I ℂ} {V : Matrix B I ℂ} (hU : ortho U) (hV : ortho V) (c : I → ℂ) :
    localAction (kraus U (Sum.inl ())) (kraus V (Sum.inl ()))
      (synthesis (joint U V) c) = fun e : I × I => Matrix.diagonal c e.1 e.2 := by
  rw [local_synthesis_action, decode hU, decode hV]
  funext e
  simp [synthesis, joint, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs with he
  · exact congrArg c he.symm
  · rfl

theorem left_failure {A B D I : Type*} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq A] [DecidableEq I] [Nonempty I]
    {U : Matrix A I ℂ} (hU : ortho U) (a : A) (V : Matrix B I ℂ)
    (R : Matrix D B ℂ) (c : I → ℂ) :
    localAction (kraus U (Sum.inr a)) R (synthesis (joint U V) c) = 0 := by
  rw [local_synthesis_action, failure_zero hU a]
  funext e
  change (∑ i, (0 : ℂ) * (R * V) e.2 i * c i) = 0
  simp

theorem right_failure {A B C I : Type*} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq B] [DecidableEq I] [Nonempty I]
    (U : Matrix A I ℂ) {V : Matrix B I ℂ} (hV : ortho V) (b : B)
    (L : Matrix C A ℂ) (c : I → ℂ) :
    localAction L (kraus V (Sum.inr b)) (synthesis (joint U V) c) = 0 := by
  rw [local_synthesis_action, failure_zero hV b]
  funext e
  change (∑ i, (L * U) e.1 i * (0 : ℂ) * c i) = 0
  simp

section Composition

/-- The actual joint operator for a pair of local Kraus operators. -/
def tensor {A B C D : Type*} (L : Matrix C A ℂ) (R : Matrix D B ℂ) :
    Matrix (C × D) (A × B) ℂ := fun i j => L i.1 j.1 * R i.2 j.2

theorem tensor_action {A B C D : Type*} [Fintype A] [Fintype B]
    (L : Matrix C A ℂ) (R : Matrix D B ℂ) (u : A × B → ℂ) :
    tensor L R *ᵥ u = localAction L R u := by
  funext e
  simp only [Matrix.mulVec, dotProduct, tensor, Fintype.sum_prod_type,
    localAction, Matrix.mul_apply, coefficient, Matrix.of_apply,
    Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem tensor_gram {A B C D : Type*} [Fintype C] [Fintype D]
    (L : Matrix C A ℂ) (R : Matrix D B ℂ) :
    (tensor L R)ᴴ * tensor L R = tensor (Lᴴ * L) (Rᴴ * R) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensor,
    Fintype.sum_prod_type, star_mul]
  rw [sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem tensor_sum {A B C D Z W : Type*} [Fintype Z] [Fintype W]
    (L : Z → Matrix C A ℂ) (R : W → Matrix D B ℂ) :
    (∑ z : Z × W, tensor (L z.1) (R z.2)) = tensor (∑ z, L z) (∑ w, R w) := by
  ext a b
  simp only [Matrix.sum_apply, tensor, Fintype.sum_prod_type]
  rw [sum_mul_sum]

theorem tensor_one (A B : Type*) [DecidableEq A] [DecidableEq B] :
    tensor (1 : Matrix A A ℂ) (1 : Matrix B B ℂ) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases h : a = c <;> by_cases k : b = d <;>
    simp [tensor, Matrix.one_apply, h, k, Prod.ext_iff]

/-- Independent complete local instruments form a complete bipartite
instrument on the whole input space. -/
theorem pair_complete {A B C D Z W : Type*} [Fintype C] [Fintype D]
    [Fintype Z] [Fintype W] [DecidableEq A] [DecidableEq B]
    {L : Z → Matrix C A ℂ} {R : W → Matrix D B ℂ}
    (hL : CompleteMatrix L) (hR : CompleteMatrix R) :
    CompleteMatrix (fun z : Z × W => tensor (L z.1) (R z.2)) := by
  unfold CompleteMatrix at *
  simp_rw [tensor_gram]
  rw [tensor_sum (fun z => (L z)ᴴ * L z) (fun w => (R w)ᴴ * R w), hL, hR, tensor_one]

theorem instrument_mass {A C Z : Type*} [Fintype A] [Fintype C] [Fintype Z]
    [DecidableEq A] {K : Z → Matrix C A ℂ} (hK : CompleteMatrix K) (u : A → ℂ) :
    (∑ z, ∑ c, Complex.normSq ((K z *ᵥ u) c)) = ∑ a, Complex.normSq (u a) := by
  have h := (show ortho (InstrumentRefinement.refined K) from refined_complete hK).mass u
  simpa only [prob, synthesis, InstrumentRefinement.refined, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type] using h

/-- Total Born mass is preserved by the actual pair of local instruments. -/
theorem pair_mass {A B C D Z W : Type*} [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] [Fintype Z] [Fintype W] [DecidableEq A] [DecidableEq B]
    {L : Z → Matrix C A ℂ} {R : W → Matrix D B ℂ}
    (hL : CompleteMatrix L) (hR : CompleteMatrix R) (u : A × B → ℂ) :
    (∑ z, ∑ w, ∑ e, Complex.normSq (localAction (L z) (R w) u e)) =
      ∑ e, Complex.normSq (u e) := by
  have h := instrument_mass (pair_complete hL hR) u
  simpa only [tensor_action, Fintype.sum_prod_type] using h

end Composition
end
end Extensions.TerminalCorrection
