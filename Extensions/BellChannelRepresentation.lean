import Extensions.BellChannelNegativity
import Mathlib.Data.Matrix.Basis

/-!
# Operational channels and their Choi representations

The converse direction of the finite Choi correspondence is proved from
positivity on the actual unnormalized maximally entangled vector. Thus a
quantifier over `PPTChannel` covers every complex-linear, trace-preserving
map that is completely positive before and after partial-transpose conjugation.
-/

noncomputable section

namespace Extensions.BellChannelRepresentation

open Matrix Finset BellCompletion BellChannelCore BellChannelInput BellPPTChannel
open scoped MatrixOrder ComplexOrder ComplexConjugate

variable {In Out : Type} [Fintype In] [Fintype Out]
  [DecidableEq In] [DecidableEq Out]

/-- Identity amplification of a linear map, defined by its actual matrix blocks. -/
def amplifyLinear {Anc : Type} (F : Mat In →ₗ[ℂ] Mat Out)
    (rho : Mat (Anc × In)) : Mat (Anc × Out) :=
  Matrix.of fun p q => F (rho.submatrix (Prod.mk p.1) (Prod.mk q.1)) p.2 q.2

/-- Complete positivity at every finite ancillary space. -/
def CompletelyPositive (F : Mat In →ₗ[ℂ] Mat Out) : Prop :=
  ∀ (Anc : Type) [Fintype Anc] [DecidableEq Anc]
    (rho : Mat (Anc × In)), 0 ≤ rho → 0 ≤ amplifyLinear F rho

def choi (F : Mat In →ₗ[ℂ] Mat Out) : Mat (In × Out) :=
  Matrix.of fun p q => F (Matrix.single p.1 q.1 1) p.2 q.2

omit [Fintype Out] [DecidableEq Out] in
theorem linear_expansion (F : Mat In →ₗ[ℂ] Mat Out) (rho : Mat In) :
    F rho = ∑ i, ∑ j, (rho i j) • F (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single rho]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : Matrix.single i j (rho i j) = (rho i j) • Matrix.single i j (1 : ℂ) := by
    simp
  rw [he, map_smul]

omit [Fintype Out] [DecidableEq Out] in
/-- The Choi action reconstructs the original linear map on every matrix. -/
theorem fromChoi_choi (F : Mat In →ₗ[ℂ] Mat Out) (rho : Mat In) :
    fromChoi (choi F) rho = F rho := by
  rw [linear_expansion F rho]
  ext a b
  simp [fromChoi, choi, Matrix.sum_apply, mul_comm]

omit [Fintype Out] [DecidableEq Out] in
theorem fromChoiLinear_choi (F : Mat In →ₗ[ℂ] Mat Out) :
    fromChoiLinear (choi F) = F := by
  ext rho a b
  exact congrArg (fun A : Mat Out => A a b) (fromChoi_choi F rho)

def omega : Mat (In × In) := Matrix.vecMulVec bellVector (star bellVector)

theorem omega_nonneg : 0 ≤ (omega : Mat (In × In)) :=
  Matrix.posSemidef_vecMulVec_self_star bellVector |>.nonneg

omit [Fintype In] in
theorem omega_block (i j : In) :
    (omega : Mat (In × In)).submatrix (Prod.mk i) (Prod.mk j) = Matrix.single i j 1 := by
  ext a b
  simp only [omega, Matrix.submatrix_apply, Matrix.vecMulVec_apply,
    bellVector, Pi.star_apply, Matrix.single_apply]
  by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj]

omit [Fintype In] [Fintype Out] [DecidableEq Out] in
theorem amplify_omega (F : Mat In →ₗ[ℂ] Mat Out) :
    amplifyLinear F omega = choi F := by
  ext p q
  simp [amplifyLinear, omega_block, choi]

omit [Fintype Out] [DecidableEq Out] in
/-- Necessity of Choi positivity, derived from operational complete positivity. -/
theorem choi_nonneg (F : Mat In →ₗ[ℂ] Mat Out) (hF : CompletelyPositive F) :
    0 ≤ choi F := by
  rw [← amplify_omega]
  exact hF In omega omega_nonneg

omit [DecidableEq Out] in
theorem choi_normalized (F : Mat In →ₗ[ℂ] Mat Out)
    (hF : ∀ rho, (F rho).trace = rho.trace) : outputTrace (choi F) = 1 := by
  ext i j
  change (F (Matrix.single i j 1)).trace = (1 : Mat In) i j
  rw [hF]
  by_cases h : i = j
  · subst j
    simp
  · simp [Matrix.trace_single_eq_of_ne i j (1 : ℂ) h, h]

omit [Fintype Out] [DecidableEq In] [DecidableEq Out] in
theorem amplify_fromChoi {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    (J : Mat (In × Out)) (rho : Mat (Anc × In)) :
    amplifyLinear (fromChoiLinear J) rho = amplify J rho := by
  ext p q
  rfl

theorem completelyPositive_fromChoi (J : Mat (In × Out)) (hJ : 0 ≤ J) :
    CompletelyPositive (fromChoiLinear J) := by
  intro Anc _ _ rho hrho
  rw [amplify_fromChoi]
  exact BellChannelCore.completely_positive J hJ rho hrho

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

def ptLinear : Mat (I × I) →ₗ[ℂ] Mat (I × I) where
  toFun := Third.pt
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def transposeConjugate (F : Mat (K × K) →ₗ[ℂ] Mat (I × I)) :
    Mat (K × K) →ₗ[ℂ] Mat (I × I) :=
  ptLinear.comp (F.comp ptLinear)

omit [Fintype I] in
theorem pt_single (p q : I × I) (z : ℂ) :
    Third.pt (Matrix.single p q z) =
      Matrix.single (q.1, p.2) (p.1, q.2) z := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rcases p with ⟨p₁,p₂⟩
  rcases q with ⟨q₁,q₂⟩
  simp only [Third.pt, Matrix.of_apply, Matrix.single_apply, Prod.mk.injEq]
  congr 1
  apply propext
  tauto

omit [Fintype K] [Fintype I] [DecidableEq I] in
theorem choi_transposeConjugate (F : Mat (K × K) →ₗ[ℂ] Mat (I × I)) :
    choi (transposeConjugate F) = pptChoi (choi F) := by
  ext p q
  change Third.pt (F (Third.pt (Matrix.single p.1 q.1 1))) p.2 q.2 = _
  rw [pt_single]
  rfl

omit [DecidableEq I] in
/-- Every operationally completely PPT-preserving trace-preserving map
has the exact representation used by the finite formation theorem. -/
theorem operational_channel (F : Mat (K × K) →ₗ[ℂ] Mat (I × I))
    (hcp : CompletelyPositive F) (htp : ∀ rho, (F rho).trace = rho.trace)
    (hppt : CompletelyPositive (transposeConjugate F)) :
    ∃ L : PPTChannel (K := K) (I := I), L.map = F := by
  have hpt : 0 ≤ pptChoi (choi F) := by
    rw [← choi_transposeConjugate]
    exact choi_nonneg _ hppt
  refine ⟨⟨choi F, choi_nonneg F hcp, choi_normalized F htp, hpt⟩, ?_⟩
  exact fromChoiLinear_choi F

theorem represented_completelyPositive (L : PPTChannel (K := K) (I := I)) :
    CompletelyPositive L.map := completelyPositive_fromChoi _ L.positive

omit [DecidableEq I] in
theorem represented_transposeConjugate (L : PPTChannel (K := K) (I := I)) :
    transposeConjugate L.map = fromChoiLinear (pptChoi L.choi) := by
  ext rho a b
  exact congrArg (fun A : Mat (I × I) => A a b) (L.transpose_action rho).symm

theorem represented_ppt (L : PPTChannel (K := K) (I := I)) :
    CompletelyPositive (transposeConjugate L.map) := by
  rw [represented_transposeConjugate]
  exact completelyPositive_fromChoi _ L.ppt_positive

/-- Equality of the operational and positive-Choi definitions, without
restricting the channel to a particular construction or output support. -/
theorem operational_iff_represented (F : Mat (K × K) →ₗ[ℂ] Mat (I × I)) :
    (CompletelyPositive F ∧ (∀ rho, (F rho).trace = rho.trace) ∧
      CompletelyPositive (transposeConjugate F)) ↔
      ∃ L : PPTChannel (K := K) (I := I), L.map = F := by
  constructor
  · rintro ⟨hcp, htp, hppt⟩
    exact operational_channel F hcp htp hppt
  · rintro ⟨L, rfl⟩
    exact ⟨represented_completelyPositive L, L.trace_preserving, represented_ppt L⟩

end Extensions.BellChannelRepresentation
