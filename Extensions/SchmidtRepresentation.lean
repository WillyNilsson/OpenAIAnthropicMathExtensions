import Extensions.PurificationTransport
import Mathlib.Analysis.Matrix.PosDef

/-! Schmidt data derived from an actual finite square complex coefficient
matrix. The spectral theorem supplies the coefficients; an orthonormal
extension fills the zero singular-value columns. No Schmidt or SVD
representation is a premise. -/
namespace Extensions.SchmidtRepresentation
open Finset Matrix ComplexConjugate StarEntropy
open scoped ComplexOrder Matrix InnerProductSpace
noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D]

def weight (M : Matrix D D ℂ) : D → ℝ :=
  (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues

def rightUnitary (M : Matrix D D ℂ) : Matrix.unitaryGroup D ℂ :=
  (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary

def rotated (M : Matrix D D ℂ) : Matrix D D ℂ :=
  M * (rightUnitary M : Matrix D D ℂ)

theorem weight_nonnegative (M : Matrix D D ℂ) (i : D) : 0 ≤ weight M i :=
  (Matrix.posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg i

theorem rotated_gram (M : Matrix D D ℂ) :
    (rotated M)ᴴ * rotated M = Matrix.diagonal (fun i => (weight M i : ℂ)) := by
  have e := (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  calc
    _ = (rightUnitary M : Matrix D D ℂ)ᴴ * (Mᴴ * M) *
        (rightUnitary M : Matrix D D ℂ) := by
      simp only [rotated,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      simpa only [rightUnitary,weight,Unitary.conjStarAlgAut_star_apply,
        Matrix.star_eq_conjTranspose,Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using! e

theorem rotated_purifies (M : Matrix D D ℂ) :
    PurificationTransport.Purifies (weight M) (fun i a => rotated M a i) := by
  unfold PurificationTransport.Purifies
  ext i j
  have h := congrFun (congrFun (rotated_gram M) j) i
  by_cases ij : i=j
  · subst j
    simpa [HelperMeasurement.reduced,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Complex.star_def,mul_comm] using h
  · simpa [HelperMeasurement.reduced,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Complex.star_def,mul_comm,ij,Ne.symm ij] using h

/-- A partially orthonormal normalized purification can be completed on
its zero-support columns without changing any occupied column. -/
theorem complete_columns {p : D → ℝ} (hp : ∀ i, 0 ≤ p i)
    {ψ : D → D → ℂ} (h : PurificationTransport.Purifies p ψ) :
    ∃ L : Matrix D D ℂ, ortho L ∧
      ∀ i, p i ≠ 0 → ∀ a, L a i = PurificationTransport.normalizer p ψ a i := by
  let s : Set D := {i | p i ≠ 0}
  let v : D → EuclideanSpace ℂ D := fun i => WithLp.toLp 2
    (fun a => PurificationTransport.normalizer p ψ a i)
  have ho : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have g := congrFun (congrFun (PurificationTransport.normalizer_gram hp h) i.1) j.1
    have nonzero : p i.1 ≠ 0 := i.property
    simpa [v,PiLp.inner_apply,RCLike.inner_apply',Matrix.mul_apply,
      Matrix.conjTranspose_apply,Complex.star_def,PurificationTransport.support,
      Matrix.diagonal_apply,Subtype.ext_iff,nonzero,mul_comm] using g
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp) ho
  refine ⟨Matrix.of (fun a i => b i a),?_,?_⟩
  · intro i j
    simpa [Matrix.of_apply,PiLp.inner_apply,RCLike.inner_apply',mul_comm] using b.inner_eq_ite i j
  · intro i hi a
    have e := congrArg (fun x : EuclideanSpace ℂ D => x a) (hb i (show i ∈ s from hi))
    simpa [v] using e

/-- Every square coefficient matrix has an exact Schmidt expansion with
two orthonormal local bases and the nonnegative square roots of its actual
Gram eigenvalues. The conclusion includes singular and zero matrices. -/
theorem decomposition (M : Matrix D D ℂ) :
    ∃ L R : Matrix D D ℂ, ortho L ∧ ortho R ∧
      ∀ a b, M a b = ∑ i, L a i * R b i * (Real.sqrt (weight M i) : ℂ) := by
  obtain ⟨L,hl,on_support⟩ := complete_columns (weight_nonnegative M) (rotated_purifies M)
  let U : Matrix D D ℂ := rightUnitary M
  let R : Matrix D D ℂ := Matrix.of (fun a i => conj (U a i))
  have ucols : Uᴴ * U = 1 := (rightUnitary M).property.1
  have urows : U * Uᴴ = 1 := (rightUnitary M).property.2
  have hr : ortho R := by
    intro i j
    have g := congrArg (starRingEnd ℂ) (congrFun (congrFun ucols i) j)
    simpa [R,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
      Matrix.one_apply,map_sum,map_mul] using g
  have x : rotated M = L * Matrix.diagonal (fun i => (Real.sqrt (weight M i) : ℂ)) := by
    ext a i
    rw [Matrix.mul_diagonal]
    by_cases zero : weight M i=0
    · have h := PurificationTransport.zero_row (rotated_purifies M) zero a
      simpa [zero] using h
    · rw [on_support i zero a]
      simpa [mul_comm] using
        (PurificationTransport.normalizer_source (weight_nonnegative M) (rotated_purifies M) i a).symm
  have undo : rotated M * Uᴴ = M := by
    change (M * U) * Uᴴ = M
    rw [Matrix.mul_assoc,urows,Matrix.mul_one]
  refine ⟨L,R,hl,hr,?_⟩
  intro a b
  calc
    M a b = (rotated M * Uᴴ) a b := congrFun (congrFun undo.symm a) b
    _ = ((L * Matrix.diagonal (fun i => (Real.sqrt (weight M i) : ℂ))) * Uᴴ) a b := by rw [x]
    _ = _ := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,
        Complex.star_def,R,Matrix.of_apply]
      exact sum_congr rfl fun i _ => by ring

/-- A normalized arbitrary finite bipartite coefficient vector has the
precise common-index data required by the existing entropy-score proofs. -/
theorem normalized_vector (u : D × D → ℂ)
    (one : (∑ e, Complex.normSq (u e)) = 1) :
    ∃ (L R : D → D → ℂ) (c : D → ℂ), ortho L ∧ ortho R ∧
      (∑ i, prob c i) = 1 ∧ synthesis (joint L R) c = u := by
  let M : Matrix D D ℂ := Matrix.of (fun a b => u (a,b))
  obtain ⟨L,R,hl,hr,h⟩ := decomposition M
  let c : D → ℂ := fun i => (Real.sqrt (weight M i) : ℂ)
  have expansion : synthesis (joint L R) c = u := by
    funext e
    exact (h e.1 e.2).symm
  refine ⟨L,R,c,hl,hr,?_,expansion⟩
  have mass := (ortho.joint_ok hl hr).mass c
  rw [expansion] at mass
  simpa only [prob,one] using mass.symm

/-- The Schmidt index can be chosen to be the same full local alphabet
for every normalized member of an ensemble. -/
theorem ensemble {Z : Type*} (u : Z → D × D → ℂ)
    (one : ∀ z, (∑ e, Complex.normSq (u z e)) = 1) :
    ∃ (L R : Z → D → D → ℂ) (c : Z → D → ℂ),
      (∀ z, ortho (L z)) ∧ (∀ z, ortho (R z)) ∧
      (∀ z, (∑ i, prob (c z) i) = 1) ∧
      ∀ z, synthesis (joint (L z) (R z)) (c z) = u z := by
  choose L R c hl hr hc hu using fun z => normalized_vector (u z) (one z)
  exact ⟨L,R,c,hl,hr,hc,hu⟩

end
end Extensions.SchmidtRepresentation
