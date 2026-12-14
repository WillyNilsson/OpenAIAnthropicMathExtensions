import Extensions.ObservationPermutation
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Actual density matrices with a coherent terminal label

The core construction is a normalized rectangular Gram matrix.  Its helper
blocks are an arbitrary family of actual unitary matrices.  The concrete
binary-code operators instantiate this construction in a separate module.
No positivity, normalization, or spectral equivalence is assumed here.
-/

open Finset Matrix
open scoped Classical ComplexOrder

noncomputable section

namespace Extensions.ObservationCodedDensity

variable {G Q : Type*}
variable [DecidableEq G] [DecidableEq Q]

/-- The unnormalized coherent copying map.  The two terminals carry the same
basis label, and that label controls the actual helper unitary. -/
def gramFactor [Fintype Q] (R : G → Matrix.unitaryGroup Q ℂ) :
    Matrix ((G × G) × Q) Q ℂ :=
  fun x q => if x.1.1 = x.1.2 then (R x.1.1 : Matrix Q Q ℂ) x.2 q else 0

/-- The normalization used by the manuscript's Fourier core. -/
def coreWeight (G Q : Type*) [Fintype G] [Fintype Q] : ℝ :=
  ((Fintype.card G : ℝ) * (Fintype.card Q : ℝ))⁻¹

/-- The actual matrix on terminals A,B and the combined helper Q. -/
def coreGram [Fintype G] [Fintype Q] (R : G → Matrix.unitaryGroup Q ℂ) :
    Matrix ((G × G) × Q) ((G × G) × Q) ℂ :=
  coreWeight G Q • (gramFactor R * (gramFactor R)ᴴ)

omit [DecidableEq G] [DecidableEq Q] in
theorem coreWeight_nonneg [Fintype G] [Fintype Q] : 0 ≤ coreWeight G Q := by
  unfold coreWeight
  positivity

omit [DecidableEq G] [DecidableEq Q] in
theorem coreWeight_complex [Fintype G] [Fintype Q] :
    (coreWeight G Q : ℂ) =
      ((Fintype.card G : ℂ) * (Fintype.card Q : ℂ))⁻¹ := by
  simp [coreWeight]

/-- Entrywise identification of the rectangular Gram expression. -/
theorem gramFactor_gram_apply [Fintype Q]
    (R : G → Matrix.unitaryGroup Q ℂ) (a b a' b' : G) (q r : Q) :
    (gramFactor R * (gramFactor R)ᴴ) ((a, b), q) ((a', b'), r) =
      if a = b ∧ a' = b' then
        ((R a : Matrix Q Q ℂ) * (R a' : Matrix Q Q ℂ)ᴴ) q r else 0 := by
  by_cases hab : a = b <;> by_cases hab' : a' = b' <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, gramFactor, hab, hab']

/-- Exact Fourier-block form, before a representation law is instantiated. -/
theorem coreGram_apply [Fintype G] [Fintype Q]
    (R : G → Matrix.unitaryGroup Q ℂ) (a b a' b' : G) (q r : Q) :
    coreGram R ((a, b), q) ((a', b'), r) =
      if a = b ∧ a' = b' then
        ((Fintype.card G : ℂ) * (Fintype.card Q : ℂ))⁻¹ *
          (((R a : Matrix Q Q ℂ) * (R a' : Matrix Q Q ℂ)ᴴ) q r) else 0 := by
  simp only [coreGram, Matrix.smul_apply, Complex.real_smul,
    gramFactor_gram_apply, coreWeight_complex]
  split_ifs <;> simp

/-- Positivity follows from the actual rectangular Gram factorization. -/
theorem coreGram_posSemidef [Fintype G] [Fintype Q]
    (R : G → Matrix.unitaryGroup Q ℂ) : (coreGram R).PosSemidef := by
  exact (Matrix.posSemidef_self_mul_conjTranspose (gramFactor R)).smul coreWeight_nonneg

theorem coreGram_diag [Fintype G] [Fintype Q]
    (R : G → Matrix.unitaryGroup Q ℂ) (a b : G) (q : Q) :
    coreGram R ((a, b), q) ((a, b), q) =
      if a = b then ((Fintype.card G : ℂ) * (Fintype.card Q : ℂ))⁻¹ else 0 := by
  rw [coreGram_apply]
  have hunit : (R a : Matrix Q Q ℂ) * (R a : Matrix Q Q ℂ)ᴴ = 1 :=
    (R a).property.2
  simp [hunit]

/-- The same actual core matrix has trace one, for nonempty finite bases. -/
theorem coreGram_trace [Fintype G] [Fintype Q] [Nonempty G] [Nonempty Q]
    (R : G → Matrix.unitaryGroup Q ℂ) : Matrix.trace (coreGram R) = 1 := by
  have hg : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hq : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, coreGram_diag]
  simp [Finset.sum_ite_irrel, hg, hq]

/-- Entrywise partial trace discarding the first terminal. -/
def discardA [Fintype G]
    (W : Matrix ((G × G) × Q) ((G × G) × Q) ℂ) :
    Matrix (G × Q) (G × Q) ℂ :=
  fun x y => ∑ a : G, W ((a, x.1), x.2) ((a, y.1), y.2)

/-- Entrywise partial trace discarding the second terminal. -/
def discardB [Fintype G]
    (W : Matrix ((G × G) × Q) ((G × G) × Q) ℂ) :
    Matrix (G × Q) (G × Q) ℂ :=
  fun x y => ∑ b : G, W ((x.1, b), x.2) ((y.1, b), y.2)

/-- Discarding A leaves a maximally mixed matrix on B and the helper. -/
theorem discardA_coreGram [Fintype G] [Fintype Q]
    (R : G → Matrix.unitaryGroup Q ℂ) :
    discardA (coreGram R) = coreWeight G Q • (1 : Matrix (G × Q) (G × Q) ℂ) := by
  ext ⟨b, q⟩ ⟨c, r⟩
  by_cases hbc : b = c
  · subst c
    have hunit : (R b : Matrix Q Q ℂ) * (R b : Matrix Q Q ℂ)ᴴ = 1 :=
      (R b).property.2
    simp [discardA, coreGram_apply, hunit, Matrix.smul_apply, Complex.real_smul,
      coreWeight_complex, Matrix.one_apply]
  · have hne (a : G) : ¬ (a = b ∧ a = c) := by
      rintro ⟨rfl, h⟩
      exact hbc h
    simp [discardA, coreGram_apply, hne, Matrix.smul_apply, hbc]

/-- Discarding B leaves a maximally mixed matrix on A and the helper. -/
theorem discardB_coreGram [Fintype G] [Fintype Q]
    (R : G → Matrix.unitaryGroup Q ℂ) :
    discardB (coreGram R) = coreWeight G Q • (1 : Matrix (G × Q) (G × Q) ℂ) := by
  ext ⟨a, q⟩ ⟨c, r⟩
  by_cases hac : a = c
  · subst c
    have hunit : (R a : Matrix Q Q ℂ) * (R a : Matrix Q Q ℂ)ᴴ = 1 :=
      (R a).property.2
    simp [discardB, coreGram_apply, hunit, Matrix.smul_apply, Complex.real_smul,
      coreWeight_complex, Matrix.one_apply]
  · have hne (b : G) : ¬ (a = b ∧ c = b) := by
      rintro ⟨rfl, h⟩
      exact hac h.symm
    simp [discardB, coreGram_apply, hne, Matrix.smul_apply, hac]

section Controlled

variable {P : Type*}

/-- Actual block-controlled helper action, leaving the full control label in
place.  The ordering is control first, helper second. -/
def controlledMatrix (V : P → Matrix Q Q ℂ) : Matrix (P × Q) (P × Q) ℂ :=
  fun x y => if x.1 = y.1 then V x.1 x.2 y.2 else 0

omit [DecidableEq Q] in
theorem controlledMatrix_mul [Fintype P] [Fintype Q]
    (V W : P → Matrix Q Q ℂ) :
    controlledMatrix V * controlledMatrix W =
      controlledMatrix (fun p => V p * W p) := by
  ext ⟨p, q⟩ ⟨p', r⟩
  by_cases hp : p = p'
  · subst p'
    simp [controlledMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
      mul_ite, ite_mul, Finset.sum_ite_irrel]
  · simp [controlledMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
      mul_ite, ite_mul, Finset.sum_ite_irrel, hp]

omit [DecidableEq Q] in
theorem controlledMatrix_conjTranspose (V : P → Matrix Q Q ℂ) :
    (controlledMatrix V)ᴴ = controlledMatrix (fun p => (V p)ᴴ) := by
  ext ⟨p, q⟩ ⟨p', r⟩
  by_cases h : p = p'
  · subst p'
    simp [controlledMatrix, Matrix.conjTranspose_apply]
  · simp [controlledMatrix, Matrix.conjTranspose_apply, h, Ne.symm h]

theorem controlledMatrix_one :
    controlledMatrix (fun _ : P => (1 : Matrix Q Q ℂ)) = 1 := by
  ext ⟨p, q⟩ ⟨p', r⟩
  simp [controlledMatrix, Matrix.one_apply, ← ite_and]

/-- A family of actual helper unitaries defines an actual controlled unitary. -/
def controlledUnitary [Fintype P] [DecidableEq P] [Fintype Q]
    (V : P → Matrix.unitaryGroup Q ℂ) : Matrix.unitaryGroup (P × Q) ℂ := by
  refine ⟨controlledMatrix (fun p => (V p : Matrix Q Q ℂ)), ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  change controlledMatrix (fun p => (V p : Matrix Q Q ℂ)) *
    (controlledMatrix (fun p => (V p : Matrix Q Q ℂ)))ᴴ = 1
  rw [controlledMatrix_conjTranspose, controlledMatrix_mul]
  have hunit (p : P) : (V p : Matrix Q Q ℂ) * (V p : Matrix Q Q ℂ)ᴴ = 1 :=
    (V p).property.2
  simp only [hunit]
  ext ⟨p, q⟩ ⟨p', r⟩
  simp [controlledMatrix, Matrix.one_apply, ← ite_and]

theorem controlledUnitary_val [Fintype P] [DecidableEq P] [Fintype Q]
    (V : P → Matrix.unitaryGroup Q ℂ) :
    (controlledUnitary V : Matrix (P × Q) (P × Q) ℂ) =
      controlledMatrix (fun p => (V p : Matrix Q Q ℂ)) := rfl

end Controlled

/-- The explicit global change of helper basis controlled by terminal A.
It is used for global isospectrality and is not asserted to be local LOCC. -/
def coreUnitary [Fintype G] [Fintype Q]
    (R S : G → Matrix.unitaryGroup Q ℂ) : Matrix.unitaryGroup ((G × G) × Q) ℂ :=
  controlledUnitary (fun p : G × G => S p.1 * (R p.1)⁻¹)

theorem coreUnitary_mul_factor [Fintype G] [Fintype Q]
    (R S : G → Matrix.unitaryGroup Q ℂ) :
    (coreUnitary R S : Matrix ((G × G) × Q) ((G × G) × Q) ℂ) * gramFactor R =
      gramFactor S := by
  ext ⟨⟨a, b⟩, q⟩ r
  have hunit : (((S a * (R a)⁻¹) : Matrix.unitaryGroup Q ℂ) : Matrix Q Q ℂ) *
      (R a : Matrix Q Q ℂ) = (S a : Matrix Q Q ℂ) := by
    change (((S a * (R a)⁻¹) * R a : Matrix.unitaryGroup Q ℂ) : Matrix Q Q ℂ) = _
    simp
  simp only [coreUnitary, controlledUnitary_val, Matrix.mul_apply,
    Fintype.sum_prod_type, controlledMatrix, gramFactor]
  by_cases hab : a = b
  · subst b
    simpa [Matrix.mul_apply, mul_ite, ite_mul, Finset.sum_ite_irrel] using
      congrArg (fun M => M q r) hunit
  · have hne (x : G) : ¬ (a = x ∧ b = x) := by
      rintro ⟨rfl, h⟩
      exact hab h.symm
    simp [mul_ite, ite_mul, Finset.sum_ite_irrel, hab, hne]

/-- The actual cores for any two unitary families are globally unitarily
equivalent, via the explicit controlled matrix above. -/
theorem coreGram_unitary_conjugation [Fintype G] [Fintype Q]
    (R S : G → Matrix.unitaryGroup Q ℂ) :
    (coreUnitary R S : Matrix ((G × G) × Q) ((G × G) × Q) ℂ) * coreGram R *
      (coreUnitary R S : Matrix ((G × G) × Q) ((G × G) × Q) ℂ)ᴴ = coreGram S := by
  let U : Matrix ((G × G) × Q) ((G × G) × Q) ℂ := coreUnitary R S
  have hUA : U * gramFactor R = gramFactor S := coreUnitary_mul_factor R S
  change U * (coreWeight G Q • (gramFactor R * (gramFactor R)ᴴ)) * Uᴴ = _
  rw [Matrix.mul_smul, Matrix.smul_mul]
  have hprod : U * (gramFactor R * (gramFactor R)ᴴ) * Uᴴ =
      gramFactor S * (gramFactor S)ᴴ := by
    calc
      _ = (U * gramFactor R) * (U * gramFactor R)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hUA]
  rw [hprod]
  rfl

/-- Equality of the complete characteristic polynomials, including all
algebraic multiplicities, follows from the actual global conjugation. -/
theorem coreGram_charpoly [Fintype G] [Fintype Q]
    (R S : G → Matrix.unitaryGroup Q ℂ) :
    (coreGram R).charpoly = (coreGram S).charpoly := by
  have hunit :
      (coreUnitary R S : Matrix ((G × G) × Q) ((G × G) × Q) ℂ)ᴴ *
        (coreUnitary R S : Matrix ((G × G) × Q) ((G × G) × Q) ℂ) = 1 :=
    (coreUnitary R S).property.1
  rw [← coreGram_unitary_conjugation R S, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, hunit, Matrix.one_mul]

end Extensions.ObservationCodedDensity
