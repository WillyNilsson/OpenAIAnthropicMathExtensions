import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic

/-!
# Collective tensor-power invariants

This module develops the finite dimensional invariant step needed for the
four-laboratory observation theorem.  The tensor power uses one and the same
matrix at every copy.  The copy permutation convention is chosen so that
`trace (copyPerm π * tensorPower X)` contracts row helper index `h i` with
column helper index `h (π i)`.

The stable range is explicit: the helper index type must have at least as many
elements as the copy index type.  No Haar assertion is part of this module.
-/

open Finset Matrix
open scoped Classical ComplexOrder

noncomputable section

namespace Extensions.ObservationTensorInvariant

variable {I H : Type*} [Fintype I] [Fintype H]

/-- Matrix of the collective tensor power, with finite function indices. -/
def tensorPower (A : Matrix H H ℂ) : Matrix (I → H) (I → H) ℂ :=
  fun x y => ∏ i, A (x i) (y i)

/-- Copy permutations act only on the copy positions. -/
def copyPerm (π : Equiv.Perm I) : Matrix (I → H) (I → H) ℂ :=
  fun x y => if x = fun i => y (π i) then 1 else 0

/-- The number of occurrences of one helper basis vector in a tuple. -/
def occupation (x : I → H) (a : H) : ℕ :=
  (univ.filter fun i => x i = a).card

theorem tensorPower_mul (A B : Matrix H H ℂ) :
    tensorPower (I := I) (A * B) = tensorPower A * tensorPower B := by
  ext x y
  simp only [tensorPower, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  exact prod_mul_distrib

omit [Fintype H] in
theorem tensorPower_diagonal (a : H → ℂ) :
    tensorPower (I := I) (Matrix.diagonal a) =
      Matrix.diagonal (fun x : I → H => ∏ i, a (x i)) := by
  ext x y
  simp only [tensorPower, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    simp
  · have hh : ∃ i, x i ≠ y i := by
      simpa only [not_forall, funext_iff] using h
    obtain ⟨i, hi⟩ := hh
    rw [if_neg h]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

omit [Fintype H] in
theorem tensorPower_one : tensorPower (I := I) (1 : Matrix H H ℂ) = 1 := by
  simpa using tensorPower_diagonal (I := I) (H := H) (fun _ => 1)

theorem copyPerm_mul (π : Equiv.Perm I) (A : Matrix (I → H) (I → H) ℂ)
    (x y : I → H) :
    (copyPerm (H := H) π * A) x y = A (fun i => x (π.symm i)) y := by
  classical
  have he (z : I → H) : (x = fun i => z (π i)) ↔
      z = fun i => x (π.symm i) := by
    constructor
    · intro h
      funext i
      simpa using (congrFun h (π.symm i)).symm
    · rintro rfl
      simp
  simp [Matrix.mul_apply, copyPerm, he]

theorem mul_copyPerm (π : Equiv.Perm I) (A : Matrix (I → H) (I → H) ℂ)
    (x y : I → H) :
    (A * copyPerm (H := H) π) x y = A x (fun i => y (π i)) := by
  simp [Matrix.mul_apply, copyPerm]

theorem copyPerm_commute_tensorPower (π : Equiv.Perm I) (A : Matrix H H ℂ) :
    Commute (copyPerm (H := H) π) (tensorPower A) := by
  apply Matrix.ext
  intro x y
  rw [copyPerm_mul, mul_copyPerm]
  change (∏ i, A (x (π.symm i)) (y i)) = ∏ i, A (x i) (y (π i))
  simpa using (Equiv.prod_comp π (fun i => A (x (π.symm i)) (y i))).symm

omit [Fintype H] in
theorem occupation_le (x : I → H) (a : H) :
    occupation x a ≤ Fintype.card I := by
  exact (card_filter_le _ _).trans_eq (card_univ)

omit [Fintype H] in
theorem occupation_pos_iff (x : I → H) (a : H) :
    0 < occupation x a ↔ ∃ i, x i = a := by
  simp [occupation, card_pos, Finset.Nonempty]

omit [Fintype H] in
theorem occupation_injective (b : I ↪ H) (i : I) : occupation b (b i) = 1 := by
  have he : univ.filter (fun j => b j = b i) = {i} := by
    ext j
    simp [b.injective.eq_iff]
  change (univ.filter (fun j => b j = b i)).card = 1
  rw [he]
  simp

omit [Fintype H] in
/-- Equal occupation numbers against an injective tuple imply that the other
tuple is a permutation of it.  Repeated helper labels are not assumed absent
for an arbitrary tuple; the conclusion follows from the equal occupations. -/
theorem exists_perm_of_occupation (b : I ↪ H) (x : I → H)
    (h : ∀ a, occupation x a = occupation b a) :
    ∃ π : Equiv.Perm I, x = fun i => b (π i) := by
  have hx (i : I) : ∃ j, b j = x i := by
    apply (occupation_pos_iff b (x i)).mp
    rw [← h]
    exact (occupation_pos_iff x (x i)).mpr ⟨i, rfl⟩
  choose f hf using hx
  have hs : Function.Surjective f := by
    intro j
    have hp : 0 < occupation x (b j) := by
      rw [h, occupation_injective]
      exact Nat.zero_lt_one
    obtain ⟨i, hi⟩ := (occupation_pos_iff x (b j)).mp hp
    exact ⟨i, b.injective ((hf i).trans hi)⟩
  let π := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hs)
  exact ⟨π, funext fun i => (hf i).symm⟩

/-- A matrix whose columns at the distinct indices `b i` are the basis
vectors indexed by `y i`.  The tuple `y` may have repetitions. -/
def columnMap (b : I ↪ H) (y : I → H) : Matrix H H ℂ :=
  fun a c => ∑ i, if b i = c then (if y i = a then 1 else 0) else 0

omit [Fintype H] in
theorem columnMap_apply (b : I ↪ H) (y : I → H) (a : H) (i : I) :
    columnMap b y a (b i) = if y i = a then 1 else 0 := by
  simp [columnMap, b.injective.eq_iff]

omit [Fintype H] in
theorem tensorPower_columnMap (b : I ↪ H) (y z : I → H) :
    tensorPower (columnMap b y) z b = if z = y then 1 else 0 := by
  simp only [tensorPower, columnMap_apply]
  rw [prod_ite_zero]
  simp [funext_iff, eq_comm]

theorem mul_columnMap (T : Matrix (I → H) (I → H) ℂ) (b : I ↪ H)
    (y z : I → H) :
    (T * tensorPower (I := I) (columnMap b y)) z b = T z y := by
  simp [Matrix.mul_apply, tensorPower_columnMap]

/-- A phase on one basis vector, acting on the entire helper space. -/
def phaseMatrix (a : H) (ζ : ℂ) : Matrix H H ℂ :=
  Matrix.diagonal (fun c => if c = a then ζ else 1)

omit [Fintype H] in
theorem tensorPower_phaseMatrix (a : H) (ζ : ℂ) :
    tensorPower (I := I) (phaseMatrix a ζ) =
      Matrix.diagonal (fun x : I → H => ζ ^ occupation x a) := by
  rw [phaseMatrix, tensorPower_diagonal]
  congr 1
  funext x
  rw [← prod_filter]
  simp [occupation]

/-- Occupation numbers are forced by commutation with single-coordinate
phases of order strictly greater than the number of copies. -/
theorem occupation_eq_of_commute_phases
    (T : Matrix (I → H) (I → H) ℂ) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ (Fintype.card I + 1))
    (hcomm : ∀ a, Commute T (tensorPower (I := I) (phaseMatrix a ζ)))
    {x y : I → H} (hxy : T x y ≠ 0) :
    ∀ a, occupation x a = occupation y a := by
  intro a
  have he := congrArg (fun M : Matrix (I → H) (I → H) ℂ => M x y) (hcomm a).eq
  rw [tensorPower_phaseMatrix] at he
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  have hp : ζ ^ occupation x a = ζ ^ occupation y a := by
    apply mul_right_cancel₀ hxy
    simpa [mul_comm] using he.symm
  exact hζ.pow_inj (Nat.lt_succ_of_le (occupation_le x a))
    (Nat.lt_succ_of_le (occupation_le y a)) hp

/-- Stable-range commutant theorem with the intermediate, explicitly stronger
hypothesis of commutation with all matrices.  The unitary-only endpoint is
proved separately below; this hypothesis is not itself a Haar conclusion. -/
theorem mem_span_copyPerm_of_commute_all (b : I ↪ H)
    (T : Matrix (I → H) (I → H) ℂ)
    (hcomm : ∀ A : Matrix H H ℂ, Commute T (tensorPower A)) :
    T ∈ Submodule.span ℂ (Set.range (copyPerm (I := I) (H := H))) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Fintype.card I + 1))
  have hζ : IsPrimitiveRoot ζ (Fintype.card I + 1) := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp (Fintype.card I + 1) (by omega)
  have hsupp (x : I → H) (hx : T x b ≠ 0) :
      ∃ π : Equiv.Perm I, x = fun i => b (π i) :=
    exists_perm_of_occupation b x
      (occupation_eq_of_commute_phases T ζ hζ (fun a => hcomm (phaseMatrix a ζ)) hx)
  let S : Matrix (I → H) (I → H) ℂ :=
    ∑ π : Equiv.Perm I, T (fun i => b (π i)) b • copyPerm π
  have hS : S ∈ Submodule.span ℂ (Set.range (copyPerm (I := I) (H := H))) := by
    exact Submodule.sum_mem _ fun π _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨π, rfl⟩)
  have hinj : Function.Injective (fun π : Equiv.Perm I => fun i => b (π i)) := by
    intro π σ he
    apply Equiv.ext
    intro i
    exact b.injective (congrFun he i)
  have hcol (x : I → H) : S x b = T x b := by
    by_cases hx : ∃ π : Equiv.Perm I, x = fun i => b (π i)
    · obtain ⟨π, rfl⟩ := hx
      simp [S, Matrix.sum_apply, Matrix.smul_apply, copyPerm, hinj.eq_iff]
    · have hzero : T x b = 0 := by
        by_contra hn
        exact hx (hsupp x hn)
      rw [hzero]
      simp only [S, Matrix.sum_apply, Matrix.smul_apply]
      apply sum_eq_zero
      intro π _
      have hπ : x ≠ fun i => b (π i) := fun he => hx ⟨π, he⟩
      simp [copyPerm, hπ]
  have hcS (A : Matrix H H ℂ) : Commute S (tensorPower A) := by
    exact Commute.sum_left _ _ _ fun π _ =>
      (copyPerm_commute_tensorPower π A).smul_left _
  have heq : T = S := by
    ext z y
    calc
      T z y = (T * tensorPower (I := I) (columnMap b y)) z b :=
        (mul_columnMap T b y z).symm
      _ = (tensorPower (I := I) (columnMap b y) * T) z b :=
        congrArg (fun M : Matrix (I → H) (I → H) ℂ => M z b) (hcomm _).eq
      _ = (tensorPower (I := I) (columnMap b y) * S) z b := by
        simp only [Matrix.mul_apply]
        apply sum_congr rfl
        intro x _
        rw [hcol]
      _ = (S * tensorPower (I := I) (columnMap b y)) z b :=
        congrArg (fun M : Matrix (I → H) (I → H) ℂ => M z b) (hcS _).eq.symm
      _ = S z y := mul_columnMap S b y z
  exact heq.symm ▸ hS

theorem phaseMatrix_mem_unitary (a : H) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    phaseMatrix a ζ ∈ Matrix.unitaryGroup H ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change phaseMatrix a ζ * (phaseMatrix a ζ)ᴴ = 1
  rw [phaseMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = a
    · simp [hi, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    · simp [hi]
  · simp [hij]

theorem prod_eq_prod_occupation (a : H → ℂ) (x : I → H) :
    (∏ i, a (x i)) = ∏ h : H, a h ^ occupation x h := by
  symm
  simpa [occupation] using
    (Finset.prod_fiberwise_eq_prod_filter' (univ : Finset I) (univ : Finset H) x a)

/-- Commutation with the collective unitary action forces commutation with
every diagonal collective action, including nonunitary diagonal matrices. -/
theorem commute_diagonal_of_commute_unitary
    (T : Matrix (I → H) (I → H) ℂ)
    (hcomm : ∀ U : Matrix.unitaryGroup H ℂ, Commute T (tensorPower (U : Matrix H H ℂ)))
    (a : H → ℂ) : Commute T (tensorPower (Matrix.diagonal a)) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Fintype.card I + 1))
  have hζ : IsPrimitiveRoot ζ (Fintype.card I + 1) := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp (Fintype.card I + 1) (by omega)
  have hc : ∀ b, Commute T (tensorPower (I := I) (phaseMatrix b ζ)) := by
    intro b
    exact hcomm ⟨phaseMatrix b ζ,
      phaseMatrix_mem_unitary b ζ (hζ.norm'_eq_one (by omega))⟩
  apply Matrix.ext
  intro x y
  rw [tensorPower_diagonal]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hxy : T x y = 0
  · simp [hxy]
  · have ho := occupation_eq_of_commute_phases T ζ hζ hc hxy
    have hp : (∏ i, a (x i)) = ∏ i, a (y i) := by
      rw [prod_eq_prod_occupation, prod_eq_prod_occupation]
      simp_rw [ho]
    rw [hp, mul_comm]

/-- The spectral theorem upgrades the diagonal result to every Hermitian
matrix.  This uses collective powers of the diagonalizing unitary. -/
theorem commute_hermitian_of_commute_unitary
    (T : Matrix (I → H) (I → H) ℂ)
    (hcomm : ∀ U : Matrix.unitaryGroup H ℂ, Commute T (tensorPower (U : Matrix H H ℂ)))
    (A : Matrix H H ℂ) (hA : A.IsHermitian) : Commute T (tensorPower A) := by
  rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [tensorPower_mul, tensorPower_mul]
  exact ((hcomm hA.eigenvectorUnitary).mul_right
    (commute_diagonal_of_commute_unitary T hcomm _)).mul_right
      (hcomm (star hA.eigenvectorUnitary))

/-- Polynomial continuation of collective-power commutation from all real
parameters to all complex parameters.  This avoids a density hypothesis. -/
theorem commute_complex_pencil_of_real
    (T : Matrix (I → H) (I → H) ℂ) (A B : Matrix H H ℂ)
    (hcomm : ∀ t : ℝ, Commute T (tensorPower (A + (t : ℂ) • B)))
    (z : ℂ) : Commute T (tensorPower (A + z • B)) := by
  apply Matrix.ext
  intro x y
  let p : Polynomial ℂ :=
    (∑ w : I → H, Polynomial.C (T x w) *
      ∏ i, (Polynomial.C (A (w i) (y i)) +
        Polynomial.X * Polynomial.C (B (w i) (y i)))) -
    ∑ w : I → H, (∏ i, (Polynomial.C (A (x i) (w i)) +
      Polynomial.X * Polynomial.C (B (x i) (w i)))) * Polynomial.C (T w y)
  have heval (t : ℂ) : p.eval t =
      (T * tensorPower (I := I) (A + t • B)) x y -
        (tensorPower (I := I) (A + t • B) * T) x y := by
    simp only [p, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      tensorPower, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨t, rfl⟩
    change p.eval (t : ℂ) = 0
    rw [heval]
    exact sub_eq_zero.mpr
      (congrArg (fun M : Matrix (I → H) (I → H) ℂ => M x y) (hcomm t).eq)
  have hz : p.eval z = 0 := by simp [hp]
  rw [heval] at hz
  exact sub_eq_zero.mp hz

/-- The unitary hypothesis alone implies the all-matrix hypothesis used by
the finite stable-range argument. -/
theorem commute_all_of_commute_unitary
    (T : Matrix (I → H) (I → H) ℂ)
    (hcomm : ∀ U : Matrix.unitaryGroup H ℂ, Commute T (tensorPower (U : Matrix H H ℂ)))
    (A : Matrix H H ℂ) : Commute T (tensorPower A) := by
  let B : Matrix H H ℂ := realPart A
  let C : Matrix H H ℂ := imaginaryPart A
  have hB : B.IsHermitian := (realPart A).property
  have hC : C.IsHermitian := (imaginaryPart A).property
  have hc (t : ℝ) : Commute T (tensorPower (B + (t : ℂ) • C)) := by
    apply commute_hermitian_of_commute_unitary T hcomm
    exact hB.add (hC.smul (by simp [IsSelfAdjoint]))
  have he : B + Complex.I • C = A := realPart_add_I_smul_imaginaryPart A
  rw [← he]
  exact commute_complex_pencil_of_real T B C hc Complex.I

/-- The actual collective-unitary commutant is contained in the span of copy
permutations in the stable range.  The only size assumption is the supplied
embedding of the copy indices into the helper basis indices. -/
theorem mem_span_copyPerm_of_commute_unitary (b : I ↪ H)
    (T : Matrix (I → H) (I → H) ℂ)
    (hcomm : ∀ U : Matrix.unitaryGroup H ℂ, Commute T (tensorPower (U : Matrix H H ℂ))) :
    T ∈ Submodule.span ℂ (Set.range (copyPerm (I := I) (H := H))) :=
  mem_span_copyPerm_of_commute_all b T (commute_all_of_commute_unitary T hcomm)

/-- Every linear combination of copy permutations commutes with every
collective tensor power. -/
theorem commute_of_mem_span_copyPerm
    (T : Matrix (I → H) (I → H) ℂ)
    (hT : T ∈ Submodule.span ℂ (Set.range (copyPerm (I := I) (H := H))))
    (A : Matrix H H ℂ) : Commute T (tensorPower A) := by
  induction hT using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨π, rfl⟩ := hM
    exact copyPerm_commute_tensorPower π A
  | zero => exact Commute.zero_left _
  | add X Y hX hY ihX ihY => exact ihX.add_left ihY
  | smul c X hX ih => exact ih.smul_left c

/-- Stable-range characterization of the actual unitary commutant. -/
theorem commute_unitary_iff_mem_span_copyPerm
    (hdim : Fintype.card I ≤ Fintype.card H)
    (T : Matrix (I → H) (I → H) ℂ) :
    (∀ U : Matrix.unitaryGroup H ℂ, Commute T (tensorPower (U : Matrix H H ℂ))) ↔
      T ∈ Submodule.span ℂ (Set.range (copyPerm (I := I) (H := H))) := by
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le hdim
  exact ⟨mem_span_copyPerm_of_commute_unitary b T,
    fun hT U => commute_of_mem_span_copyPerm T hT U⟩

omit [Fintype H] in
theorem copyPerm_conjTranspose (π : Equiv.Perm I) :
    (copyPerm (H := H) π)ᴴ = copyPerm π.symm := by
  ext x y
  have he : (y = fun i => x (π i)) ↔ x = fun i => y (π.symm i) := by
    constructor
    · intro h
      funext i
      simpa using (congrFun h (π.symm i)).symm
    · rintro rfl
      simp
  simp [copyPerm, Matrix.conjTranspose_apply, he]

omit [Fintype H] in
theorem conjTranspose_mem_span_copyPerm
    (T : Matrix (I → H) (I → H) ℂ)
    (hT : T ∈ Submodule.span ℂ (Set.range (copyPerm (I := I) (H := H)))) :
    Tᴴ ∈ Submodule.span ℂ (Set.range (copyPerm (I := I) (H := H))) := by
  induction hT using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨π, rfl⟩ := hM
    rw [copyPerm_conjTranspose]
    exact Submodule.subset_span ⟨π.symm, rfl⟩
  | zero => simp
  | add X Y hX hY ihX ihY =>
    rw [Matrix.conjTranspose_add]
    exact Submodule.add_mem _ ihX ihY
  | smul c X hX ih =>
    rw [Matrix.conjTranspose_smul]
    exact Submodule.smul_mem _ _ ih

theorem trace_mul_eq_zero_of_mem_span_copyPerm
    (T : Matrix (I → H) (I → H) ℂ)
    (htrace : ∀ π : Equiv.Perm I, Matrix.trace (copyPerm π * T) = 0)
    (S : Matrix (I → H) (I → H) ℂ)
    (hS : S ∈ Submodule.span ℂ (Set.range (copyPerm (I := I) (H := H)))) :
    Matrix.trace (S * T) = 0 := by
  induction hS using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨π, rfl⟩ := hM
    exact htrace π
  | zero => simp
  | add X Y hX hY ihX ihY => simp [add_mul, Matrix.trace_add, ihX, ihY]
  | smul c X hX ih => simp [Matrix.trace_smul, ih]

/-- Permutation traces separate matrices in the collective unitary commutant.
This is the finite algebraic conclusion needed after Haar invariance and
preservation of the open contractions have been proved. -/
theorem eq_zero_of_commute_unitary_of_perm_trace_zero
    (hdim : Fintype.card I ≤ Fintype.card H)
    (T : Matrix (I → H) (I → H) ℂ)
    (hcomm : ∀ U : Matrix.unitaryGroup H ℂ, Commute T (tensorPower (U : Matrix H H ℂ)))
    (htrace : ∀ π : Equiv.Perm I, Matrix.trace (copyPerm π * T) = 0) : T = 0 := by
  have hs := (commute_unitary_iff_mem_span_copyPerm hdim T).mp hcomm
  have hz := trace_mul_eq_zero_of_mem_span_copyPerm T htrace Tᴴ
    (conjTranspose_mem_span_copyPerm T hs)
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz

end Extensions.ObservationTensorInvariant
