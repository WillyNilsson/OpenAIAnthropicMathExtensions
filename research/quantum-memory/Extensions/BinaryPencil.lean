import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# An eight-dimensional obstruction for size-two matrix tests

Willy Nilsson directed this investigation. ChatGPT/Codex developed the
construction and this formal proof. See Theorem 15 and equation (19) in
the accompanying note and B. Lawrence, Operators and Matrices 13 (2019),
p. 1123, DOI 10.7153/oam-2019-13-74.

The two probes have eight independent commuting complex polynomial entries.
The conclusion is a polynomial square in that ring, not only an assertion
after numerical specialization. The index type Fin 4 × Fin 2 has size
eight. The skew determinant proof uses only a two-index pivot and descent
from the field of fractions. The proof does not cover minimality, the
size-three probe or the quantum memory and sample complexity theorems.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Extensions.BinaryPencil

/- A direct determinant argument. Removing two indices by a Schur complement
does not require a Pfaffian library or a basis of a symplectic space. -/

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
private lemma offdiag {ι : Type} (A : Matrix ι ι K) (h : Aᵀ = -A)
    (i j : ι) : A j i = -A i j :=
  congrFun (congrFun h i) j

private lemma diag_zero {ι : Type} (A : Matrix ι ι K) (h : Aᵀ = -A)
    (i : ι) : A i i = 0 := by
  have t := offdiag A h i i
  have h' : (2 : K) * A i i = 0 := by rw [two_mul, ← sub_neg_eq_add, ← t, sub_self]
  exact (mul_eq_zero.mp h').resolve_left (by norm_num)

omit [CharZero K] in
private lemma inv_skew {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) [Invertible A] (h : Aᵀ = -A) : (⅟A)ᵀ = -⅟A := by
  have t := congrArg Matrix.transpose (mul_invOf_self A)
  rw [transpose_mul, h, mul_neg, transpose_one] at t
  have u : (⅟A)ᵀ * A = -1 := neg_eq_iff_eq_neg.mp t
  calc
    (⅟A)ᵀ = (⅟A)ᵀ * (A * ⅟A) := by rw [mul_invOf_self, mul_one]
    _ = -⅟A := by rw [← mul_assoc, u, neg_one_mul]

private lemma block_step {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) K) (h : Mᵀ = -M)
    (pivot : M (Sum.inl 0) (Sum.inl 1) ≠ 0)
    (ih : ∀ X : Matrix ι ι K, Xᵀ = -X → IsSquare X.det) : IsSquare M.det := by
  let A := M.toBlocks₁₁
  let B := M.toBlocks₁₂
  let C := M.toBlocks₂₁
  let D := M.toBlocks₂₂
  have ha : Aᵀ = -A := by ext i j; exact offdiag M h (.inl i) (.inl j)
  have hd : Dᵀ = -D := by ext i j; exact offdiag M h (.inr i) (.inr j)
  have hb : Bᵀ = -C := by ext i j; exact offdiag M h (.inr i) (.inl j)
  have hc : Cᵀ = -B := by ext i j; exact offdiag M h (.inl i) (.inr j)
  have da : A.det = A 0 1 * A 0 1 := by
    rw [det_fin_two, diag_zero A ha 0, offdiag A ha 0 1, zero_mul,
      mul_neg, sub_neg_eq_add, zero_add]
  have hu : IsUnit A.det := by
    rw [da, isUnit_iff_ne_zero]
    exact mul_ne_zero pivot pivot
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hu
  have hs : (D - C * ⅟A * B)ᵀ = -(D - C * ⅟A * B) := by
    rw [transpose_sub, hd, transpose_mul, transpose_mul, hb, hc, inv_skew A ha]
    rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc]
    abel
  have hm : M = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks M).symm
  have hz : IsSquare A.det := ⟨A 0 1, da⟩
  rw [hm, det_fromBlocks₁₁]
  exact hz.mul (ih _ hs)

private lemma skew_det_by_size (n : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
    ∀ A : Matrix ι ι K, Aᵀ = -A → IsSquare A.det := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι _ _ hsize A ha
    cases isEmpty_or_nonempty ι with
    | inl he =>
      rw [det_isEmpty]
      exact IsSquare.one
    | inr hne =>
      by_cases zero : ∀ i j, A i j = 0
      · have : A = 0 := by ext i j; exact zero i j
        rw [this, det_zero]
        exact IsSquare.zero
      push Not at zero
      obtain ⟨i, j, hn⟩ := zero
      have hij : i ≠ j := by
        intro he
        exact hn (he ▸ diag_zero A ha i)
      let f : Fin 2 → ι := ![i, j]
      have hf : Function.Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm hij]
      let τ := {x : ι // x ∉ Set.range f}
      let e : (Fin 2 ⊕ τ) ≃ ι :=
        (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl τ)).trans
          (Equiv.sumCompl (fun x => x ∈ Set.range f))
      have hc := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_fin, hsize] at hc
      have ht : Fintype.card τ < n := by omega
      rw [← det_submatrix_equiv_self e A]
      apply block_step _ _ _ (ih _ ht τ rfl)
      · rw [transpose_submatrix, ha]
        rfl
      · exact hn

theorem skew_det_isSquare {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (h : Aᵀ = -A) : IsSquare A.det :=
  skew_det_by_size (Fintype.card ι) ι rfl A h

private lemma skew_symmetrize_field {ι : Type} [Fintype ι] [DecidableEq ι]
    (M J : Matrix ι ι K) (hj : Jᵀ = -J) (hj0 : J.det ≠ 0)
    (h : J * M = Mᵀ * J) : IsSquare M.det := by
  have he : (J * M)ᵀ = -(J * M) := by
    rw [transpose_mul, hj, mul_neg, ← h]
  have hsq := skew_det_isSquare _ he
  rw [det_mul] at hsq
  simpa only [mul_div_cancel_left₀ _ hj0] using hsq.div (skew_det_isSquare J hj)

omit [CharZero K] in
private lemma descend_square {R : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Algebra R K] [IsFractionRing R K]
    (a : R) (h : IsSquare (algebraMap R K a)) : IsSquare a := by
  obtain ⟨x, hx⟩ := h
  have hi : IsIntegral R x := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [pow_two, ← hx]
    exact isIntegral_algebraMap
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  refine ⟨u, IsFractionRing.injective R K ?_⟩
  rw [map_mul, hu, hx]

theorem skew_symmetrize {R : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CharZero R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M J : Matrix ι ι R) (hj : Jᵀ = -J) (hj0 : J.det ≠ 0)
    (h : J * M = Mᵀ * J) : IsSquare M.det := by
  let f := algebraMap R (FractionRing R)
  have ft : ∀ X : Matrix ι ι R, f.mapMatrix Xᵀ = (f.mapMatrix X)ᵀ := fun _ => rfl
  let _ : CharZero (FractionRing R) := ⟨by
    intro m n e
    apply (Nat.cast_injective (R := R))
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_natCast, map_natCast]
    exact e⟩
  apply descend_square (K := FractionRing R)
  rw [RingHom.map_det]
  apply skew_symmetrize_field _ (f.mapMatrix J)
  · rw [← ft, hj, map_neg]
  · rw [← RingHom.map_det]
    exact (map_ne_zero_iff f (IsFractionRing.injective R (FractionRing R))).mpr hj0
  · rw [← ft, ← map_mul, ← map_mul, h]

/- Two arbitrary two by two matrices admit a common symmetric intertwiner.
The cross product gives one which is generically invertible. -/

variable {R : Type} [CommRing R]

def crossForm (X Y : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  let u := X 1 0 * (Y 1 1 - Y 0 0) - (X 1 1 - X 0 0) * Y 1 0
  let v := X 0 1 * Y 1 0 - X 1 0 * Y 0 1
  let w := X 0 1 * (Y 1 1 - Y 0 0) - (X 1 1 - X 0 0) * Y 0 1
  !![u, v; v, w]

private lemma cross_symm (X Y : Matrix (Fin 2) (Fin 2) R) :
    (crossForm X Y)ᵀ = crossForm X Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma cross_left (X Y : Matrix (Fin 2) (Fin 2) R) :
    crossForm X Y * X = Xᵀ * crossForm X Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, crossForm] <;> ring

private lemma cross_right (X Y : Matrix (Fin 2) (Fin 2) R) :
    crossForm X Y * Y = Yᵀ * crossForm X Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, crossForm] <;> ring

private theorem tensor_aux {ι : Type} [Fintype ι] [DecidableEq ι]
    (M J : Matrix ι ι R) (F X : Matrix (Fin 2) (Fin 2) R)
    (h : J * M = Mᵀ * J) (e : F * X = Xᵀ * F) :
    (J ⊗ₖ F) * (M ⊗ₖ X) = (M ⊗ₖ X)ᵀ * (J ⊗ₖ F) := by
  have ht : (M ⊗ₖ X)ᵀ = Mᵀ ⊗ₖ Xᵀ := rfl
  rw [ht, ← mul_kronecker_mul, ← mul_kronecker_mul, h, e]

theorem tensor_square [IsDomain R] [CharZero R] [IsIntegrallyClosed R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (A B J : Matrix ι ι R)
    (X Y : Matrix (Fin 2) (Fin 2) R)
    (hj : Jᵀ = -J) (hj0 : J.det ≠ 0)
    (ha : J * A = Aᵀ * J) (hb : J * B = Bᵀ * J)
    (hc : (crossForm X Y).det ≠ 0) :
    IsSquare (1 + A ⊗ₖ X + B ⊗ₖ Y).det := by
  let F := crossForm X Y
  have hf : Fᵀ = F := cross_symm _ _
  apply skew_symmetrize _ (J ⊗ₖ F)
  · change Jᵀ ⊗ₖ Fᵀ = _
    rw [hj, hf]
    ext ⟨i,u⟩ ⟨j,v⟩
    simp
  · rw [det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ hc)
  · rw [transpose_add, transpose_add, transpose_one, mul_add, add_mul, mul_add,
        add_mul, one_mul, mul_one, tensor_aux _ _ F _ ha (cross_left X Y),
        tensor_aux _ _ F _ hb (cross_right X Y)]

abbrev Variable := Bool × Fin 2 × Fin 2
abbrev Poly := MvPolynomial Variable ℂ

def probe (w : Bool) : Matrix (Fin 2) (Fin 2) Poly :=
  Matrix.of fun i j => MvPolynomial.X (w,i,j)

private lemma generic_nondegenerate : (crossForm (probe false) (probe true)).det ≠ 0 := by
  let a : Variable → ℂ := fun q =>
    if q.1 then (if q.2.1 = q.2.2 then 0 else 1)
    else (if q.2.1 = 1 ∧ q.2.2 = 1 then 1 else 0)
  intro h
  have t := congrArg (MvPolynomial.eval a) h
  norm_num [det_fin_two, crossForm, probe, a] at t

def tested {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    Matrix (ι × Fin 2) (ι × Fin 2) Poly :=
  1 + (MvPolynomial.C.mapMatrix A) ⊗ₖ probe false +
    (MvPolynomial.C.mapMatrix B) ⊗ₖ probe true

theorem polynomial_square {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B J : Matrix ι ι ℂ)
    (hj : Jᵀ = -J) (hj0 : J.det ≠ 0)
    (ha : J * A = Aᵀ * J) (hb : J * B = Bᵀ * J) :
    IsSquare (tested A B).det := by
  let f : ℂ →+* Poly := MvPolynomial.C
  have ht : ∀ X : Matrix ι ι ℂ, f.mapMatrix Xᵀ = (f.mapMatrix X)ᵀ := fun _ => rfl
  apply tensor_square _ _ (f.mapMatrix J) _ _ _ _ _ _ generic_nondegenerate
  · rw [← ht, hj, map_neg]
  · rw [← RingHom.map_det]
    exact (map_ne_zero_iff f (MvPolynomial.C_injective _ _)).mpr hj0
  · rw [← ht, ← map_mul, ← map_mul, ha]
  · rw [← ht, ← map_mul, ← map_mul, hb]

/- Complex Hermitian pair on four two-dimensional levels. -/
abbrev V := Fin 4 × Fin 2
abbrev M := Matrix V V ℂ
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

def pauliX : Two := !![0, 1; 1, 0]
def pauliZ : Two := !![1, 0; 0, -1]
def skewJ : Two := !![0, 1; -1, 0]
def lev (i : Fin 4) : ℂ := (i.val : ℂ) + 1
def edge : Matrix (Fin 4) (Fin 4) Two :=
  !![0, 1, 1, 1;
     1, 0, Complex.I • pauliX, Complex.I • pauliZ;
     1, (-Complex.I) • pauliX, 0, 0;
     1, (-Complex.I) • pauliZ, 0, 0]

def A : M := diagonal fun i => lev i.1
def B : M := Matrix.of fun i j => edge i.1 j.1 i.2 j.2
def J : M := (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ skewJ

theorem A_hermitian : A.IsHermitian := by
  unfold Matrix.IsHermitian A
  ext i j
  by_cases h : i = j
  · subst i
    simp [lev]
  · simp [h, Ne.symm h]

private lemma edge_star (i j : Fin 4) : (edge i j)ᴴ = edge j i := by
  have xh : pauliXᴴ = pauliX := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [pauliX]
  have zh : pauliZᴴ = pauliZ := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [pauliZ]
  fin_cases i <;> fin_cases j <;> simp [edge, xh, zh]

theorem B_hermitian : B.IsHermitian := by
  unfold Matrix.IsHermitian
  ext ⟨i,u⟩ ⟨j,v⟩
  exact congrFun (congrFun (edge_star j i) u) v

private lemma J_skew : Jᵀ = -J := by
  have h : skewJᵀ = -skewJ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skewJ]
  change ((1 : Matrix (Fin 4) (Fin 4) ℂ)ᵀ ⊗ₖ skewJᵀ) = _
  rw [h, transpose_one]
  ext ⟨i,u⟩ ⟨j,v⟩
  simp [J]

private lemma J_nonzero : J.det ≠ 0 := by
  have h : skewJ.det = 1 := by simp [skewJ, det_fin_two]
  simp [J, det_kronecker, h]

private lemma J_A : J * A = Aᵀ * J := by
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases h : i = j
  · subst i
    simp [A, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  · simp [A, J, Matrix.mul_diagonal, Matrix.diagonal_mul, h]

private lemma J_B : J * B = Bᵀ * J := by
  have step (i j : Fin 4) : skewJ * edge i j = (edge j i)ᵀ * skewJ := by
    have hx : skewJ * pauliX = -(pauliXᵀ * skewJ) := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [skewJ, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
    have hz : skewJ * pauliZ = -(pauliZᵀ * skewJ) := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [skewJ, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [edge, hx, hz]
  ext ⟨i,u⟩ ⟨j,v⟩
  simpa [J, B, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite]
    using congrFun (congrFun (step i j) u) v

theorem example_square : IsSquare (tested A B).det :=
  polynomial_square A B J J_skew J_nonzero J_A J_B

/- Matrix-unit generation, using unital complex subalgebras. -/

private abbrev S : Subalgebra ℂ M := Algebra.adjoin ℂ ({A, B} : Set M)

private def tile (i j : Fin 4) (T : Two) : M :=
  (Matrix.single i j (1 : ℂ)) ⊗ₖ T

private lemma tile_mul (i j k : Fin 4) (T U : Two) :
    tile i j T * tile j k U = tile i k (T * U) := by
  unfold tile
  rw [← mul_kronecker_mul, Matrix.single_mul_single_same, one_mul]

private lemma tile_unit (j : Fin 4) :
    tile j j 1 = diagonal (fun x : V => if x.1 = j then (1 : ℂ) else 0) := by
  ext ⟨i,u⟩ ⟨k,v⟩
  simp only [tile, Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases a : i = j <;> by_cases b : k = j <;> by_cases c : u = v <;>
    simp_all [eq_comm]

private lemma level_mem (i : Fin 4) : tile i i 1 ∈ S := by
  have ha : A ∈ S := Algebra.subset_adjoin (by simp)
  have f (a b c d : ℂ) : diagonal (fun x : V =>
      d * ((lev x.1 - a) * (lev x.1 - b) * (lev x.1 - c))) ∈ S := by
    have g (t : ℂ) : diagonal (fun x : V => lev x.1 - t) ∈ S := by
      have z := S.sub_mem ha (S.smul_mem S.one_mem t)
      change (diagonal (fun x : V => lev x.1)) - t • diagonal (fun _ : V => (1 : ℂ)) ∈ S at z
      rw [← Matrix.diagonal_smul, Matrix.diagonal_sub] at z
      simpa only [Pi.smul_apply, smul_eq_mul, mul_one] using z
    have z := S.smul_mem (S.mul_mem (S.mul_mem (g a) (g b)) (g c)) d
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_smul] at z
    exact z
  rw [tile_unit]
  fin_cases i
  · convert f 2 3 4 (-1/6) using 1
    congr 1
    funext ⟨j,u⟩
    fin_cases j <;> norm_num [lev]
  · convert f 1 3 4 (1/2) using 1
    congr 1
    funext ⟨j,u⟩
    fin_cases j <;> norm_num [lev]
  · convert f 1 2 4 (-1/2) using 1
    congr 1
    funext ⟨j,u⟩
    fin_cases j <;> norm_num [lev]
  · convert f 1 2 3 (1/6) using 1
    congr 1
    funext ⟨j,u⟩
    fin_cases j <;> norm_num [lev]

private lemma edge_mem (i j : Fin 4) : tile i j (edge i j) ∈ S := by
  have hb : B ∈ S := Algebra.subset_adjoin (by simp)
  have he : tile i i 1 * B * tile j j 1 = tile i j (edge i j) := by
    rw [tile_unit, tile_unit]
    ext ⟨a,u⟩ ⟨b,v⟩
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, tile, B, of_apply,
      Matrix.kronecker_apply, Matrix.single_apply]
    by_cases h : a = i <;> by_cases k : b = j <;> simp_all [eq_comm]
  rw [← he]
  exact S.mul_mem (S.mul_mem (level_mem i) hb) (level_mem j)

private lemma route (i j : Fin 4) : tile i j 1 ∈ S := by
  have l (k : Fin 4) : tile k 0 1 ∈ S := by
    fin_cases k
    · exact level_mem 0
    · exact edge_mem 1 0
    · exact edge_mem 2 0
    · exact edge_mem 3 0
  have r (k : Fin 4) : tile 0 k 1 ∈ S := by
    fin_cases k
    · exact level_mem 0
    · exact edge_mem 0 1
    · exact edge_mem 0 2
    · exact edge_mem 0 3
  simpa only [tile_mul, one_mul] using S.mul_mem (l i) (r j)

private lemma transport {i j : Fin 4} {T : Two}
    (h : tile i j T ∈ S) (a b : Fin 4) : tile a b T ∈ S := by
  simpa only [tile_mul, one_mul, mul_one] using
    S.mul_mem (S.mul_mem (route a i) h) (route j b)

private lemma paulis (i j : Fin 4) : tile i j pauliX ∈ S ∧ tile i j pauliZ ∈ S := by
  have isolate (T : Two) (h : tile i j (Complex.I • T) ∈ S) : tile i j T ∈ S := by
    have hm := S.smul_mem h (-Complex.I)
    simpa [tile, Matrix.kronecker_smul, smul_smul] using hm
  constructor
  · exact isolate pauliX (transport (edge_mem 1 2) i j)
  · exact isolate pauliZ (transport (edge_mem 1 3) i j)

private lemma fine_unit (i j : Fin 4) (u v : Fin 2) (z : ℂ) :
    Matrix.single (i,u) (j,v) z ∈ S := by
  have right (v : Fin 2) : tile i j (Matrix.single v v 1) ∈ S := by
    have h (c : ℂ) : tile i j (((1/2 : ℂ) • (1 : Two)) + c • pauliZ) ∈ S := by
      simpa only [tile, Matrix.kronecker_add, Matrix.kronecker_smul]
        using S.add_mem (S.smul_mem (route i j) (1/2 : ℂ))
          (S.smul_mem (paulis i j).2 c)
    fin_cases v
    · have eq : Matrix.single 0 0 (1 : ℂ) =
          ((1/2 : ℂ) • (1 : Two)) + (1/2 : ℂ) • pauliZ := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          norm_num [pauliZ, Matrix.single_apply, Matrix.one_apply]
      exact eq.symm ▸ h (1/2)
    · have eq : Matrix.single 1 1 (1 : ℂ) =
          ((1/2 : ℂ) • (1 : Two)) + (-1/2 : ℂ) • pauliZ := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          norm_num [pauliZ, Matrix.single_apply, Matrix.one_apply]
      exact eq.symm ▸ h (-1/2)
  have both : tile i j (Matrix.single u v 1) ∈ S := by
    by_cases h : u = v
    · subst u; exact right v
    have he : pauliX * Matrix.single v v 1 = Matrix.single u v (1 : ℂ) := by
      ext a b
      fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases b <;>
        simp_all [pauliX, Matrix.mul_apply, Matrix.single_apply]
    have hm := S.mul_mem (paulis i i).1 (right v)
    rwa [tile_mul, he] at hm
  simpa only [tile, Matrix.single_kronecker_single, Matrix.smul_single, one_mul,
    smul_eq_mul, mul_one] using S.smul_mem both z

theorem example_generates : Algebra.adjoin ℂ ({A, B} : Set M) = ⊤ := by
  apply top_unique
  intro X _
  rw [Matrix.matrix_eq_sum_single X]
  apply S.sum_mem
  rintro ⟨i,u⟩ _
  apply S.sum_mem
  rintro ⟨j,v⟩ _
  exact fine_unit i j u v _

theorem size_eight :
    ∃ P Q : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ,
      P.IsHermitian ∧ Q.IsHermitian ∧
      Algebra.adjoin ℂ ({P,Q} : Set M) = ⊤ ∧ IsSquare (tested P Q).det :=
  ⟨A, B, A_hermitian, B_hermitian, example_generates, example_square⟩

end Extensions.BinaryPencil

#print axioms Extensions.BinaryPencil.skew_det_isSquare
#print axioms Extensions.BinaryPencil.skew_symmetrize
#print axioms Extensions.BinaryPencil.tensor_square
#print axioms Extensions.BinaryPencil.polynomial_square
#print axioms Extensions.BinaryPencil.A_hermitian
#print axioms Extensions.BinaryPencil.B_hermitian
#print axioms Extensions.BinaryPencil.example_square
#print axioms Extensions.BinaryPencil.example_generates
#print axioms Extensions.BinaryPencil.size_eight
