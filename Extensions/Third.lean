import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
Rectangular partial transpose, an operator inequality and the ensuing
trace bound for arbitrary finite label and receiver spaces. Matrix
inequalities use the Loewner order.
-/
noncomputable section
namespace Extensions
namespace Third
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate

abbrev Mat (I : Type) := Matrix I I ℂ
abbrev Rect (A X B Y : Type) := Matrix (A × X) (B × Y) ℂ
variable {A X B Y : Type}

/-- Partial transpose on the first tensor factor, also for rectangular
blocks whose row label and column label spaces can differ. -/
def pt (V : Rect A X B Y) : Rect B X A Y :=
  Matrix.of fun i j => V (j.1,i.2) (i.1,j.2)

lemma pt_adjoint (V : Rect A X B Y) : pt Vᴴ = (pt V)ᴴ := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rfl

lemma pt_twice (V : Rect A X B Y) : pt (pt V) = V := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rfl

def rt {I : Type} [Fintype I] (T : Mat I) : ℝ := T.trace.re

lemma rt_pt [Fintype A] [Fintype X] (P : Mat (A × X)) : rt (pt P) = rt P := by
  simp [rt, Matrix.trace, pt, Matrix.diag]

section Unroll
variable [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

lemma trace_pt_adj (Z V : Rect A X B Y) :
    (pt Z * (pt V)ᴴ).trace = (Z * Vᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, pt, Matrix.of_apply]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]

variable [DecidableEq B]

/-- The row (a,b,c,y) selects the y component of V_ac† applied to ψ_b. -/
def row (V : Rect A X B Y) : Matrix (A × B × B × Y) (B × X) ℂ :=
  Matrix.of fun p q =>
    if p.2.1 = q.1 then star (V (p.1,q.2) (p.2.2.1,p.2.2.2)) else 0
def rev (V : Rect A X B Y) : Matrix (A × B × B × Y) (B × X) ℂ :=
  Matrix.of fun p q =>
    if p.2.2.1 = q.1 then star (V (p.1,q.2) (p.2.1,p.2.2.2)) else 0

def slice (V : Rect A X B Y) (a : A) : Mat X :=
  (V*Vᴴ).submatrix (Prod.mk a) (Prod.mk a)

omit [Fintype X] in
lemma cross (V : Rect A X B Y) :
    (row V)ᴴ * rev V = pt (pt V * (pt V)ᴴ) := by
  ext ⟨b,x⟩ ⟨c,z⟩
  simp [row,rev,pt,Matrix.mul_apply, Fintype.sum_prod_type,
    apply_ite,ite_mul,Finset.sum_ite_irrel]

omit [Fintype X] in
lemma cross_rev (V : Rect A X B Y) :
    (rev V)ᴴ * row V = pt (pt V * (pt V)ᴴ) := by
  ext ⟨b,x⟩ ⟨c,z⟩
  simp [row,rev,pt,Matrix.mul_apply, Fintype.sum_prod_type,
    apply_ite,ite_mul,Finset.sum_ite_irrel]

omit [Fintype X] in
lemma diagonal_row (V : Rect A X B Y) :
    (row V)ᴴ * row V = ∑ a : A, (1 : Mat B) ⊗ₖ slice V a := by
  ext ⟨b,x⟩ ⟨c,z⟩
  by_cases h : b=c
  · subst c
    simp [row,slice,Matrix.mul_apply,Fintype.sum_prod_type, Matrix.sum_apply,
      mul_ite,Finset.sum_ite_irrel]
  · simp [row,slice,Matrix.mul_apply,Fintype.sum_prod_type, Matrix.sum_apply,
      mul_ite,Finset.sum_ite_irrel,h,Ne.symm h]

omit [Fintype X] in
lemma diagonal_rev (V : Rect A X B Y) :
    (rev V)ᴴ * rev V = ∑ a : A, (1 : Mat B) ⊗ₖ slice V a := by
  ext ⟨b,x⟩ ⟨c,z⟩
  by_cases h : b=c
  · subst c
    simp [rev,slice,Matrix.mul_apply,Fintype.sum_prod_type, Matrix.sum_apply,
      mul_ite,Finset.sum_ite_irrel]
  · simp [rev,slice,Matrix.mul_apply,Fintype.sum_prod_type, Matrix.sum_apply,
      mul_ite,Finset.sum_ite_irrel,h,Ne.symm h]

lemma square_bound (V : Rect A X B Y) :
    pt (pt V * (pt V)ᴴ) ≤ ∑ a : A, (1 : Mat B) ⊗ₖ slice V a := by
  have h := (posSemidef_conjTranspose_mul_self (row V-rev V)).nonneg
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,diagonal_row,cross,cross_rev,
    diagonal_rev] at h
  let X0 := (∑ a : A, (1 : Mat B) ⊗ₖ slice V a) - pt (pt V * (pt V)ᴴ)
  have he : 0 ≤ X0 + X0 := by
    unfold X0
    rw [← sub_neg_eq_add,neg_sub]
    exact h
  have hh : 0 ≤ ((1/2:ℝ) • (X0+X0)) :=
    (he.posSemidef.smul (by norm_num : (0:ℝ) ≤ 1/2)).nonneg
  rw [smul_add,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul] at hh
  exact sub_nonneg.mp hh

variable [DecidableEq A] [DecidableEq X]

omit [Fintype A] [Fintype X] [DecidableEq B] in
lemma slice_bound (V : Rect A X B Y) (hV : V*Vᴴ ≤ 1) (a : A) : slice V a ≤ 1 := by
  have h := (Matrix.le_iff.mp hV).submatrix (Prod.mk a)
  have he : (1 : Mat (A × X)).submatrix (Prod.mk a) (Prod.mk a) = 1 := by
    ext x y
    simp [Matrix.one_apply]
  change ((1 : Mat (A × X)).submatrix (Prod.mk a) (Prod.mk a) - slice V a).PosSemidef at h
  rw [he] at h
  exact Matrix.le_iff.mpr h

/-- The rectangular partial transpose has the following upper bound on
the retransposed output Gram matrix. Only row contraction is needed. -/
theorem rectangular (V : Rect A X B Y) (hV : V*Vᴴ ≤ 1) :
    pt (pt V * (pt V)ᴴ) ≤ Fintype.card A • (1 : Mat (B × X)) := by
  apply (square_bound V).trans
  have h (a : A) : (1 : Mat B) ⊗ₖ slice V a ≤ 1 := by
    have hh := (PosSemidef.one (n:=B) (R:=ℂ)).kronecker
      (Matrix.le_iff.mp (slice_bound V hV a))
    have he : (1 : Mat B) ⊗ₖ ((1 : Mat X) - slice V a) =
        1 - (1 : Mat B) ⊗ₖ slice V a := by
      conv_rhs => lhs; rw [← Matrix.one_kronecker_one]
      ext ⟨b,x⟩ ⟨c,z⟩
      simp only [Matrix.kronecker_apply, Matrix.sub_apply,mul_sub]
    rw [he] at hh
    exact Matrix.le_iff.mpr hh
  simpa only [Finset.sum_const,Finset.card_univ] using
    Finset.sum_le_sum (s:=Finset.univ) (fun a _ => h a)

#print axioms rectangular
end Unroll

section Cauchy
variable {I J R : Type} [Fintype I] [Fintype J] [Fintype R]

lemma trace_rect (U V : Matrix I R ℂ) :
    (U*Vᴴ).trace = ∑ p : I × R, U p.1 p.2 * conj (V p.1 p.2) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply,Fintype.sum_prod_type]

lemma rt_sq (U : Matrix I R ℂ) :
    rt (U*Uᴴ) = ∑ p : I × R, ‖U p.1 p.2‖^2 := by
  simp only [rt,trace_rect,Complex.mul_conj,Complex.re_sum,Complex.ofReal_re,Complex.sq_norm]

lemma trace_cauchy (U V : Matrix I R ℂ) :
    ‖(U * Vᴴ).trace‖^2 ≤ rt (U*Uᴴ) * rt (V*Vᴴ) := by
  rw [trace_rect,rt_sq,rt_sq]
  have h := norm_sum_le (univ : Finset (I × R))
    (fun p => U p.1 p.2 * conj (V p.1 p.2))
  simp only [norm_mul,Complex.norm_conj] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

lemma tr_nonneg {P : Mat I} (h : 0 ≤ P) : 0 ≤ rt P := by
  simpa only [rt,Complex.zero_re] using Complex.re_le_re h.posSemidef.trace_nonneg

lemma tr_mono [DecidableEq I] {P U V : Mat I} (hp : 0 ≤ P) (h : U ≤ V) :
    rt (P*U) ≤ rt (P*V) := by
  let T := CFC.sqrt P
  have ht : T.IsHermitian := (CFC.sqrt_nonneg P).posSemidef.isHermitian
  have he : T*T=P := CFC.sqrt_mul_sqrt_self P hp
  have hq := tr_nonneg ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same T).nonneg
  rw [ht.eq,rt,Matrix.trace_mul_cycle,he,mul_sub,Matrix.trace_sub,Complex.sub_re] at hq
  exact sub_nonneg.mp hq

/-- Two-block trace Schwarz, including singular diagonal blocks. -/
theorem block_cauchy [DecidableEq I] [DecidableEq J]
    {P : Mat I} {Q : Mat J} {Z : Matrix I J ℂ}
    (h : 0 ≤ Matrix.fromBlocks P Z Zᴴ Q) (W : Matrix I J ℂ) :
    ‖(Z*Wᴴ).trace‖^2 ≤ rt (P*(W*Wᴴ)) * rt Q := by
  let D := CFC.sqrt (Matrix.fromBlocks P Z Zᴴ Q)
  have hd : D.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have he : D*Dᴴ = Matrix.fromBlocks P Z Zᴴ Q := by
    rw [hd.eq]
    exact CFC.sqrt_mul_sqrt_self _ h
  let F : Matrix I (I ⊕ J) ℂ := D.submatrix Sum.inl id
  let G : Matrix J (I ⊕ J) ℂ := D.submatrix Sum.inr id
  have hp : F*Fᴴ = P := by
    ext i j
    have hu := congrArg (fun M => M (Sum.inl i) (Sum.inl j)) he
    simpa [F,Matrix.mul_apply] using hu
  have hq : G*Gᴴ = Q := by
    ext i j
    have hu := congrArg (fun M => M (Sum.inr i) (Sum.inr j)) he
    simpa [G,Matrix.mul_apply] using hu
  have hz : F*Gᴴ = Z := by
    ext i j
    have hu := congrArg (fun M => M (Sum.inl i) (Sum.inr j)) he
    simpa [F,G,Matrix.mul_apply] using hu
  have hh := trace_cauchy (Wᴴ*F) G
  have ha : rt (Wᴴ*F*(Wᴴ*F)ᴴ) = rt (P*(W*Wᴴ)) := by
    unfold rt
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc F,
      hp, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [ha,hq,Matrix.mul_assoc Wᴴ,hz,Matrix.trace_mul_comm] at hh
  exact hh

end Cauchy
#print axioms block_cauchy

section Bounds
variable [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

lemma trace_move (P T : Mat (B × X)) :
    rt (pt P*T) = rt (P * pt T) := by
  have hh := trace_pt_adj P (pt T)ᴴ
  rw [pt_adjoint,pt_twice,conjTranspose_conjTranspose,conjTranspose_conjTranspose] at hh
  exact congrArg Complex.re hh

variable [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]

omit [Fintype B] [Fintype Y] [DecidableEq B] [DecidableEq Y] in
lemma contraction_adj (V : Matrix A X ℂ) (hv : V*Vᴴ ≤ 1) : Vᴴ*V ≤ 1 := by
  let T := Vᴴ*V
  have ht : T.IsHermitian := isHermitian_conjTranspose_mul_self _
  have hp := posSemidef_conjTranspose_mul_self ((1:Mat X)-T)
  have he : ((1:Mat X)-T).IsHermitian := isHermitian_one.sub ht
  rw [he.eq] at hp
  have hq := (Matrix.le_iff.mp hv).conjTranspose_mul_mul_same V
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc (Vᴴ*V)] at hq
  have h : (1-T)*(1-T)+(T-T*T) = 1-T := by noncomm_ring
  exact Matrix.le_iff.mpr (h ▸ hp.add hq)

variable {P : Mat (B × X)} {Q : Mat (A × Y)}
  {Z V : Rect A X B Y}

/-- One orientation of the PPT estimate. Only positivity of P in the
original matrix is needed in addition to the transposed block test. -/
theorem ppt_row (hp : 0 ≤ P)
    (ht : 0 ≤ Matrix.fromBlocks (pt P) (pt Z) (pt Z)ᴴ (pt Q)) (hv : V*Vᴴ ≤ 1) :
    ‖(Z*Vᴴ).trace‖^2 ≤ (Fintype.card A:ℝ) * rt P * rt Q := by
  have hi := block_cauchy ht (pt V)
  rw [trace_pt_adj,rt_pt,trace_move] at hi
  have hj := tr_mono hp (rectangular V hv)
  have hq : 0 ≤ rt Q := by
    have hg : (pt Q).PosSemidef := ht.posSemidef.submatrix Sum.inr
    rw [← rt_pt Q]
    exact tr_nonneg hg.nonneg
  apply hi.trans
  apply mul_le_mul_of_nonneg_right _ hq
  apply hj.trans
  rw [Matrix.mul_smul,mul_one,rt,rt,Matrix.trace_smul]
  simp [nsmul_eq_mul]

theorem ppt_col (hq : 0 ≤ Q)
    (ht : 0 ≤ Matrix.fromBlocks (pt P) (pt Z) (pt Z)ᴴ (pt Q)) (hv : V*Vᴴ ≤ 1) :
    ‖(Z*Vᴴ).trace‖^2 ≤ (Fintype.card B:ℝ) * rt P * rt Q := by
  have hr : 0 ≤ Matrix.fromBlocks (pt Q) (pt Zᴴ) (pt Zᴴ)ᴴ (pt P) := by
    have h := ht.posSemidef.submatrix (@Sum.swap _ _)
    rw [Matrix.fromBlocks_submatrix_sum_swap_sum_swap] at h
    simpa only [pt_adjoint,conjTranspose_conjTranspose] using h.nonneg
  have hv' : Vᴴ * Vᴴᴴ ≤ 1 := by
    rw [conjTranspose_conjTranspose]
    exact contraction_adj V hv
  have hs := ppt_row hq hr hv'
  rw [conjTranspose_conjTranspose, Matrix.trace_mul_comm] at hs
  have hb : (V*Zᴴ).trace = star (Z * Vᴴ).trace := by
    rw [← Matrix.trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [hb,norm_star] at hs
  rw [mul_right_comm _ (rt P) (rt Q)]
  exact hs

/-- Both directions for fully rectangular label and receiver blocks. -/
theorem ppt_pair (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (ht : 0 ≤ Matrix.fromBlocks (pt P) (pt Z) (pt Z)ᴴ (pt Q)) (hv : V*Vᴴ ≤ 1) :
    ‖(Z*Vᴴ).trace‖^2 ≤
      (min (Fintype.card A) (Fintype.card B):ℝ) * rt P * rt Q := by
  rcases le_total (Fintype.card A:ℝ) (Fintype.card B:ℝ) with h|h
  · rw [min_eq_left h]
    exact ppt_row hp ht hv
  · rw [min_eq_right h]
    exact ppt_col hq ht hv

#print axioms ppt_row
#print axioms ppt_pair
end Bounds

section Weighted
variable [Fintype A] [Fintype X] [Fintype B] [Fintype Y]
variable [DecidableEq A] [DecidableEq X] [DecidableEq B] [DecidableEq Y]

/-- Diagonal row budget with independent weight on each Alice coordinate. -/
def budget (X : Type) [DecidableEq X] (e : A → ℝ) : Mat (A × X) :=
  Matrix.diagonal (fun p => (e p.1 : ℂ))

omit [Fintype A] [Fintype X] [DecidableEq B] [DecidableEq Y] in
lemma slice_weighted (V : Rect A X B Y) (e : A → ℝ)
    (hV : V*Vᴴ ≤ budget X e) (a : A) : slice V a ≤ e a • (1 : Mat X) := by
  have h := (Matrix.le_iff.mp hV).submatrix (Prod.mk a)
  have he : (budget X e).submatrix (Prod.mk a) (Prod.mk a) = e a • (1 : Mat X) := by
    ext x y
    by_cases hxy : x=y
    · subst y
      simp [budget]
    · simp [budget,hxy]
  change ((budget X e).submatrix (Prod.mk a) (Prod.mk a) - slice V a).PosSemidef at h
  rw [he] at h
  exact Matrix.le_iff.mpr h

omit [DecidableEq Y] [DecidableEq A] in
theorem sliced (V : Rect A X B Y) (e : A → ℝ) (hV : ∀ a, slice V a ≤ e a • (1 : Mat X)) :
    pt (pt V * (pt V)ᴴ) ≤ (∑ a, e a) • (1 : Mat (B × X)) := by
  apply (square_bound V).trans
  have h (a : A) : (1 : Mat B) ⊗ₖ slice V a ≤ e a • (1 : Mat (B × X)) := by
    have hh := (PosSemidef.one (n:=B) (R:=ℂ)).kronecker
      (Matrix.le_iff.mp (hV a))
    have he : (1 : Mat B) ⊗ₖ (e a • (1 : Mat X) - slice V a) =
        e a • (1 : Mat (B × X)) - (1 : Mat B) ⊗ₖ slice V a := by
      conv_rhs => lhs; rhs; rw [← Matrix.one_kronecker_one]
      ext ⟨b,x⟩ ⟨c,z⟩
      simp only [Matrix.kronecker_apply, Matrix.sub_apply,Matrix.smul_apply,mul_sub,
        mul_smul_comm]
    rw [he] at hh
    exact Matrix.le_iff.mpr hh
  rw [Finset.sum_smul]
  exact Finset.sum_le_sum (fun a _ => h a)

omit [DecidableEq Y] in
theorem weighted (V : Rect A X B Y) (e : A → ℝ) (hV : V*Vᴴ ≤ budget X e) :
    pt (pt V * (pt V)ᴴ) ≤ (∑ a, e a) • (1 : Mat (B × X)) :=
  sliced V e (slice_weighted V e hV)

theorem sliced_trace {P : Mat (B × X)} {Q : Mat (A × Y)}
    {Z V : Rect A X B Y} (hp : 0 ≤ P)
    (ht : 0 ≤ Matrix.fromBlocks (pt P) (pt Z) (pt Z)ᴴ (pt Q))
    (e : A → ℝ) (hv : ∀ a, slice V a ≤ e a • (1 : Mat X)) :
    ‖(Z*Vᴴ).trace‖^2 ≤ (∑ a, e a) * rt P * rt Q := by
  have hi := block_cauchy ht (pt V)
  rw [trace_pt_adj,rt_pt,trace_move] at hi
  have hj := tr_mono hp (sliced V e hv)
  have hq : 0 ≤ rt Q := by
    have hg : (pt Q).PosSemidef := ht.posSemidef.submatrix Sum.inr
    rw [← rt_pt Q]
    exact tr_nonneg hg.nonneg
  apply hi.trans
  apply mul_le_mul_of_nonneg_right _ hq
  apply hj.trans
  rw [Matrix.mul_smul,mul_one,rt,rt,Matrix.trace_smul]
  simp

theorem weighted_trace {P : Mat (B × X)} {Q : Mat (A × Y)}
    {Z V : Rect A X B Y} (hp : 0 ≤ P)
    (ht : 0 ≤ Matrix.fromBlocks (pt P) (pt Z) (pt Z)ᴴ (pt Q))
    (e : A → ℝ) (hv : V*Vᴴ ≤ budget X e) :
    ‖(Z*Vᴴ).trace‖^2 ≤ (∑ a, e a) * rt P * rt Q :=
  sliced_trace hp ht e (slice_weighted V e hv)

theorem operator_trace {P : Mat (B × X)} {Q : Mat (A × Y)}
    {Z V : Rect A X B Y} {T : Mat A} (hp : 0 ≤ P)
    (ht : 0 ≤ Matrix.fromBlocks (pt P) (pt Z) (pt Z)ᴴ (pt Q))
    (hT : T.IsHermitian) (hv : V*Vᴴ ≤ T ⊗ₖ (1 : Mat X)) :
    ‖(Z*Vᴴ).trace‖^2 ≤ rt T * rt P * rt Q := by
  have he : rt T = ∑ a, (T a a).re := by simp [rt, Matrix.trace, Matrix.diag,Complex.re_sum]
  rw [he]
  apply sliced_trace hp ht
  intro a
  have hl := (Matrix.le_iff.mp hv).submatrix (Prod.mk a)
  change ((T ⊗ₖ (1 : Mat X)).submatrix (Prod.mk a) (Prod.mk a) - slice V a).PosSemidef at hl
  have hh : (T ⊗ₖ (1 : Mat X)).submatrix (Prod.mk a) (Prod.mk a) =
      (T a a).re • (1 : Mat X) := by
    have him : (T a a).im = 0 := by
      have h := congrArg Complex.im (hT.apply a a)
      simp only [Complex.star_def,Complex.conj_im] at h
      linarith
    have ha : ((T a a).re : ℂ) = T a a := by
      apply Complex.ext <;> simp [him]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.kronecker_apply,
      Matrix.smul_apply,Complex.real_smul,ha]
  rw [hh] at hl
  exact Matrix.le_iff.mpr hl

omit [DecidableEq B] [DecidableEq Y] in
/-- A row-scaled contraction satisfies the spectral budget. -/
theorem scale_budget (V : Rect A X B Y) (e : A → ℝ) (he : ∀ a, 0 ≤ e a)
    (hv : V*Vᴴ ≤ 1) :
    let D := budget X (fun a => Real.sqrt (e a))
    D * V * (D * V)ᴴ ≤ budget X e := by
  intro D
  have hd : D * Dᴴ = budget X e := by
    unfold D budget
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (he p.1)]
  have hh := (Matrix.le_iff.mp hv).mul_mul_conjTranspose_same D
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hd] at hh
  apply Matrix.le_iff.mpr
  rw [conjTranspose_mul, ← Matrix.mul_assoc,Matrix.mul_assoc D V Vᴴ]
  exact hh

#print axioms weighted_trace
#print axioms scale_budget
end Weighted

section Compression
variable {J M : Type}

lemma two_corners {H : Mat J} (h : 0 ≤ H) (f g : M → J) :
    0 ≤ Matrix.fromBlocks (H.submatrix f f) (H.submatrix f g)
      (H.submatrix f g)ᴴ (H.submatrix g g) := by
  have hh : Matrix.fromBlocks (H.submatrix f f) (H.submatrix f g)
      (H.submatrix f g)ᴴ (H.submatrix g g) =
      H.submatrix (Sum.elim f g) (Sum.elim f g) := by
    ext (i|i) (j|j)
    · rfl
    · rfl
    · exact h.posSemidef.isHermitian.apply _ _
    · rfl
  rw [hh]
  exact (h.posSemidef.submatrix _).nonneg

lemma real_mean {z : ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ‖z‖^2 ≤ a*b) : z.re ≤ (a+b)/2 := by
  have hr := Complex.re_le_norm z
  have hm : 0 ≤ (a+b)/2 := by positivity
  apply hr.trans
  apply (sq_le_sq₀ (norm_nonneg z) hm).mp
  linarith only [h,sq_nonneg (a-b)]

end Compression

abbrev Bip (I A X : Type) := Mat ((I × A) × (I × X))
variable {I : Type}

def pick (i j : I) (p : A × X) : (I × A) × (I × X) := ((i,p.1),(j,p.2))
def diagBlock (ρ : Bip I A X) (i j : I) := ρ.submatrix (pick i j) (pick i j)
def correct (ρ : Bip I A X) (i j : I) := ρ.submatrix (pick i i) (pick j j)

lemma positive_block (ρ : Bip I A X) (hp : 0 ≤ ρ) (i j : I) :
    0 ≤ diagBlock ρ i j :=
  (hp.posSemidef.submatrix _).nonneg

lemma ppt_extract (ρ : Bip I A X) (ht : 0 ≤ pt ρ) (i j : I) :
    0 ≤ Matrix.fromBlocks (pt (diagBlock ρ j i)) (pt (correct ρ i j))
      (pt (correct ρ i j))ᴴ (pt (diagBlock ρ i j)) :=
  two_corners ht (pick j i) (pick i j)

section Blocks
variable [Fintype A] [Fintype X]

def prob (ρ : Bip I A X) (i j : I) : ℝ := rt (diagBlock ρ i j)
def value (ρ : Bip I A X) (V : I → I → Mat (A × X)) (i j : I) : ℝ :=
  rt (correct ρ i j * (V i j)ᴴ)

lemma prob_nonneg {ρ : Bip I A X} (hp : 0 ≤ ρ) (i j : I) : 0 ≤ prob ρ i j :=
  tr_nonneg (positive_block ρ hp i j)

lemma prob_total [Fintype I] (ρ : Bip I A X) : (∑ i, ∑ j, prob ρ i j) = rt ρ := by
  simp only [prob,rt,diagBlock,Matrix.trace,Matrix.diag, Matrix.submatrix_apply,
    pick, Fintype.sum_prod_type,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

variable [DecidableEq A] [DecidableEq X]

theorem psd_value {ρ : Bip I A X} (hp : 0 ≤ ρ) {V : I → I → Mat (A × X)}
    (hv : ∀ i j, V i j * (V i j)ᴴ ≤ 1) (i j : I) :
    value ρ V i j ≤ (prob ρ i i+prob ρ j j)/2 := by
  have h := block_cauchy (two_corners hp (pick i i) (pick j j)) (V i j)
  apply real_mean (prob_nonneg hp i i) (prob_nonneg hp j j)
  have he := tr_mono (positive_block ρ hp i i) (hv i j)
  rw [mul_one] at he
  exact h.trans (mul_le_mul_of_nonneg_right he (prob_nonneg hp j j))

theorem ppt_value {ρ : Bip I A X} (hp : 0 ≤ ρ) (ht : 0 ≤ pt ρ)
    {V : I → I → Mat (A × X)} (hv : ∀ i j, V i j * (V i j)ᴴ ≤ 1) (i j : I) :
    value ρ V i j ≤ Real.sqrt (Fintype.card A) * (prob ρ i j + prob ρ j i)/2 := by
  have h := ppt_row (positive_block ρ hp j i) (ppt_extract ρ ht i j) (hv i j)
  rw [mul_add]
  have hs := Real.sqrt_nonneg (Fintype.card A)
  apply real_mean (mul_nonneg hs (prob_nonneg hp i j)) (mul_nonneg hs (prob_nonneg hp j i))
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity)]
  unfold prob
  linarith only [h]

#print axioms psd_value
#print axioms ppt_value
end Blocks

section Scalar
variable [Fintype I]

lemma sum_correct {p c : I → I → ℝ} (h : ∀ i j, c i j ≤ (p i i + p j j)/2) :
    (∑ i, ∑ j, c i j) ≤ (Fintype.card I:ℝ) * (∑ i, p i i) := by
  have hh := Finset.sum_le_sum (s:=univ) (fun i _ =>
    Finset.sum_le_sum (s:=univ) (fun j _ => h i j))
  simp only [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at hh
  linarith only [hh]

lemma sum_wrong [DecidableEq I] {p c : I → I → ℝ} {r : ℝ}
    (h : ∀ i j, c i j ≤ (p i i+p j j)/2)
    (hw : ∀ i j, c i j ≤ r*(p i j+p j i)/2)
    (hs : (∑ i, ∑ j, p i j) = 1) :
    (∑ i, ∑ j, c i j) ≤ r+(1-r)*(∑ i, p i i) := by
  have h' (i j : I) : c i j ≤ r*(p i j+p j i)/2 +
      (if j=i then (1-r)*p i i else 0) := by
    by_cases he : j=i
    · subst j
      rw [if_pos rfl]
      linarith only [h i i]
    · rw [if_neg he,add_zero]
      exact hw i j
  have hh := Finset.sum_le_sum (s:=univ) (fun i _ =>
    Finset.sum_le_sum (s:=univ) (fun j _ => h' i j))
  have hs' : (∑ i, ∑ j, p j i) = 1 := by rw [Finset.sum_comm,hs]
  simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, hs, hs'] at hh
  linarith only [hh]

/-- Sharp interpolation of the diagonal and off-diagonal bounds. -/
theorem sum_bound [Nonempty I] {p c : I → I → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ i j, c i j ≤ (p i i+p j j)/2)
    (hw : ∀ i j, c i j ≤ r*(p i j+p j i)/2)
    (hs : (∑ i, ∑ j, p i j) = 1) :
    (∑ i, ∑ j, c i j)/(Fintype.card I:ℝ) ≤ r/(r+Fintype.card I-1) := by
  classical
  have hL : 0 < (Fintype.card I:ℝ) := by positivity
  have hu := mul_le_mul_of_nonneg_left (sum_correct h) (sub_nonneg.mpr hr)
  have hv := mul_le_mul_of_nonneg_left (sum_wrong h hw hs) hL.le
  rw [div_le_div_iff₀ hL (by linarith : 0 < r+Fintype.card I-1)]
  linarith only [hu,hv]

end Scalar

section Test
variable [Fintype I] [Fintype A] [Fintype X]

/-- The probability functional uses all correct blocks, including the
diagonal. The factor 1/L is part of the private-state test. -/
def acceptance (ρ : Bip I A X) (V : I → I → Mat (A × X)) :=
  (∑ i, ∑ j, value ρ V i j)/(Fintype.card I:ℝ)

variable [DecidableEq A] [DecidableEq X] [Nonempty A] [Nonempty I]

/-- Every PSD, PPT, unit-trace matrix obeys the acceptance bound for
every family of pair contractions. This includes all twisting unitaries. -/
theorem privacy {ρ : Bip I A X} (hp : 0 ≤ ρ) (ht : 0 ≤ pt ρ) (hn : rt ρ=1)
    {V : I → I → Mat (A × X)} (hv : ∀ i j, V i j * (V i j)ᴴ ≤ 1) :
    acceptance ρ V ≤ Real.sqrt (Fintype.card A) /
      (Real.sqrt (Fintype.card A)+Fintype.card I-1) := by
  have hr : 1 ≤ Real.sqrt (Fintype.card A) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Fintype.card_pos (α:=A)
  exact sum_bound hr (psd_value hp hv) (ppt_value hp ht hv) ((prob_total ρ).trans hn)

omit [Fintype I] [Nonempty I] [Nonempty A] in
lemma unitary_pairs {U : I → Mat (A × X)} (hu : ∀ i, (U i)ᴴ * U i = 1) (i j : I) :
    ((U i)ᴴ * U j) * ((U i)ᴴ * U j)ᴴ ≤ 1 := by
  have h := contraction_adj (U j)ᴴ (by rw [conjTranspose_conjTranspose, hu])
  rw [conjTranspose_conjTranspose] at h
  have hk := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same (U i)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hu] at hk
  apply Matrix.le_iff.mpr
  rw [conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc] at hk ⊢
  exact hk

theorem rejection {ρ : Bip I A X} (hp : 0 ≤ ρ) (ht : 0 ≤ pt ρ) (hn : rt ρ=1)
    {U : I → Mat (A × X)} (hu : ∀ i, (U i)ᴴ * U i = 1) :
    (Fintype.card I-1 : ℝ)/(Real.sqrt (Fintype.card A)+Fintype.card I-1)
       ≤ 1 - acceptance ρ (fun i j => (U i)ᴴ * U j) := by
  have h := privacy hp ht hn (V:=fun i j => (U i)ᴴ * U j) (unitary_pairs hu)
  have hr : 1 ≤ Real.sqrt (Fintype.card A) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Fintype.card_pos (α:=A)
  have hL : 0 < (Fintype.card I:ℝ) := by positivity
  have he : (Fintype.card I-1 : ℝ)/(Real.sqrt (Fintype.card A)+Fintype.card I-1)
       = 1 - Real.sqrt (Fintype.card A)/(Real.sqrt (Fintype.card A)+Fintype.card I-1) := by
    have hd : 0 < Real.sqrt (Fintype.card A)+Fintype.card I-1 := by linarith
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hd.ne', one_mul]
    ring
  rw [he]
  exact sub_le_sub_left h _

#print axioms privacy
#print axioms rejection
end Test

section POVM
variable {R : Type} [Fintype A] [Fintype X] [Fintype B] [Fintype Y] [Fintype R]

/-- Joint congruence by a vertical stack gives the full PSD two-block test. -/
lemma blocks {ρ : Mat A} (h : 0 ≤ ρ) (M N : Matrix X A ℂ) :
    0 ≤ Matrix.fromBlocks (M*ρ*Mᴴ) (M*ρ*Nᴴ) (M*ρ*Nᴴ)ᴴ (N*ρ*Nᴴ) := by
  have hq := (h.posSemidef.mul_mul_conjTranspose_same (Matrix.fromRows M N)).nonneg
  rw [Matrix.fromRows_mul, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromRows_mul_fromCols] at hq
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    h.posSemidef.isHermitian.eq,← Matrix.mul_assoc N ρ Mᴴ]
  exact hq

omit [Fintype B] [Fintype Y] in
/-- Transposition of the first factor moves a coherence to the pair
of opposite measurement outcomes. -/
lemma pt_filter (ρ : Mat (A × X)) (K L : Matrix B A ℂ) (M N : Matrix Y X ℂ) :
    pt ((K ⊗ₖ M)*ρ*(L ⊗ₖ N)ᴴ) =
      (L.map star ⊗ₖ M)*pt ρ*(K.map star ⊗ₖ N)ᴴ := by
  ext ⟨b,y⟩ ⟨c,z⟩
  simp only [pt,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.map_apply,
    Finset.sum_mul,star_mul,star_star]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext x
    rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2
    ext x
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro w _
  ring

lemma ppt_blocks {ρ : Mat (A × X)} (ht : 0 ≤ pt ρ) (K L : Matrix B A ℂ)
    (M N : Matrix Y X ℂ) :
    0 ≤ Matrix.fromBlocks (pt ((L ⊗ₖ M)*ρ*(L ⊗ₖ M)ᴴ))
      (pt ((K ⊗ₖ M)*ρ*(L ⊗ₖ N)ᴴ)) (pt ((K ⊗ₖ M)*ρ*(L ⊗ₖ N)ᴴ))ᴴ
      (pt ((K ⊗ₖ N)*ρ*(K ⊗ₖ N)ᴴ)) := by
  simp only [pt_filter]
  exact blocks ht _ _

def mass (ρ : Mat A) (M : Matrix X A ℂ) := rt (M*ρ*Mᴴ)
def corr (ρ : Mat A) (M N : Matrix X A ℂ) := rt (M*ρ*Nᴴ)

lemma mass_nonneg {ρ : Mat A} (h : 0 ≤ ρ) (M : Matrix X A ℂ) :
    0 ≤ mass ρ M := tr_nonneg ((h.posSemidef.mul_mul_conjTranspose_same M).nonneg)

lemma mass_cycle (ρ : Mat A) (M : Matrix X A ℂ) :
    mass ρ M = rt (ρ*(Mᴴ*M)) := by
  unfold mass rt
  rw [Matrix.trace_mul_cycle,Matrix.trace_mul_comm]

lemma mass_cs [DecidableEq X] {ρ : Mat A} (h : 0 ≤ ρ) (M N : Matrix X A ℂ) :
    |corr ρ M N|^2 ≤ mass ρ M * mass ρ N := by
  have hc := block_cauchy (blocks h M N) (1 : Mat X)
  rw [conjTranspose_one,mul_one,mul_one,mul_one] at hc
  exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans hc

#print axioms ppt_blocks
end POVM

section Split
variable [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

lemma congr_le (M : Matrix B A ℂ) {R S : Mat A} (h : R ≤ S) :
    M*R*Mᴴ ≤ M*S*Mᴴ := by
  have hh := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same M
  rw [Matrix.mul_sub,Matrix.sub_mul] at hh
  exact Matrix.le_iff.mpr hh

omit [Fintype A] [Fintype B] in
lemma tensor_le {R S : Mat A} {T : Mat B} (h : R ≤ S) (ht : 0 ≤ T)
    [Finite A] [Finite B] :
    R ⊗ₖ T ≤ S ⊗ₖ T := by
  have hh := (Matrix.le_iff.mp h).kronecker ht.posSemidef
  have he : (S-R) ⊗ₖ T = S ⊗ₖ T - R ⊗ₖ T := by
    ext ⟨i,j⟩ ⟨a,b⟩
    simp only [Matrix.kronecker_apply,Matrix.sub_apply,sub_mul]
  rw [he] at hh
  exact Matrix.le_iff.mpr hh

/-- Resolvent split. The same contraction supplies a bounded part of K
and the spectral row estimate for the other part. -/
theorem split [DecidableEq A] (K : Matrix B A ℂ) {t : ℝ} (ht : 0 < t) :
    ∃ C : Matrix B A ℂ, Cᴴ*C ≤ 1 ∧ (2*t) • K = C*Kᴴ*K + t^2 • C := by
  let R := Kᴴ*K + t^2 • (1 : Mat A)
  have hr : R.PosDef := by
    unfold R
    rw [add_comm]
    exact (PosDef.one.smul (by positivity : 0 < t^2)).add_posSemidef
      (posSemidef_conjTranspose_mul_self K)
  let H := R⁻¹
  have hH : Hᴴ=H := hr.inv.isHermitian.eq
  have hinv : H * R = 1 :=
    Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hr.isUnit)
  let C := (2*t) • (K*H)
  have hprod : H*(Kᴴ*K)*H = H-t^2 • (H*H) := by
    have hh : H*(Kᴴ*K)+t^2 • H=1 := by
      simpa only [R,Matrix.mul_add, Matrix.mul_smul,Matrix.mul_one] using hinv
    rw [show H*(Kᴴ*K) = 1-t^2 • H from eq_sub_of_add_eq hh]
    rw [Matrix.sub_mul,Matrix.one_mul, Matrix.smul_mul]
  have hsq : 1 - Cᴴ*C = ((2*t^2) • H-1)ᴴ*((2*t^2) • H-1) := by
    unfold C
    rw [conjTranspose_smul,star_trivial,conjTranspose_mul,hH,Matrix.smul_mul,
      Matrix.mul_smul,← Matrix.mul_assoc,Matrix.mul_assoc H Kᴴ K,hprod,
      conjTranspose_sub,conjTranspose_one,conjTranspose_smul,star_trivial,hH]
    simp only [Matrix.sub_mul,Matrix.mul_sub, Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul]
    module
  refine ⟨C, Matrix.le_iff.mpr (hsq.symm ▸ posSemidef_conjTranspose_mul_self _),?_⟩
  have hc : C*R=(2*t) • K := by
    unfold C
    rw [Matrix.smul_mul,Matrix.mul_assoc,hinv,Matrix.mul_one]
  simpa only [R,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,← Matrix.mul_assoc] using hc.symm

variable {J : Type} [Fintype J]

set_option maxHeartbeats 500000 in
/-- Pulling a pair of common decoding isometries back to the label block. -/
theorem pullback [DecidableEq B] [DecidableEq Y] [DecidableEq J]
    (K C : Matrix B A ℂ) [DecidableEq A] (hc : Cᴴ*C ≤ 1)
    (U V : Matrix J (B × Y) ℂ) (hu : Uᴴ*U=1) (hv : Vᴴ*V=1) :
    let W := ((K*Cᴴ) ⊗ₖ (1 : Mat Y))*Uᴴ*V
    W*Wᴴ ≤ (K*Kᴴ) ⊗ₖ (1 : Mat Y) := by
  let D := (K*Cᴴ) ⊗ₖ (1 : Mat Y)
  intro W
  have hV : V*Vᴴ ≤ 1 := by
    have h := contraction_adj Vᴴ (by rw [conjTranspose_conjTranspose,hv])
    rw [conjTranspose_conjTranspose] at h
    exact h
  have h := congr_le (D*Uᴴ) hV
  rw [Matrix.mul_one,conjTranspose_mul D,conjTranspose_conjTranspose,
    Matrix.mul_assoc D Uᴴ (U*Dᴴ),← Matrix.mul_assoc Uᴴ U Dᴴ,hu,Matrix.one_mul] at h
  have hd : D*Dᴴ ≤ (K*Kᴴ) ⊗ₖ (1 : Mat Y) := by
    have hK := congr_le K hc
    rw [Matrix.mul_one] at hK
    unfold D
    rw [Matrix.conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,Matrix.mul_assoc K Cᴴ C]
    exact tensor_le hK (PosSemidef.one.nonneg)
  change D*Uᴴ*V*(D*Uᴴ*V)ᴴ ≤ _
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (D*Uᴴ) V Vᴴ,conjTranspose_mul D,conjTranspose_conjTranspose]
  exact h.trans hd

#print axioms split
#print axioms pullback
end Split

namespace Measurement

variable {J : Type} [Fintype A] [Fintype X] [Fintype B] [Fintype Y] [Fintype J]

/-- Matrices K and M implement the two local outcomes and U is an
isometry into a common output for the mathematical test. -/
def amp (K : Matrix B A ℂ) (M : Matrix Y X ℂ) (U : Matrix J (B × Y) ℂ) :=
  U*(K ⊗ₖ M)
def pr (ρ : Mat (A × X)) (K : Matrix B A ℂ) (M : Matrix Y X ℂ) :=
  mass ρ (K ⊗ₖ M)

lemma pr_nonneg {ρ : Mat (A × X)} (h : 0 ≤ ρ) (K : Matrix B A ℂ) (M : Matrix Y X ℂ) :
    0 ≤ pr ρ K M := mass_nonneg h _

lemma amp_split (ρ : Mat (A × X)) (K C : Matrix B A ℂ)
    (M : Matrix Y X ℂ) (U : Matrix J (B × Y) ℂ) (S : Matrix J (A × X) ℂ)
    (t : ℝ) (hk : (2*t) • K = C*Kᴴ*K + t^2 • C) :
    2*t*corr ρ (amp K M U) S =
    corr ρ (amp (C*Kᴴ*K) M U) S + t^2*corr ρ (amp C M U) S := by
  have he : (2*t) • amp K M U = amp (C*Kᴴ*K) M U + t^2 • amp C M U := by
    unfold amp
    rw [← Matrix.mul_smul,← Matrix.smul_kronecker,hk,Matrix.add_kronecker,
      Matrix.mul_add, Matrix.smul_kronecker, Matrix.mul_smul]
  have h := congrArg (fun T => corr ρ T S) he
  simpa only [corr,rt,Matrix.smul_mul,Matrix.add_mul,Matrix.trace_add,Matrix.trace_smul,
    Complex.add_re,Complex.real_smul,Complex.re_ofReal_mul] using h

lemma amp_pair [DecidableEq Y] (ρ : Mat (A × X))
    (K L C : Matrix B A ℂ) (M N : Matrix Y X ℂ) (U V : Matrix J (B × Y) ℂ) :
    corr ρ (amp (C*Kᴴ*K) M U) (amp L N V) =
    rt (((K ⊗ₖ M)*ρ*(L ⊗ₖ N)ᴴ)*(((K*Cᴴ) ⊗ₖ (1 : Mat Y))*Uᴴ*V)ᴴ) := by
  have he : ((C*Kᴴ*K) ⊗ₖ M) = ((C*Kᴴ) ⊗ₖ (1:Mat Y))*(K ⊗ₖ M) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  unfold corr rt amp
  rw [he,conjTranspose_mul V,conjTranspose_mul _ V,conjTranspose_mul _ Uᴴ,
    conjTranspose_kronecker (K*Cᴴ),conjTranspose_one,conjTranspose_mul K Cᴴ,
    conjTranspose_conjTranspose,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm U, Matrix.mul_assoc,Matrix.trace_mul_comm ((C*Kᴴ) ⊗ₖ (1:Mat Y))]
  simp only [Matrix.mul_assoc]

lemma pr_cycle (ρ : Mat (A × X)) (K : Matrix B A ℂ) (M : Matrix Y X ℂ) :
    pr ρ K M = rt (ρ*((Kᴴ*K) ⊗ₖ (Mᴴ*M))) := by
  rw [pr,mass_cycle,conjTranspose_kronecker,← Matrix.mul_kronecker_mul]

variable [DecidableEq A] [DecidableEq X] [DecidableEq B] [DecidableEq Y]
    [DecidableEq J]

omit [DecidableEq J] in
lemma mass_smaller {ρ : Mat (A × X)} (hp : 0 ≤ ρ) (C : Matrix B A ℂ)
    (M : Matrix Y X ℂ) (U : Matrix J (B × Y) ℂ)
    (hu : Uᴴ*U=1) (hc : Cᴴ*C ≤ 1) :
    mass ρ (amp C M U) ≤ pr ρ (1 : Mat A) M := by
  rw [amp,mass_cycle,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,
    Matrix.one_mul,conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    pr_cycle,conjTranspose_one,Matrix.one_mul]
  exact tr_mono hp (tensor_le hc (posSemidef_conjTranspose_mul_self M).nonneg)

omit [DecidableEq X] in
lemma amp_ppt {ρ : Mat (A × X)} (hp : 0 ≤ ρ) (ht : 0 ≤ pt ρ)
    (K L C : Matrix B A ℂ) (M N : Matrix Y X ℂ) (U V : Matrix J (B × Y) ℂ)
    (hu : Uᴴ*U=1) (hv : Vᴴ*V=1) (hc : Cᴴ*C ≤ 1) :
    |corr ρ (amp (C*Kᴴ*K) M U) (amp L N V)| ≤
        Real.sqrt (rt (K*Kᴴ)) * Real.sqrt (pr ρ L M * pr ρ K N) := by
  rw [amp_pair]
  have hP := (hp.posSemidef.mul_mul_conjTranspose_same (L ⊗ₖ M)).nonneg
  have hT := (posSemidef_self_mul_conjTranspose K).isHermitian
  have h := operator_trace hP (ppt_blocks ht K L M N) hT (pullback K C hc U V hu hv)
  have he := tr_nonneg (posSemidef_self_mul_conjTranspose K).nonneg
  rw [← Real.sqrt_mul he, Real.le_sqrt (abs_nonneg _) (mul_nonneg he
    (mul_nonneg (pr_nonneg hp L M) (pr_nonneg hp K N)))]
  unfold rt pr mass
  rw [← mul_assoc]
  exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans h

end Measurement

namespace Measurement

lemma from_parabola {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → 2*t*d ≤ a+t^2*b) : d ≤ Real.sqrt (a*b) := by
  by_cases hd : d ≤ 0
  · exact hd.trans (by positivity)
  have hd' := lt_of_not_ge hd
  rcases hb.eq_or_lt with h0|hb'
  · subst b
    have hh := h ((a+1)/d) (by positivity)
    rw [mul_assoc,div_mul_cancel₀ _ hd'.ne'] at hh
    linarith
  · have hh := h (d/b) (by positivity)
    field_simp at hh
    apply Real.le_sqrt_of_sq_le
    linarith only [hh]

variable {J : Type} [Fintype I] [Fintype A] [Fintype X] [Fintype B] [Fintype Y] [Fintype J]

def crossMass (ρ : Mat (A × X)) (K : I → Matrix B A ℂ) (M : I → Matrix Y X ℂ)
    (i : I) := ∑ j, Real.sqrt (pr ρ (K j) (M i) * pr ρ (K i) (M j))

def joint (K : I → Matrix B A ℂ) (M : I → Matrix Y X ℂ) (U : I → Matrix J (B × Y) ℂ) :=
  ∑ j, amp (K j) (M j) (U j)

lemma crossMass_nonneg (ρ : Mat (A × X)) (K : I → Matrix B A ℂ)
    (M : I → Matrix Y X ℂ) (i : I) : 0 ≤ crossMass ρ K M i :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma corr_joint (ρ : Mat (A × X)) (K : I → Matrix B A ℂ)
    (M : I → Matrix Y X ℂ) (U : I → Matrix J (B × Y) ℂ)
    (S : Matrix J (A × X) ℂ) :
    corr ρ S (joint K M U) = ∑ j, corr ρ S (amp (K j) (M j) (U j)) := by
  simp only [corr,rt,joint,Matrix.conjTranspose_sum,Matrix.mul_sum,Matrix.trace_sum,
    Complex.re_sum]

lemma total_corr (ρ : Mat (A × X)) (K : I → Matrix B A ℂ)
    (M : I → Matrix Y X ℂ) (U : I → Matrix J (B × Y) ℂ) :
    (∑ i, corr ρ (amp (K i) (M i) (U i)) (joint K M U)) =
      mass ρ (joint K M U) := by
  simp only [corr,rt,mass,joint,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]

variable [DecidableEq A] [DecidableEq X] [DecidableEq B] [DecidableEq Y]
    [DecidableEq J]

/-- Row estimate for actual filters. There is no assumption that the
isometries U maximize any objective. -/
theorem one_row {ρ : Mat (A × X)} (hp : 0 ≤ ρ) (ht : 0 ≤ pt ρ)
    (K : I → Matrix B A ℂ) (M : I → Matrix Y X ℂ) (U : I → Matrix J (B × Y) ℂ)
    (hu : ∀ i, (U i)ᴴ*U i=1) (i : I) :
    let S := joint K M U
    corr ρ (amp (K i) (M i) (U i)) S ≤
        Real.sqrt ((Real.sqrt (rt (K i*(K i)ᴴ))*crossMass ρ K M i) *
          Real.sqrt (pr ρ (1 : Mat A) (M i)*mass ρ S)) := by
  intro S
  apply from_parabola (mul_nonneg (Real.sqrt_nonneg _) (crossMass_nonneg _ _ _ _))
    (Real.sqrt_nonneg _)
  intro t h
  obtain ⟨C,hc,hk⟩ := Third.split (K i) h
  rw [amp_split ρ _ C _ _ _ t hk]
  apply add_le_add
  · unfold S
    rw [corr_joint,crossMass,Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => (le_abs_self _).trans
      (amp_ppt hp ht (K i) (K j) C (M i) (M j) (U i) (U j) (hu i) (hu j) hc))
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (le_abs_self _).trans
    apply Real.le_sqrt_of_sq_le
    exact (mass_cs hp _ _).trans
      (mul_le_mul_of_nonneg_right (mass_smaller hp C (M i) (U i) (hu i) hc)
        (mass_nonneg hp S))

#print axioms one_row
end Measurement

namespace Measurement

/-- Scalar interpolation after the row estimate. -/
lemma cubic [Fintype I] {m b c f : I → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hm : ∀ i, 0 ≤ m i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (hct : (∑ i, c i) ≤ 1) (hft : (∑ i, f i)=z)
    (hr : ∀ i, f i ≤ Real.sqrt ((Real.sqrt (m i) * c i) * Real.sqrt (b i*z))) :
    z^3 ≤ (∑ i, m i) * (∑ i, b i) := by
  let d (i : I) := Real.sqrt z * (Real.sqrt (m i) * Real.sqrt (b i))
  have hd (i : I) : 0 ≤ d i := by unfold d; positivity
  have he (i : I) : f i ≤ Real.sqrt (c i) * Real.sqrt (d i) := by
    apply (hr i).trans
    rw [← Real.sqrt_mul (hc i)]
    unfold d
    rw [Real.sqrt_mul (hb i)]
    exact le_of_eq (congrArg Real.sqrt (by ring))
  have ha := (Finset.sum_le_sum (s:=univ) (fun i _ => he i)).trans
    (Real.sum_sqrt_mul_sqrt_le univ hc hd)
  rw [hft] at ha
  have ha' : z ≤ Real.sqrt (∑ i, d i) := by
    have hu := Real.sqrt_le_sqrt hct
    rw [Real.sqrt_one] at hu
    exact ha.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hu)
  have hu := pow_le_pow_left₀ hz ha' 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => hd i)] at hu
  have hv := Real.sum_sqrt_mul_sqrt_le univ hm hb
  unfold d at hu
  rw [← Finset.mul_sum] at hu
  have hh := pow_le_pow_left₀ (sq_nonneg z)
    (hu.trans (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg z))) 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hz,Real.sq_sqrt (Finset.sum_nonneg fun i _ => hm i),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => hb i)] at hh
  rcases hz.eq_or_lt with h|h
  · rw [← h, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => hm i) (Finset.sum_nonneg fun i _ => hb i)
  · apply le_of_mul_le_mul_left _ h
    linarith only [hh]

variable {J : Type} [Fintype I] [Fintype A] [Fintype X] [Fintype B] [Fintype Y] [Fintype J]

omit [Fintype A] [Fintype X] in
lemma tensor_sum (F : I → Mat A) (M : Mat X) :
    (∑ i, F i) ⊗ₖ M = ∑ i, F i ⊗ₖ M := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul]

omit [Fintype A] [Fintype X] in
lemma sum_tensor (F : I → Mat X) (M : Mat A) :
    M ⊗ₖ (∑ i, F i) = ∑ i, M ⊗ₖ F i := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.mul_sum]

variable [DecidableEq A] [DecidableEq X]

omit [DecidableEq X] in
lemma row_sum (ρ : Mat (A × X)) (K : I → Matrix B A ℂ) (M : Matrix Y X ℂ)
    (hk : ∑ i, (K i)ᴴ*K i = 1) : (∑ i, pr ρ (K i) M) = pr ρ (1:Mat A) M := by
  simp only [pr_cycle,conjTranspose_one,Matrix.one_mul]
  conv_rhs => rw [← hk,tensor_sum]
  simp only [rt, Matrix.mul_sum, Matrix.trace_sum,Complex.re_sum]

lemma col_sum (ρ : Mat (A × X)) (M : I → Matrix Y X ℂ)
    (hm : ∑ i, (M i)ᴴ*M i = 1) : (∑ i, pr ρ (1:Mat A) (M i)) = rt ρ := by
  have ht := sum_tensor (fun i => (M i)ᴴ*M i) (1 : Mat A)
  rw [hm,Matrix.one_kronecker_one] at ht
  simp only [pr_cycle,conjTranspose_one,Matrix.one_mul]
  conv_rhs => rw [← Matrix.mul_one ρ,ht]
  simp only [rt,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]

lemma cross_total {ρ : Mat (A × X)} (hp : 0 ≤ ρ)
    (K : I → Matrix B A ℂ) (M : I → Matrix Y X ℂ)
    (hk : ∑ i, (K i)ᴴ*K i = 1) (hm : ∑ i, (M i)ᴴ*M i = 1) :
    (∑ i, crossMass ρ K M i) ≤ rt ρ := by
  have h (i j : I) : Real.sqrt (pr ρ (K j) (M i)*pr ρ (K i) (M j)) ≤
      (pr ρ (K j) (M i)+pr ρ (K i) (M j))/2 := by
    have ha := pr_nonneg hp (K j) (M i)
    have hb := pr_nonneg hp (K i) (M j)
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [sq_nonneg (pr ρ (K j) (M i)-pr ρ (K i) (M j))]⟩
  have h1 : (∑ i, ∑ j, pr ρ (K j) (M i)) = rt ρ := by
    simp_rw [fun i => row_sum ρ K (M i) hk]
    exact col_sum ρ M hm
  have h2 : (∑ i, ∑ j, pr ρ (K i) (M j)) = rt ρ := by rw [Finset.sum_comm,h1]
  have hh := Finset.sum_le_sum (s:=univ) fun i _ =>
    Finset.sum_le_sum (s:=univ) fun j _ => h i j
  simp only [← Finset.sum_div,Finset.sum_add_distrib,h1,h2] at hh
  unfold crossMass
  linarith only [hh]

omit [DecidableEq X] in
lemma trace_total (K : I → Matrix B A ℂ) (hk : ∑ i, (K i)ᴴ*K i = 1) :
    (∑ i, rt (K i*(K i)ᴴ)) = (Fintype.card A:ℝ) := by
  have ht := congrArg rt hk
  simp [rt,Matrix.trace_sum,Complex.re_sum] at ht
  simp only [rt,fun i => Matrix.trace_mul_comm (K i) (K i)ᴴ]
  exact ht

variable [DecidableEq B] [DecidableEq Y] [DecidableEq J]

lemma unnormalized {ρ : Mat (A × X)} (hp : 0 ≤ ρ) (ht : 0 ≤ pt ρ)
    (K : I → Matrix B A ℂ) (M : I → Matrix Y X ℂ) (U : I → Matrix J (B × Y) ℂ)
    (hu : ∀ i, (U i)ᴴ*U i=1) (hc : (∑ i, crossMass ρ K M i) ≤ 1) :
    (mass ρ (joint K M U))^3 ≤ (∑ i, rt (K i*(K i)ᴴ)) *
      (∑ i, pr ρ (1:Mat A) (M i)) :=
  cubic (mass_nonneg hp _) (fun i => tr_nonneg
      (posSemidef_self_mul_conjTranspose (K i)).nonneg)
    (fun i => pr_nonneg hp (1:Mat A) (M i)) (crossMass_nonneg ρ K M)
    hc (total_corr ρ K M U) (one_row hp ht K M U hu)

/-- Arbitrary finite local measurements, with general rectangular Kraus
matrices and general isometries to one common comparison space. The mass
is the squared norm before dividing by the alphabet size. -/
theorem one_third {ρ : Mat (A × X)} (hp : 0 ≤ ρ) (ht : 0 ≤ pt ρ) (hn : rt ρ=1)
    (K : I → Matrix B A ℂ) (M : I → Matrix Y X ℂ) (U : I → Matrix J (B × Y) ℂ)
    (hk : ∑ i, (K i)ᴴ*K i = 1) (hm : ∑ i, (M i)ᴴ*M i = 1)
    (hu : ∀ i, (U i)ᴴ*U i=1) :
    (mass ρ (joint K M U))^3 ≤ (Fintype.card A:ℝ) := by
  have h := unnormalized hp ht K M U hu ((cross_total hp K M hk hm).trans_eq hn)
  rwa [trace_total K hk,col_sum ρ M hm,hn,mul_one] at h

#print axioms one_third

end Measurement
namespace Measurement
variable {J : Type} [Fintype I] [Fintype A] [Fintype X] [Fintype B] [Fintype Y] [Fintype J]

lemma post (ρ : Mat A) (Z : Mat A) (W : Matrix B A ℂ) :
    mass (Z*ρ*Zᴴ) W = mass ρ (W*Z) := by
  simp only [mass,conjTranspose_mul,Matrix.mul_assoc]

variable [DecidableEq A] [DecidableEq X]

lemma recover_pr (ρ : Mat (A × X)) (D E : Mat A) (h : D*E=1)
    (K : Matrix B A ℂ) (M : Matrix Y X ℂ) :
    let Z := E ⊗ₖ (1:Mat X)
    pr (Z*ρ*Zᴴ) (K*D) M = pr ρ K M := by
  intro Z
  unfold pr Z
  rw [post,← Matrix.mul_kronecker_mul,Matrix.mul_assoc,h,Matrix.mul_one,Matrix.mul_one]

lemma recover_joint (ρ : Mat (A × X)) (D E : Mat A) (h : D*E=1)
    (K : I → Matrix B A ℂ) (M : I → Matrix Y X ℂ) (U : I → Matrix J (B × Y) ℂ) :
    let Z := E ⊗ₖ (1:Mat X)
    mass (Z*ρ*Zᴴ) (joint (fun i => K i * D) M U) = mass ρ (joint K M U) := by
  intro Z
  rw [post]
  congr 1
  unfold joint
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold amp Z
  rw [Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_assoc,h,
    Matrix.mul_one,Matrix.mul_one]

lemma positive_split {T : Mat A} (ht : T.PosDef) :
    ∃ D E : Mat A, D*E=1 ∧ Dᴴ*D=T ∧ Eᴴ*E=T⁻¹ := by
  let D := CFC.sqrt T
  have hd : Dᴴ=D := (CFC.sqrt_nonneg T).posSemidef.isHermitian.eq
  have hsq : D*D=T := CFC.sqrt_mul_sqrt_self T ht.posSemidef.nonneg
  have hi : T*T⁻¹=1 := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp ht.isUnit)
  refine ⟨D,D*T⁻¹,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc,hsq,hi]
  · rw [hd,hsq]
  · rw [conjTranspose_mul,hd,ht.inv.isHermitian.eq,Matrix.mul_assoc,
      ← Matrix.mul_assoc D D T⁻¹,hsq,hi,Matrix.mul_one]

omit [DecidableEq X] in
lemma total_scaled (K : I → Matrix B A ℂ) (hk : ∑ i, (K i)ᴴ*K i = 1) (D : Mat A) :
    (∑ i, rt (K i*D*(K i*D)ᴴ)) = rt (Dᴴ*D) := by
  have hx (i : I) : rt (K i*D*(K i*D)ᴴ) = rt (Dᴴ*((K i)ᴴ*K i)*D) := by
    unfold rt
    rw [Matrix.trace_mul_comm,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp_rw [hx]
  have h := congrArg (fun T => rt (Dᴴ*T*D)) hk
  simpa only [Matrix.mul_sum,Matrix.sum_mul,rt,Matrix.trace_sum,Complex.re_sum,Matrix.mul_one]
    using h

variable [DecidableEq B] [DecidableEq Y] [DecidableEq J]

/-- The variational strengthening, valid for every positive definite
weight T on Alice's actual input space. -/
theorem variational {ρ : Mat (A × X)} (hp : 0 ≤ ρ) (ht : 0 ≤ pt ρ) (hn : rt ρ=1)
    (K : I → Matrix B A ℂ) (M : I → Matrix Y X ℂ) (U : I → Matrix J (B × Y) ℂ)
    (hk : ∑ i, (K i)ᴴ*K i = 1) (hm : ∑ i, (M i)ᴴ*M i = 1)
    (hu : ∀ i, (U i)ᴴ*U i=1) (T : Mat A) (hT : T.PosDef) :
    (mass ρ (joint K M U))^3 ≤ rt T * rt (ρ*(T⁻¹ ⊗ₖ (1 : Mat X))) := by
  obtain ⟨D,E,hi,hd,he⟩ := positive_split hT
  let Z := E ⊗ₖ (1:Mat X)
  let τ := Z*ρ*Zᴴ
  let K' (i : I) := K i*D
  have hτ : 0 ≤ τ := (hp.posSemidef.mul_mul_conjTranspose_same Z).nonneg
  have htτ : 0 ≤ pt τ := by
    unfold τ Z
    rw [pt_filter]
    exact (ht.posSemidef.mul_mul_conjTranspose_same _).nonneg
  have hc : (∑ i, crossMass τ K' M i) ≤ 1 := by
    have hg (i j : I) : pr τ (K' i) (M j) = pr ρ (K i) (M j) :=
      recover_pr ρ D E hi (K i) (M j)
    simp only [crossMass,hg]
    exact (cross_total hp K M hk hm).trans_eq hn
  have ha := unnormalized hτ htτ K' M U hu hc
  have h1 : mass τ (joint K' M U) = mass ρ (joint K M U) :=
    recover_joint ρ D E hi K M U
  have h2 : (∑ i, rt (K' i*(K' i)ᴴ)) = rt T := by rw [← hd]; exact total_scaled K hk D
  have h3 : rt τ = rt (ρ*(T⁻¹ ⊗ₖ (1 : Mat X))) := by
    change mass ρ Z = _
    rw [mass_cycle]
    unfold Z
    rw [conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,he,Matrix.one_mul]
  rwa [h1,h2,col_sum τ M hm,h3] at ha

#print axioms variational
end Measurement
end Third

end Extensions
