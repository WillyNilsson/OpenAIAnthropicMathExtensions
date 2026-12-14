import Extensions.Qubit
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Data.Matrix.Reflection

/-! A projective two-outcome solution. We use a real determinant
for tied marginal gaps and a Bloch-sphere direction otherwise. -/
namespace Extensions.Qubit
open Finset ComplexConjugate Module
noncomputable section

/-- Four real equations cut out the real subspace of scalar multiples
of special unitary matrices, including zero. -/
def defect (x : Row) : Fin 4 → ℝ :=
  ![(x 0-conj (x 3)).re,(x 0-conj (x 3)).im,
    (x 1+conj (x 2)).re,(x 1+conj (x 2)).im]

def testMatrix (x y : Row) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (fun i j => ![defect x i,defect (Complex.I • x) i,
    defect y i,defect (Complex.I • y) i] j)

theorem test_apply (x y : Row) (v : Fin 4 → ℝ) :
    (testMatrix x y).mulVec v = defect (mix ⟨v 0,v 1⟩ ⟨v 2,v 3⟩ x y) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
    testMatrix,defect,mix] <;> ring

theorem det_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
    M 0 0 * (M 1 1*M 2 2*M 3 3-M 1 1*M 2 3*M 3 2-M 1 2*M 2 1*M 3 3+
      M 1 2*M 2 3*M 3 1+M 1 3*M 2 1*M 3 2-M 1 3*M 2 2*M 3 1)
    - M 0 1 * (M 1 0*M 2 2*M 3 3-M 1 0*M 2 3*M 3 2-M 1 2*M 2 0*M 3 3+
      M 1 2*M 2 3*M 3 0+M 1 3*M 2 0*M 3 2-M 1 3*M 2 2*M 3 0)
    + M 0 2 * (M 1 0*M 2 1*M 3 3-M 1 0*M 2 3*M 3 1-M 1 1*M 2 0*M 3 3+
      M 1 1*M 2 3*M 3 0+M 1 3*M 2 0*M 3 1-M 1 3*M 2 1*M 3 0)
    - M 0 3 * (M 1 0*M 2 1*M 3 2-M 1 0*M 2 2*M 3 1-M 1 1*M 2 0*M 3 2+
      M 1 1*M 2 2*M 3 0+M 1 2*M 2 0*M 3 1-M 1 2*M 2 1*M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.val_succ,Fin.val_zero]
  norm_num [Fin.succAbove, Fin.castSucc, Fin.succ,Fin.lt_def]
  ring!

set_option maxHeartbeats 3200000 in
theorem test_det (x y : Row) :
    4*(testMatrix x y).det =
      ‖spin x + spin y‖^2 - ‖spin (sw x)+spin (sw y)‖^2 := by
  rw [det_four]
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,
    testMatrix,defect,spin,sw,Complex.normSq_apply]
  ring

theorem line_mix (x y : Row) (a : spin x+spin y ≠ 0) :
    ∃ (u v : ℂ) (c : ℝ), Complex.normSq u+Complex.normSq v=1 ∧
      spin (mix u v x y) = c • (spin x+spin y) := by
  obtain ⟨i,j,k,r,w,e⟩ := line_direction (spin x-spin y) (deltaR x y) (deltaI x y)
      (spin x+spin y) a
  obtain ⟨u,v,h,hi,hj,hk⟩ := sphere_lift i j k w
  refine ⟨u,v,(1+r)/2,h,?_⟩
  rw [← hi,← hj,← hk] at e
  have hh : Complex.normSq u = 1-Complex.normSq v := by linarith
  rw [hh] at e
  rw [polarized,hh]
  calc
    _ = (1/2:ℝ) • (spin x + spin y) + (1/2:ℝ) •
        (((1-Complex.normSq v)-Complex.normSq v) • (spin x-spin y) +
          (2*(conj u*v).re) • deltaR x y + (2*(conj u*v).im) • deltaI x y) := by module
    _ = _ := by rw [e]; module

theorem collinear_cost (m n a b : Spin) (c : ℝ)
    (e : m = c • a) (f : m+n=a)
    (lo : ‖m‖-‖n‖ ≤ ‖b‖) (hi : ‖n‖-‖m‖ ≤ ‖b‖)
    (strict : ‖b‖ < ‖a‖) : ‖m‖+‖n‖=‖a‖ := by
  have en : n = (1-c) • a := by rw [sub_smul,one_smul,← e]; exact eq_sub_of_add_eq' f
  have em : ‖m‖=|c| * ‖a‖ := by rw [e,norm_smul,Real.norm_eq_abs]
  have enn : ‖n‖=|1-c| * ‖a‖ := by rw [en,norm_smul,Real.norm_eq_abs]
  rw [em,enn] at lo hi ⊢
  by_cases hc : c < 0
  · rw [abs_of_neg hc,abs_of_pos (by linarith : 0 < 1-c)] at hi
    linarith
  by_cases hc' : c > 1
  · rw [abs_of_pos (by linarith : 0 < c),abs_of_neg (by linarith : 1-c < 0)] at lo
    linarith
  rw [abs_of_nonneg (by linarith : 0 ≤ c),abs_of_nonneg (by linarith : 0 ≤ 1-c)]
  ring

theorem strict_pair (x y : Row) (strict : ‖spin (sw x)+spin (sw y)‖ < ‖spin x+spin y‖) :
    ∃ u v : ℂ, Complex.normSq u+Complex.normSq v=1 ∧
      ‖spin (mix u v x y)‖ + ‖spin (mate u v x y)‖ = ‖spin x+spin y‖ := by
  have ha := norm_pos_iff.mp ((norm_nonneg _).trans_lt strict)
  obtain ⟨u,v,c,h,eq⟩ := line_mix x y ha
  have hb : spin (sw (mix u v x y))+spin (sw (mate u v x y))=spin (sw x)+spin (sw y) := by
    unfold mate
    rw [sw_mix,sw_mix]
    exact spin_pair h _ _
  refine ⟨u,v,h,collinear_cost _ _ _ _ c eq (spin_pair h _ _) ?_ ?_ strict⟩
  · rw [← hb,← lengths (mix u v x y),← lengths (mate u v x y)]
    simpa using norm_sub_norm_le (spin (sw (mix u v x y))) (-spin (sw (mate u v x y)))
  · rw [← hb,← lengths (mix u v x y),← lengths (mate u v x y)]
    simpa [add_comm] using norm_sub_norm_le (spin (sw (mate u v x y))) (-spin (sw (mix u v x y)))

theorem defect_zero {x : Row} (h : defect x = 0) : spin x = 0 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  simp [defect] at e0 e1 e2 e3
  apply magic_zero <;> apply Complex.ext <;> simp <;> linarith

theorem magic_scale (x : Row) (d : ℝ) :
    defect ((d : ℂ) • x) = d • defect x := by
  ext i
  fin_cases i <;> simp [defect] <;> ring

theorem tied_pair (x y : Row) (tie : ‖spin x+spin y‖=‖spin (sw x)+spin (sw y)‖) :
    ∃ u v : ℂ, Complex.normSq u+Complex.normSq v=1 ∧ spin (mix u v x y) = 0 := by
  have hd := test_det x y
  rw [tie,sub_self] at hd
  have ez : (testMatrix x y).det = 0 := by linarith
  obtain ⟨w,hw,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ez
  rw [test_apply] at e
  let u : ℂ := ⟨w 0,w 1⟩
  let v : ℂ := ⟨w 2,w 3⟩
  let t := Complex.normSq u + Complex.normSq v
  have ht : 0 < t := by
    by_contra! h
    have hu : u=0 := Complex.normSq_eq_zero.mp
      (by unfold t at h; linarith [Complex.normSq_nonneg u,Complex.normSq_nonneg v])
    have hv : v=0 := Complex.normSq_eq_zero.mp
      (by unfold t at h; linarith [Complex.normSq_nonneg u,Complex.normSq_nonneg v])
    apply hw
    funext j
    fin_cases j
    · exact congrArg Complex.re hu
    · exact congrArg Complex.im hu
    · exact congrArg Complex.re hv
    · exact congrArg Complex.im hv
  let d : ℝ := (√t)⁻¹
  refine ⟨(d:ℂ)*u,(d:ℂ)*v,?_,?_⟩
  · rw [map_mul,map_mul,← mul_add,Complex.normSq_ofReal]
    change d*d*t=1
    unfold d
    rw [← mul_inv,← sq,Real.sq_sqrt ht.le,inv_mul_cancel₀ ht.ne']
  · apply defect_zero
    have g : mix ((d:ℂ)*u) ((d:ℂ)*v) x y = (d:ℂ) • mix u v x y := by
      ext1 i
      simp only [mix,Pi.smul_apply,smul_eq_mul]
      ring
    rw [g,magic_scale,show defect (mix u v x y) = 0 from e,smul_zero]

/-- Every pair of coefficient matrices admits a unitary mixing whose
summed gap attains the larger of the two marginal gaps. -/
theorem optimal_pair (x y : Row) :
    ∃ u v : ℂ, Complex.normSq u+Complex.normSq v=1 ∧
      ‖spin (mix u v x y)‖ + ‖spin (mate u v x y)‖ =
        max ‖spin x+spin y‖ ‖spin (sw x)+spin (sw y)‖ := by
  rcases lt_trichotomy ‖spin x+spin y‖ ‖spin (sw x)+spin (sw y)‖ with h|h|h
  · obtain ⟨u,v,hu,e⟩ := strict_pair (sw x) (sw y) (by simpa using h)
    refine ⟨u,v,hu,?_⟩
    rw [max_eq_right h.le,← lengths (mix u v x y),← lengths (mate u v x y)]
    unfold mate
    rw [sw_mix,sw_mix]
    exact e
  · obtain ⟨u,v,hu,e⟩ := tied_pair x y h
    have hg := spin_pair hu x y
    rw [e,zero_add] at hg
    exact ⟨u,v,hu,by rw [max_eq_left h.ge,e,hg,norm_zero,zero_add]⟩
  · rw [max_eq_left h.le]
    exact strict_pair x y h

end
end Extensions.Qubit
