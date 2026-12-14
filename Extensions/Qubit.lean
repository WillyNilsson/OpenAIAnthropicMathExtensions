import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! Two terminal qubits. Rows store the amplitudes 00, 01, 10, 11.
Spin vectors are unnormalized. Their lengths give the eigenvalue
gaps of the two reduced matrices. -/
namespace Extensions.Qubit
open Finset ComplexConjugate Module
noncomputable section

abbrev Row := Fin 4 → ℂ
abbrev Spin := EuclideanSpace ℝ (Fin 3)

def sw (x : Row) : Row := ![x 0,x 2,x 1,x 3]

def spin (x : Row) : Spin :=
  let c := conj (x 0) * x 2 + conj (x 1) * x 3
  !₂[Complex.normSq (x 0) + Complex.normSq (x 1) -
      (Complex.normSq (x 2) + Complex.normSq (x 3)), 2*c.re, 2*c.im]

def mass (x : Row) : ℝ := ∑ i, Complex.normSq (x i)

theorem spin_sq (x : Row) :
    ‖spin x‖^2 = mass x ^ 2 - 4 * Complex.normSq (x 0 * x 3 - x 1 * x 2) := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, mass, spin,
    Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  ring

theorem lengths (x : Row) : ‖spin (sw x)‖ = ‖spin x‖ := by
  have e : mass (sw x) = mass x := by
    simp [sw,mass,Fin.sum_univ_succ]
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [spin_sq,spin_sq,e]
  simp [sw,mul_comm]

@[simp] theorem sw_sw (x : Row) : sw (sw x) = x := by
  funext i
  fin_cases i <;> rfl

theorem magic_zero {x : Row} (a : x 0 = conj (x 3)) (b : x 1 = -conj (x 2)) :
    spin x = 0 := by
  ext i
  fin_cases i <;> simp [spin,a,b,mul_comm,add_comm]

def mix (u v : ℂ) (x y : Row) : Row := fun i => u * x i + v * y i

theorem sw_mix (u v : ℂ) (x y : Row) :
    sw (mix u v x y) = mix u v (sw x) (sw y) := by
  funext i
  fin_cases i <;> rfl

def deltaR (x y : Row) : Spin := spin (x+y) - spin x - spin y
def deltaI (x y : Row) : Spin := spin (x+Complex.I • y) - spin x - spin y

set_option maxHeartbeats 1300000 in
theorem polarized (u v : ℂ) (x y : Row) :
    spin (mix u v x y) = Complex.normSq u • spin x + Complex.normSq v • spin y +
      (conj u * v).re • deltaR x y + (conj u * v).im • deltaI x y := by
  ext i
  fin_cases i <;> simp [deltaR,deltaI,mix,spin,Complex.normSq_apply] <;> ring

def mate (u v : ℂ) (x y : Row) : Row := mix (-conj v) (conj u) x y

theorem spin_pair {u v : ℂ} (h : Complex.normSq u + Complex.normSq v = 1) (x y : Row) :
    spin (mix u v x y) + spin (mate u v x y) = spin x + spin y := by
  unfold mate
  rw [polarized,polarized]
  have e : conj (-conj v) * conj u = -(conj u*v) := by simp [mul_comm]
  rw [e,Complex.neg_re,Complex.neg_im,Complex.normSq_neg,Complex.normSq_conj,
    Complex.normSq_conj,show Complex.normSq v = 1-Complex.normSq u by linarith]
  module

/-- Some direction on the two-outcome measurement sphere sends the
linear part of the Bloch map into a prescribed nonzero line. -/
theorem line_direction (p q r a : Spin) (ha : a ≠ 0) :
    ∃ x y z c : ℝ, x^2+y^2+z^2=1 ∧ x • p + y • q + z • r = c • a := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] Spin :=
    { toFun := fun v => v 0 • p + v 1 • q + v 2 • r - v 3 • a
      map_add' := by intro x y; simp only [Pi.add_apply,add_smul]; abel
      map_smul' := by intro u x; simp [Pi.smul_apply,smul_add,smul_sub,smul_smul] }
  have h : finrank ℝ Spin < finrank ℝ (Fin 4 → ℝ) := by
    simp [Spin]
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=L) h)
  have he : v 0 • p + v 1 • q + v 2 • r = v 3 • a :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
  let d := v 0^2+v 1^2+v 2^2
  have hd : 0 < d := by
    by_contra! h0
    unfold d at h0
    have e0 : v 0 = 0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)]
    have e1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 2)]
    have e2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
    rw [e0,e1,e2,zero_smul,zero_smul,zero_smul,add_zero,add_zero] at he
    have e3 := (smul_eq_zero.mp he.symm).resolve_right ha
    apply nv
    funext j
    fin_cases j <;> first | exact e0 | exact e1 | exact e2 | exact e3
  refine ⟨v 0 / √d,v 1 / √d,v 2 / √d,v 3 / √d,?_,?_⟩
  · rw [div_pow,div_pow,div_pow,← add_div,← add_div,Real.sq_sqrt hd.le]
    exact div_self hd.ne'
  · simpa only [smul_add,smul_smul,div_eq_inv_mul] using
      congrArg (fun w : Spin => (√d)⁻¹ • w) he

theorem sphere_lift (x y z : ℝ) (h : x^2+y^2+z^2=1) :
    ∃ u v : ℂ, Complex.normSq u+Complex.normSq v=1 ∧
      Complex.normSq u-Complex.normSq v=x ∧ 2*(conj u*v).re=y ∧ 2*(conj u*v).im=z := by
  by_cases e : x = -1
  · have hy : y = 0 := by nlinarith [sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg y]
    exact ⟨0,1,by simp [e,hy,hz]⟩
  have hx : 0 < (1+x)/2 := by
    have : -1 ≤ x := by nlinarith [sq_nonneg y,sq_nonneg z]
    have : -1 < x := lt_of_le_of_ne this (Ne.symm e)
    linarith
  let a := √((1+x)/2)
  have ha : 0 < a := Real.sqrt_pos.mpr hx
  have ea : a^2 = (1+x)/2 := Real.sq_sqrt hx.le
  let v : ℂ := ⟨y/(2*a),z/(2*a)⟩
  have ev : Complex.normSq v = (1-x)/2 := by
    simp only [Complex.normSq_apply,v]
    field_simp
    nlinarith [congrArg (fun t : ℝ => t * (1-x)) ea]
  refine ⟨a,v,?_,?_,?_,?_⟩
  · rw [ev, Complex.normSq_ofReal]; nlinarith
  · rw [ev, Complex.normSq_ofReal]; nlinarith
  · simp [v]; field_simp
  · simp [v]; field_simp

end
end Extensions.Qubit
