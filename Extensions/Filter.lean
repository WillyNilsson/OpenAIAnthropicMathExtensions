import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite inequalities for the unrestricted two-cut converse. The
operator estimates, phase expansion and the construction of the
coefficient tensors are in the manuscript. -/
namespace Extensions.Filter
open Finset Real
noncomputable section

variable {I : Type*} [Fintype I]

private theorem weighted (p a b : I → ℝ) (pn : ∀ i, 0 ≤ p i) :
    (∑ i, p i * (a i*b i))^2 ≤
      (∑ i, p i*(a i)^2) * (∑ i, p i*(b i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset I)
    (fun i => √(p i)*a i) (fun i => √(p i)*b i)
  have f (i : I) : √(p i)*a i*(√(p i)*b i) = p i*(a i*b i) := by
    rw [mul_mul_mul_comm,← pow_two,sq_sqrt (pn i)]
  simp_rw [f,mul_pow,sq_sqrt (pn _)] at h
  exact h

/-- On any nonnegative finite random variable, the fourth-moment
bound used for seven independent groups of phases implies a lower
bound on the first moment. No normalization of weights is needed. -/
theorem moment (p z : I → ℝ) (pn : ∀ i, 0 ≤ p i) (zn : ∀ i, 0 ≤ z i)
    (C : ℝ) (four : (∑ i, p i*(z i)^4) ≤ C*(∑ i, p i*(z i)^2)^2) :
    (∑ i, p i*(z i)^2) ≤ C*(∑ i, p i*z i)^2 := by
  let a := ∑ i, p i * z i
  let b := ∑ i, p i * (z i)^2
  let c := ∑ i, p i * (z i)^3
  let d := ∑ i, p i * (z i)^4
  have h1 : b^2 ≤ a*c := by
    have e := weighted p (fun i => √(z i)) (fun i => √(z i)*z i) pn
    have h (i : I) : √(z i)*(√(z i)*z i) = (z i)^2 := by
      rw [← mul_assoc,← pow_two, sq_sqrt (zn i),pow_two]
    have g (i : I) : (√(z i)*z i)^2 = (z i)^3 := by
      rw [mul_pow,sq_sqrt (zn i)]
      ring
    simp_rw [h,g,sq_sqrt (zn _)] at e
    exact e
  have h2 : c^2 ≤ b*d := by
    have e := weighted p z (fun i => (z i)^2) pn
    have h (i : I) : z i*(z i)^2 = (z i)^3 := by ring
    have g (i : I) : ((z i)^2)^2 = (z i)^4 := by ring
    simp_rw [h,g] at e
    exact e
  have bn (i : I) : 0 ≤ p i * (z i)^2 := mul_nonneg (pn i) (sq_nonneg _)
  have b0 : 0 ≤ b := sum_nonneg (fun i _ => bn i)
  change b ≤ C*a^2
  rcases b0.eq_or_lt with h|h
  · have az : a = 0 := by
      apply sum_eq_zero
      intro i hi
      have u := single_le_sum (f:=fun i => p i * (z i)^2) (fun j _ => bn j) hi
      have z' : p i*(z i)^2 = 0 := le_antisymm (u.trans h.ge) (bn i)
      rcases mul_eq_zero.mp z' with v|v
      · rw [v,zero_mul]
      rw [sq_eq_zero_iff.mp v,mul_zero]
    rw [← h,az]
    simp
  apply le_of_mul_le_mul_left _ (pow_pos h 3)
  calc
    b^3*b = (b^2)^2 := by ring
    _ ≤ (a*c)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = a^2*c^2 := mul_pow _ _ _
    _ ≤ a^2*(b*d) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ ≤ a^2*(b*(C*b^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left four b0) (sq_nonneg _)
    _ = b^3*(C*a^2) := by ring

/-- Sum of the clipped estimates over all paths after distributing
the actual and alternative branch normalizations. -/
theorem branch_sum (x y z : I → ℝ) (c d : ℝ)
    (cn : 0 ≤ c) (dn : 0 ≤ d)
    (u : ∑ i, (x i)^2 = 1) (v : ∑ i, (y i)^2 = 1)
    (zn : ∀ i, 0 ≤ z i)
    (bound : ∀ i, z i ≤ c*x i+d*y i) :
    (∑ i, (z i)^2) ≤ (c+d)^2 := by
  have xy : (∑ i, x i * y i) ≤ 1 := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset I) x y
    rw [u,v] at h
    nlinarith [sq_nonneg ((∑ i, x i*y i)-1)]
  calc
    _ ≤ ∑ i, (c*x i+d*y i)^2 :=
      sum_le_sum (fun i _ => pow_le_pow_left₀ (zn i) (bound i) 2)
    _ = c^2*(∑ i, (x i)^2)+d^2*(∑ i,(y i)^2)+
        2*c*d*(∑ i, x i*y i) := by
      simp only [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      rw [u,v]
      nlinarith [mul_le_mul_of_nonneg_left xy (show 0≤2*c*d by positivity)]

end
end Extensions.Filter
