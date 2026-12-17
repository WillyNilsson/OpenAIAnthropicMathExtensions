import Extensions.ThinRecurrence
import Extensions.ThinVisits

/-! A sufficient finite Fourier estimate. The decomposition and lower
bound on distances of the frequencies from 1 are mathematical inputs.
The geometric summation, simultaneous hits, integer recurrence and
existential decoding are proved here and in the imported modules. -/
namespace Extensions.ThinFourier
open Finset ThinDecoder ThinVisits ThinRecurrence

/-- The constant mode is separated. The coefficients include the
initial phases, so there is no restriction on the start of the sum. -/
def Expansion (m : ℕ) : Prop :=
  ∀ x : ℕ, ∃ (r N k : ℕ) (a E : ℝ) (c z : Fin k → ℂ),
    0 < r ∧ 2*(2*N+2*x)*2^m < r^m ∧ 0 ≤ E ∧
    (N : ℝ)*(1/2 : ℝ)^r + E < N*a ∧
    (∑ j, ‖c j‖) ≤ 1 ∧ (∀ j, ‖z j‖ = 1 ∧ 2 ≤ E * ‖z j - 1‖) ∧
    ∀ i ∈ range N, joint r x (N+i) = a + (∑ j, c j * z j ^ i).re

theorem error_bound {N k : ℕ} {E : ℝ} (pos : 0 ≤ E)
    {c z : Fin k → ℂ} (weight : (∑ j, ‖c j‖) ≤ 1)
    (freq : ∀ j, ‖z j‖ = 1 ∧ 2 ≤ E * ‖z j - 1‖) :
    ‖∑ i ∈ range N, ∑ j, c j * z j ^ i‖ ≤ E := by
  have g (j : Fin k) : ‖∑ i ∈ range N, z j ^ i‖ ≤ E := by
    obtain ⟨u,b⟩ := freq j
    have d : 0 < ‖z j - 1‖ := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos pos h]
    apply (mul_le_mul_iff_left₀ d).mp
    rw [← norm_mul,geom_sum_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_pow,u,one_pow,norm_one]; linarith)
  rw [sum_comm]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j, ‖c j‖ * E := by
      apply sum_le_sum
      intro j _
      rw [← mul_sum,norm_mul]
      exact mul_le_mul_of_nonneg_left (g j) (norm_nonneg _)
    _ ≤ E := by rw [← sum_mul]; exact mul_le_of_le_one_left pos weight

theorem moments_of_expansion {m : ℕ} (a : Expansion m) : Moments m := by
  intro x
  obtain ⟨r,N,k,A,E,c,z,h,s,p,b,w,f,e⟩ := a x
  refine ⟨r,N,h,s,?_⟩
  rw [sum_congr rfl e,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← Complex.re_sum]
  have low := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    (error_bound (N := N) p w f))).1
  linarith

theorem multiplication {m : ℕ} (a : Expansion m) :
    Recurrence (sequence m) ∧ ∀ x y z : ℕ,
      product (fun t => ∃ n : ℕ, (t:ℤ) = sequence m n) x y z ↔ z = x*y := by
  have eq : (fun t : ℕ => ∃ n : ℕ, (t:ℤ) = sequence m n) = pool (base m) (values m) :=
    funext fun t => propext (range_iff m t).symm
  rw [eq]
  exact ⟨recurrence m,concrete_product m (hits_of_moments (moments_of_expansion a))⟩

end Extensions.ThinFourier
