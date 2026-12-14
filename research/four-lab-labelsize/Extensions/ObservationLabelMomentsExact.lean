import Extensions.ObservationLabelInterpolation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Exact moments along the moving-node curve

The original differential equation preserves every signed power sum from
degree two through the number of nodes plus one.  The next moment has a
strict, explicitly oriented derivative, so its endpoint cannot vanish.
No numerical integration or approximation enters these statements.
-/

noncomputable section

open scoped BigOperators
open Set Finset

namespace Extensions.ObservationLabelMomentsExact

open ObservationLabelGrid ObservationLabelInterpolation

variable {m : ℕ}

def momentDifference (N : ℝ) (L x : Fin m → ℝ) (y : ℝ → Fin m → ℝ)
    (j : ℕ) (t : ℝ) : ℝ :=
  N * t ^ j + ∑ i, L i * ((y t i) ^ j - (x i) ^ j)

@[simp] theorem momentDifference_zero (N : ℝ) (L x : Fin m → ℝ)
    (y : ℝ → Fin m → ℝ) (hy0 : y 0 = x) (q : ℕ) :
    momentDifference N L x y (q + 2) 0 = 0 := by
  simp [momentDifference, hy0]

theorem momentDifference_continuous (N : ℝ) (L x : Fin m → ℝ)
    (y : ℝ → Fin m → ℝ) (hy : Continuous y) (j : ℕ) :
    Continuous (momentDifference N L x y j) := by
  unfold momentDifference
  fun_prop

/-- Differentiating the literal weighted power sum yields the interpolation residual. -/
theorem hasDerivWithinAt_momentDifference
    (N : ℝ) (L x : Fin m → ℝ) (y : ℝ → Fin m → ℝ)
    (s : Set ℝ) (t : ℝ) (q : ℕ)
    (hL : ∀ i, L i ≠ 0) (hy : ∀ i, y t i ≠ 0)
    (hderiv : ∀ i, HasDerivWithinAt (fun u => y u i)
      (-N * t * coefficient t (y t) i / (L i * y t i)) s t) :
    HasDerivWithinAt (momentDifference N L x y (q + 2))
      (((q : ℝ) + 2) * N * t *
        (t ^ q - ∑ i, coefficient t (y t) i * (y t i) ^ q)) s t := by
  have hterm (i : Fin m) :
      HasDerivWithinAt (fun u => L i * ((y u i) ^ (q + 2) - x i ^ (q + 2)))
        (-((q : ℝ) + 2) * N * t * (coefficient t (y t) i * (y t i) ^ q)) s t := by
    have h := ((hderiv i).pow (q + 2)).sub_const (x i ^ (q + 2))
    convert! h.const_mul (L i) using 1
    push_cast
    simp only [pow_succ]
    field_simp [hL i, hy i]
  have hnew : HasDerivWithinAt (fun u : ℝ => N * u ^ (q + 2))
      (((q : ℝ) + 2) * N * t * t ^ q) s t := by
    convert! ((hasDerivWithinAt_id t s).pow (q + 2)).const_mul N using 1
    ring_nf
    rw [show 2 + q - 1 = q + 1 by omega, pow_succ]
    simp only [Nat.cast_add, Nat.cast_ofNat, id_eq]
    ring
  have hsum := HasDerivWithinAt.sum (u := (univ : Finset (Fin m))) (fun i _ => hterm i)
  convert! hnew.add hsum using 1
  · ext u
    simp [momentDifference]
  · rw [← mul_sum]
    ring

/-- The first `m` relevant moments are identically zero on the full interval. -/
theorem momentDifference_eq_zero
    (N T : ℝ) (L x : Fin m → ℝ) (y : ℝ → Fin m → ℝ)
    (hT : 0 < T) (hy0 : y 0 = x)
    (hL : ∀ i, L i ≠ 0)
    (hy : ∀ t ∈ Icc 0 T, ∀ i, y t i ≠ 0)
    (hinj : ∀ t ∈ Icc 0 T, Function.Injective (y t))
    (hderiv : ∀ t ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun u => y u i)
      (-N * t * coefficient t (y t) i / (L i * y t i)) (Icc 0 T) t)
    (q : ℕ) (hq : q < m) (t : ℝ) (ht : t ∈ Icc 0 T) :
    momentDifference N L x y (q + 2) t = 0 := by
  have hd (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivWithinAt (momentDifference N L x y (q + 2)) 0 (Icc 0 T) u := by
    have h := hasDerivWithinAt_momentDifference N L x y (Icc 0 T) u q hL
      (hy u hu) (hderiv u hu)
    simpa only [sum_coefficient_mul_pow u (y u) (hinj u hu) q hq,
      sub_self, mul_zero] using h
  have hconstant := constant_of_derivWithin_zero
    (fun u hu => (hd u hu).differentiableWithinAt)
    (fun u hu => (hd u (mem_Icc_of_Ico hu)).derivWithin
      ((uniqueDiffOn_Icc hT) u (mem_Icc_of_Ico hu))) t ht
  exact hconstant.trans (momentDifference_zero N L x y hy0 q)

/-- The next moment has a strictly positive parity-oriented endpoint. -/
theorem signed_nextMoment_pos
    (N T : ℝ) (L x : Fin m → ℝ) (y : ℝ → Fin m → ℝ)
    (hN : 0 < N) (hT : 0 < T) (hy0 : y 0 = x) (hcont : Continuous y)
    (hL : ∀ i, L i ≠ 0)
    (hy : ∀ t ∈ Icc 0 T, ∀ i, y t i ≠ 0)
    (habove : ∀ t ∈ Icc 0 T, ∀ i, t < y t i)
    (hinj : ∀ t ∈ Icc 0 T, Function.Injective (y t))
    (hderiv : ∀ t ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun u => y u i)
      (-N * t * coefficient t (y t) i / (L i * y t i)) (Icc 0 T) t) :
    0 < (-1 : ℝ) ^ m * momentDifference N L x y (m + 2) T := by
  let f : ℝ → ℝ := fun t => (-1 : ℝ) ^ m * momentDifference N L x y (m + 2) t
  let f' : ℝ → ℝ := fun t => ((m : ℝ) + 2) * N * t * ∏ i, (y t i - t)
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt f (f' t) (Icc 0 T) t := by
    have h := (hasDerivWithinAt_momentDifference N L x y (Icc 0 T) t m hL
      (hy t ht) (hderiv t ht)).const_mul ((-1 : ℝ) ^ m)
    convert! h using 1
    dsimp [f']
    rw [← signed_first_remainder t (y t) (hinj t ht)]
    ring
  have hmono : StrictMonoOn f (Icc 0 T) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T)
      ((continuous_const.mul (momentDifference_continuous N L x y hcont (m + 2))).continuousOn)
      (f' := f')
    · intro t ht
      exact (hd t (interior_subset ht)).mono interior_subset
    · intro t ht
      have ht' : 0 < t ∧ t < T := by simpa only [interior_Icc, Set.mem_Ioo] using ht
      have hp : 0 < ∏ i, (y t i - t) :=
        prod_pos (fun i _ => sub_pos.mpr (habove t (interior_subset ht) i))
      dsimp [f']
      exact mul_pos (mul_pos (mul_pos (by positivity) hN) ht'.1) hp
  have h := hmono (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT
  simpa only [f, momentDifference_zero N L x y hy0 m, mul_zero] using h

theorem nextMoment_ne_zero
    (N T : ℝ) (L x : Fin m → ℝ) (y : ℝ → Fin m → ℝ)
    (hN : 0 < N) (hT : 0 < T) (hy0 : y 0 = x) (hcont : Continuous y)
    (hL : ∀ i, L i ≠ 0)
    (hy : ∀ t ∈ Icc 0 T, ∀ i, y t i ≠ 0)
    (habove : ∀ t ∈ Icc 0 T, ∀ i, t < y t i)
    (hinj : ∀ t ∈ Icc 0 T, Function.Injective (y t))
    (hderiv : ∀ t ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun u => y u i)
      (-N * t * coefficient t (y t) i / (L i * y t i)) (Icc 0 T) t) :
    momentDifference N L x y (m + 2) T ≠ 0 := by
  have h := signed_nextMoment_pos N T L x y hN hT hy0 hcont hL hy habove hinj hderiv
  intro heq
  rw [heq, mul_zero] at h
  exact lt_irrefl _ h

end Extensions.ObservationLabelMomentsExact
