import Extensions.Filter
import Extensions.Cube
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-! Convex support for the sign measurement. We apply the
proved cube bound with constant 27. The excluded fraction 1/128 is
strictly below the resulting half-space bound 1/108. -/
namespace Extensions.Frame
open Finset
noncomputable section

variable {Z : Type*} [Fintype Z] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At every hyperplane through the mean, the centered fourth-moment
bound forces a halfspace depth. Deleting mass below that depth leaves
the mean in the convex hull. -/
theorem supported_hull (p : Z → ℝ) (good : Set Z) [DecidablePred (· ∈ good)]
    (v : Z → E) (x : E)
    (pn : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (bad : 108 * (∑ i, if i ∈ good then 0 else p i) < 1)
    (mean : ∀ f : E →L[ℝ] ℝ, (∑ i, p i * (f (v i)-f x)) = 0)
    (moment : ∀ f : E →L[ℝ] ℝ, (∑ i, p i * (f (v i)-f x)^4) ≤
      27 * (∑ i, p i * (f (v i)-f x)^2)^2) :
    x ∈ convexHull ℝ (v '' good) := by
  by_contra outside
  have closed := ((good.toFinite.image v).isCompact_convexHull ℝ).isClosed
  obtain ⟨f,u,below,above⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) closed outside
  have neg (i : Z) (hi : i ∈ good) : f (v i)-f x < 0 :=
    sub_neg.mpr ((below _ (subset_convexHull ℝ _ ⟨i,hi,rfl⟩)).trans above)
  have ex : ∃ i ∈ good, 0 < p i := by
    by_contra! h
    have e : (∑ i, if i ∈ good then 0 else p i) = ∑ i, p i := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ good
      · rw [if_pos hi]
        exact le_antisymm (pn i) (h i hi)
      rw [if_neg hi]
    linarith
  obtain ⟨i,hi,pi⟩ := ex
  have pos : 0 < ∑ j, p j * (f (v j)-f x)^2 :=
    lt_of_lt_of_le (mul_pos pi (sq_pos_of_ne_zero (neg i hi).ne))
      (single_le_sum (f:=fun j => p j * (f (v j)-f x)^2)
        (fun j _ => mul_nonneg (pn j) (sq_nonneg _)) (mem_univ i))
  have mass := Filter.depth_general 27 (by norm_num) p (fun j => f (v j)-f x) pn (mean f) pos (moment f)
  have sub : (∑ j, if 0 < f (v j)-f x then p j else 0) ≤
      (∑ j, if j ∈ good then 0 else p j) := by
    apply sum_le_sum
    intro j _
    by_cases hj : j ∈ good
    · simp [hj,(neg j hj).not_gt]
    rw [if_neg hj]
    split
    · exact le_rfl
    · exact pn j
  linarith

variable {I : Type*} [Fintype I] [DecidableEq I]

def outer (u : I → ℝ) : I → I → ℝ := fun i j => u i * u j

def unitMatrix (I : Type*) [DecidableEq I] : I → I → ℝ :=
  fun i j => if i=j then 1 else 0

/-- Instantiating the hull result at sign outer products gives the
finite tight frame used at a helper. This interface exposes the two
scalar moment hypotheses and the bound on excluded signs. -/
theorem choose_frame (p : Z → ℝ) (good : Set Z) [DecidablePred (· ∈ good)]
    (s : Z → I → ℝ) (pn : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (bad : 108 * (∑ i, if i ∈ good then 0 else p i) < 1)
    (mean : ∀ f : (I → I → ℝ) →L[ℝ] ℝ,
      (∑ z, p z * (f (outer (s z))-f (unitMatrix I))) = 0)
    (moment : ∀ f : (I → I → ℝ) →L[ℝ] ℝ,
      (∑ z, p z * (f (outer (s z))-f (unitMatrix I))^4) ≤
      27 * (∑ z, p z * (f (outer (s z))-f (unitMatrix I))^2)^2) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (z : J → Z),
      (∀ j, z j ∈ good) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
        ∀ a b, (∑ j, w j * (s (z j) a * s (z j) b)) = if a=b then 1 else 0 := by
  have hull := supported_hull p good (fun i => outer (s i)) (unitMatrix I)
    pn one bad mean moment
  obtain ⟨J,inst,w,t,nn,total,hmem,eq⟩ := mem_convexHull_iff_exists_fintype.mp hull
  choose z hz same using hmem
  refine ⟨J,inst,w,z,hz,nn,total,?_⟩
  intro a b
  have h := congrFun (congrFun eq a) b
  have he (j : J) : t j = outer (s (z j)) := (same j).symm
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he,outer,unitMatrix] using h


open Cube

/-- On the full cube, any admissible set with excluded fraction at
most 1/128 supports a probability law giving all sign coordinates
identity second moments. No conditional moment assumption remains. -/
theorem finite_sign_frame (n : ℕ) (good : Set (Bits n))
    [DecidablePred (· ∈ good)]
    (bad : av (fun z => if z ∈ good then 0 else 1) ≤ 1/128) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (z : J → Bits n),
      (∀ j, z j ∈ good) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
        ∀ a b, (∑ j, w j * (vector (z j) a * vector (z j) b)) = if a=b then 1 else 0 := by
  let p := fun _ : Bits n => (1:ℝ)/2^n
  have ave (g : Bits n → ℝ) : ∑ z, p z * g z = av g := by
    unfold av
    rw [div_eq_mul_inv,mul_comm,mul_sum]
    simp only [p,one_div]
  have pc : (∑ z, p z) = 1 := by
    simpa only [mul_one,avg_const] using ave (fun _ => 1)
  have cut : 108 * (∑ z, if z ∈ good then 0 else p z) < 1 := by
    have eq := ave (fun z => if z ∈ good then 0 else 1)
    simp only [mul_ite,mul_zero,mul_one] at eq
    linarith
  have identity (f : Box n →L[ℝ] ℝ) (z : Bits n) :
      f (outer (vector z)) - f (unitMatrix (Fin n)) = f.toLinearMap (center z) := by
    rw [← map_sub]; rfl
  refine choose_frame p good vector (by intro z; dsimp [p]; positivity) pc cut ?_ ?_
  · intro f
    simp_rw [identity f]
    rw [ave]
    exact (quadratic_moment n f.toLinearMap).1
  intro f
  simp_rw [identity f]
  rw [ave,ave]
  exact (quadratic_moment n f.toLinearMap).2

end
end Extensions.Frame
