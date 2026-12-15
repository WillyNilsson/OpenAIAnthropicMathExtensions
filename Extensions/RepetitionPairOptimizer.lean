import Extensions.RepetitionClassical
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed

/-!
# An attained finite tilted pair optimizer

The admissible objects are actual finite pair probability laws.  A compact
convex family containing a law with positive diagonal atoms has a tilted
optimizer with any prescribed strictly positive marginal.  Coercivity is
derived from those atoms, and a compact-box minimax argument gives the
optimizer; no differentiability of a maximum or biconjugation is assumed.
-/

noncomputable section
namespace Extensions.RepetitionPairOptimizer

open Finset Set Matrix RepetitionClassical
open scoped Classical

variable {B : Type*} [Fintype B]

/-- A pair law as an ordinary nonnegative normalized array. -/
def IsPairProb (Q : Matrix B B ℝ) : Prop :=
  (∀ i j, 0 ≤ Q i j) ∧ ∑ i, ∑ j, Q i j = 1

/-- The literal two-column exponential moment. -/
def pairMoment (Q : Matrix B B ℝ) (v : B → ℝ) : ℝ :=
  ∑ i, ∑ j, Q i j * Real.exp (v i + v j)

/-- Linear score under the requested target marginal. -/
def targetScore (r v : B → ℝ) : ℝ := ∑ i, r i * v i

/-- The exponential minimax objective, before imposing its automatic normalization. -/
def objective (r v : B → ℝ) (Q : Matrix B B ℝ) : ℝ :=
  pairMoment Q v - 2 * targetScore r v

/-- The actual, initially unnormalized, exponentially tilted pair law. -/
def tilted (Q : Matrix B B ℝ) (v : B → ℝ) : Matrix B B ℝ :=
  fun i j => Q i j * Real.exp (v i + v j)

theorem pairMoment_nonneg {Q : Matrix B B ℝ} (hQ : ∀ i j, 0 ≤ Q i j)
    (v : B → ℝ) : 0 ≤ pairMoment Q v := by
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (hQ i j) (Real.exp_pos _).le

theorem pairMoment_zero {Q : Matrix B B ℝ} (hQ : IsPairProb Q) :
    pairMoment Q (0 : B → ℝ) = 1 := by
  simpa only [pairMoment, Pi.zero_apply, zero_add, Real.exp_zero, mul_one] using hQ.2

theorem objective_zero {Q : Matrix B B ℝ} (hQ : IsPairProb Q) (r : B → ℝ) :
    objective r 0 Q = 1 := by
  simp only [objective, pairMoment_zero hQ, targetScore, Pi.zero_apply,
    mul_zero, sum_const_zero, sub_zero]

theorem continuous_pairMoment_left (v : B → ℝ) :
    Continuous (fun Q : Matrix B B ℝ => pairMoment Q v) := by
  unfold pairMoment
  fun_prop

theorem continuous_pairMoment_right (Q : Matrix B B ℝ) :
    Continuous (pairMoment Q) := by
  unfold pairMoment
  fun_prop

theorem continuous_objective_left (r : B → ℝ) (Q : Matrix B B ℝ) :
    Continuous (fun v => objective r v Q) := by
  unfold objective targetScore pairMoment
  fun_prop

theorem continuous_objective_right (r v : B → ℝ) :
    Continuous (objective r v) := by
  unfold objective
  exact (continuous_pairMoment_left v).sub continuous_const

theorem convexOn_objective {Q : Matrix B B ℝ} (hQ : ∀ i j, 0 ≤ Q i j)
    (r : B → ℝ) : ConvexOn ℝ univ (fun v => objective r v Q) := by
  refine ⟨convex_univ, ?_⟩
  intro v _ w _ a b ha hb hab
  have hm : pairMoment Q (a • v + b • w) ≤
      a * pairMoment Q v + b * pairMoment Q w := by
    calc
      _ ≤ ∑ i, ∑ j, Q i j *
          (a * Real.exp (v i + v j) + b * Real.exp (w i + w j)) := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (hQ i j)
        have he : (a • v + b • w) i + (a • v + b • w) j =
            a * (v i + v j) + b * (w i + w j) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [he]
        exact convexOn_exp.2 (mem_univ (v i + v j))
          (mem_univ (w i + w j)) ha hb hab
      _ = _ := by
        simp only [pairMoment, mul_add, sum_add_distrib, mul_left_comm (Q _ _) a,
          mul_left_comm (Q _ _) b, ← mul_sum]
  have ht : targetScore r (a • v + b • w) = a * targetScore r v + b * targetScore r w := by
    simp only [targetScore, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      sum_add_distrib, mul_left_comm (r _) a, mul_left_comm (r _) b, ← mul_sum]
  simp only [objective, smul_eq_mul, ht]
  nlinarith

theorem concaveOn_objective (r v : B → ℝ) :
    ConcaveOn ℝ univ (objective r v) := by
  refine ⟨convex_univ, ?_⟩
  intro Q _ R _ a b _ _ hab
  have hm : pairMoment (a • Q + b • R) v =
      a * pairMoment Q v + b * pairMoment R v := by
    simp only [pairMoment, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  simp only [objective, hm, smul_eq_mul]
  have h := congrArg (fun t : ℝ => t * (2 * targetScore r v)) hab
  nlinarith

/-- A finite explicit lower bound in both tails, from one positive diagonal atom. -/
theorem scalar_coercive (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    r * |x| - |2 * r * (1 - Real.log (2 * r / a))| ≤
      a * Real.exp (2 * x) - 2 * r * x := by
  have hc : 0 < 2 * r / a := div_pos (by positivity) ha
  have he : a * Real.exp (Real.log (2 * r / a)) = 2 * r := by
    rw [Real.exp_log hc]
    field_simp
  by_cases hx : 0 ≤ x
  · have ht := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (2 * x - Real.log (2 * r / a))) (le_of_lt (by positivity : 0 < 2 * r))
    have hexp : 2 * r * Real.exp (2 * x - Real.log (2 * r / a)) =
        a * Real.exp (2 * x) := by
      calc
        _ = (a * Real.exp (Real.log (2 * r / a))) *
            Real.exp (2 * x - Real.log (2 * r / a)) := by rw [he]
        _ = a * Real.exp (Real.log (2 * r / a) +
            (2 * x - Real.log (2 * r / a))) := by rw [mul_assoc, Real.exp_add]
        _ = a * Real.exp (2 * x) := by congr 2; ring
    rw [hexp] at ht
    rw [abs_of_nonneg hx]
    have hab := neg_abs_le (2 * r * (1 - Real.log (2 * r / a)))
    nlinarith
  · rw [abs_of_neg (lt_of_not_ge hx)]
    have hp : 0 ≤ a * Real.exp (2 * x) := by positivity
    have hab := abs_nonneg (2 * r * (1 - Real.log (2 * r / a)))
    nlinarith

/-- Diagonal positivity supplies a bounded score box containing the entire
sublevel at one. This is proved rather than supplied as a coercivity premise. -/
theorem exists_score_box (r : B → ℝ) (hr : ∀ i, 0 < r i)
    (Q : Matrix B B ℝ) (hQ : ∀ i j, 0 ≤ Q i j) (hd : ∀ i, 0 < Q i i) :
    ∃ R : ℝ, 0 < R ∧ ∀ v, objective r v Q ≤ 1 → ∀ i, |v i| < R := by
  let c : B → ℝ := fun i => |2 * r i * (1 - Real.log (2 * r i / Q i i))|
  let C := ∑ i, c i
  have hc : ∀ i, 0 ≤ c i := fun i => abs_nonneg _
  have hC : 0 ≤ C := sum_nonneg fun i _ => hc i
  let R := 1 + ∑ i, (1 + C) / r i
  have hR : 0 < R := by
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (sum_nonneg fun i _ => div_nonneg (by positivity) (hr i).le)
  refine ⟨R, hR, ?_⟩
  intro v hv i
  have hm : (∑ j, Q j j * Real.exp (2 * v j)) ≤ pairMoment Q v := by
    apply sum_le_sum
    intro j _
    have hb := single_le_sum (s := (univ : Finset B))
      (f := fun k => Q j k * Real.exp (v j + v k))
      (fun k _ => mul_nonneg (hQ j k) (Real.exp_pos _).le) (mem_univ j)
    simpa only [two_mul] using hb
  have hs : (∑ j, r j * |v j|) - C ≤ objective r v Q := by
    have ht := sum_le_sum (s := (univ : Finset B))
      (fun j _ => scalar_coercive (Q j j) (r j) (hd j) (hr j) (v j))
    have he : (∑ j, 2 * r j * v j) = 2 * ∑ j, r j * v j := by
      simp only [mul_assoc, mul_sum]
    simp only [sum_sub_distrib, he] at ht
    exact ht.trans (sub_le_sub_right hm _)
  have hb : r i * |v i| ≤ 1 + C := by
    have ht := single_le_sum (s := (univ : Finset B)) (f := fun j => r j * |v j|)
      (fun j _ => mul_nonneg (hr j).le (abs_nonneg _)) (mem_univ i)
    linarith
  have hi : |v i| ≤ (1 + C) / r i := (le_div_iff₀ (hr i)).mpr (by nlinarith)
  have hu : (1 + C) / r i ≤ ∑ j, (1 + C) / r j :=
    single_le_sum (fun j _ => div_nonneg (by positivity) (hr j).le) (mem_univ i)
  dsimp only [R]
  linarith

/-- Moving one real score coordinate, with all other coordinates fixed. -/
def coordinateStep (v : B → ℝ) (i : B) (t : ℝ) : B → ℝ :=
  fun j => v j + if j = i then t else 0

omit [Fintype B] in
theorem coordinateStep_zero (v : B → ℝ) (i : B) : coordinateStep v i 0 = v := by
  ext j
  simp [coordinateStep]

omit [Fintype B] in
theorem continuous_coordinateStep (v : B → ℝ) (i : B) : Continuous (coordinateStep v i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i <;> simp only [coordinateStep, h, if_true, if_false] <;> fun_prop

omit [Fintype B] in
theorem coordinateStep_hasDerivAt (v : B → ℝ) (i j : B) :
    HasDerivAt (fun t => coordinateStep v i t j) (if j = i then 1 else 0) 0 := by
  by_cases h : j = i
  · simp only [coordinateStep, h, if_true]
    exact (hasDerivAt_id 0).const_add _
  · simp only [coordinateStep, h, if_false, add_zero]
    exact hasDerivAt_const _ _

/-- The derivative is the true tilted marginal, using symmetry of the pair law. -/
theorem objective_coordinate_hasDerivAt (r v : B → ℝ) (Q : Matrix B B ℝ)
    (hQ : ∀ i j, Q i j = Q j i) (i : B) :
    HasDerivAt (fun t => objective r (coordinateStep v i t) Q)
      (2 * ((∑ j, tilted Q v i j) - r i)) 0 := by
  have hp (j k : B) : HasDerivAt
      (fun t => Q j k * Real.exp (coordinateStep v i t j + coordinateStep v i t k))
      (Q j k * Real.exp (v j + v k) *
        ((if j = i then 1 else 0) + (if k = i then 1 else 0))) 0 := by
    convert! ((coordinateStep_hasDerivAt v i j).add
      (coordinateStep_hasDerivAt v i k)).exp.const_mul (Q j k) using 1
    all_goals simp [coordinateStep, mul_assoc]
  have hm := HasDerivAt.sum (fun j (_ : j ∈ (univ : Finset B)) =>
    HasDerivAt.sum (fun k (_ : k ∈ (univ : Finset B)) => hp j k))
  have ht := HasDerivAt.sum (fun j (_ : j ∈ (univ : Finset B)) =>
    (coordinateStep_hasDerivAt v i j).const_mul (r j))
  have h := hm.sub (ht.const_mul 2)
  have hfun : ((∑ j, ∑ k, fun t => Q j k *
      Real.exp (coordinateStep v i t j + coordinateStep v i t k)) -
      fun t => 2 * (∑ j, fun t => r j * coordinateStep v i t j) t) =
      fun t => objective r (coordinateStep v i t) Q := by
    ext t
    simp only [Pi.sub_apply, Finset.sum_apply, objective, pairMoment, targetScore]
  rw [hfun] at h
  convert! h using 1
  simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero,
    sum_ite_irrel, sum_const_zero, sum_ite_eq', Finset.mem_univ, if_true]
  have hs : (∑ j, Q j i * Real.exp (v j + v i)) = ∑ j, tilted Q v i j := by
    apply sum_congr rfl
    intro j _
    rw [hQ j i, add_comm (v j) (v i)]
    rfl
  rw [hs]
  simp only [tilted]
  ring

/-- Positive diagonal atoms force an attained, normalized tilted pair law
with the requested marginal. The family contains actual finite pair laws. -/
theorem exists_normalized_optimizer_of_subprob (r : B → ℝ) (hr : IsProb r)
    (hrpos : ∀ i, 0 < r i) (G : Set (Matrix B B ℝ))
    (hGcompact : IsCompact G) (hGconvex : Convex ℝ G)
    (hGnonneg : ∀ Q ∈ G, ∀ i j, 0 ≤ Q i j)
    (hGmass : ∀ Q ∈ G, (∑ i, ∑ j, Q i j) ≤ 1)
    (hGsymm : ∀ Q ∈ G, ∀ i j, Q i j = Q j i)
    (hGdiag : ∃ Q ∈ G, ∀ i, 0 < Q i i) :
    ∃ v : B → ℝ, ∃ Q ∈ G,
      (∀ i, ∑ j, tilted Q v i j = r i) ∧
      (∀ R ∈ G, pairMoment R v ≤ 1) := by
  obtain ⟨Q₀, hQ₀, hd⟩ := hGdiag
  obtain ⟨R, hR, hbox⟩ := exists_score_box r hrpos Q₀ (hGnonneg Q₀ hQ₀) hd
  let X : Set (B → ℝ) := Icc (fun _ => -R) (fun _ => R)
  have hzero : (0 : B → ℝ) ∈ X := by
    constructor
    · intro i
      exact neg_nonpos.mpr hR.le
    · intro i
      exact hR.le
  have hXcompact : IsCompact X := isCompact_Icc
  have hXconvex : Convex ℝ X := convex_Icc _ _
  obtain ⟨v, hv, Q, hQ, hsaddle⟩ := Sion.exists_isSaddlePointOn
    (X := X) (Y := G) (f := fun v Q => objective r v Q)
    ⟨0, hzero⟩ hXconvex hXcompact
    (fun Q _ => (continuous_objective_left r Q).continuousOn.lowerSemicontinuousOn)
    (fun Q hQ => ((convexOn_objective (hGnonneg Q hQ) r).subset
      (subset_univ X) hXconvex).quasiconvexOn)
    hGconvex ⟨Q₀, hQ₀⟩ hGcompact
    (fun v _ => (continuous_objective_right r v).continuousOn.upperSemicontinuousOn)
    (fun v _ => ((concaveOn_objective r v).subset
      (subset_univ G) hGconvex).quasiconcaveOn)
  have hsub : objective r v Q₀ ≤ 1 := by
    refine (hsaddle 0 hzero Q₀ hQ₀).trans ?_
    simpa only [objective, pairMoment, targetScore, Pi.zero_apply, zero_add,
      Real.exp_zero, mul_one, mul_zero, sum_const_zero, sub_zero] using hGmass Q hQ
  have hint : ∀ i, |v i| < R := hbox v hsub
  have hopen : IsOpen {w : B → ℝ | ∀ i, |w i| < R} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).abs) continuous_const
  have hlocal : IsLocalMin (fun w => objective r w Q) v := by
    filter_upwards [hopen.mem_nhds hint] with w hw
    apply hsaddle w _ Q hQ
    exact ⟨fun i => (abs_lt.mp (hw i)).1.le, fun i => (abs_lt.mp (hw i)).2.le⟩
  have hmarg (i : B) : ∑ j, tilted Q v i j = r i := by
    have hmin : IsLocalMin (fun t => objective r (coordinateStep v i t) Q) 0 := by
      have he : coordinateStep v i 0 = v := coordinateStep_zero _ _
      have h := hlocal
      rw [← he] at h
      exact h.comp_continuous (continuous_coordinateStep v i).continuousAt
    have hz := hmin.hasDerivAt_eq_zero
      (objective_coordinate_hasDerivAt r v Q (hGsymm Q hQ) i)
    linarith
  have hnorm : pairMoment Q v = 1 := by
    change (∑ i, ∑ j, tilted Q v i j) = 1
    simp only [hmarg, hr.2]
  refine ⟨v, Q, hQ, hmarg, ?_⟩
  intro P hP
  have h := hsaddle v hv P hP
  dsimp only [objective] at h
  linarith

/-- Full probability families are the normalized special case of the subprobability theorem. -/
theorem exists_normalized_optimizer (r : B → ℝ) (hr : IsProb r)
    (hrpos : ∀ i, 0 < r i) (G : Set (Matrix B B ℝ))
    (hGcompact : IsCompact G) (hGconvex : Convex ℝ G)
    (hGprob : ∀ Q ∈ G, IsPairProb Q)
    (hGsymm : ∀ Q ∈ G, ∀ i j, Q i j = Q j i)
    (hGdiag : ∃ Q ∈ G, ∀ i, 0 < Q i i) :
    ∃ v : B → ℝ, ∃ Q ∈ G,
      (∀ i, ∑ j, tilted Q v i j = r i) ∧
      (∀ R ∈ G, pairMoment R v ≤ 1) :=
  exists_normalized_optimizer_of_subprob r hr hrpos G hGcompact hGconvex
    (fun Q hQ => (hGprob Q hQ).1) (fun Q hQ => (hGprob Q hQ).2.le) hGsymm hGdiag

omit [Fintype B] in
theorem tilted_nonneg (Q : Matrix B B ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (v : B → ℝ) : ∀ i j, 0 ≤ tilted Q v i j :=
  fun i j => mul_nonneg (hQ i j) (Real.exp_pos _).le

omit [Fintype B] in
theorem tilted_symmetric (Q : Matrix B B ℝ) (hQ : ∀ i j, Q i j = Q j i)
    (v : B → ℝ) : ∀ i j, tilted Q v i j = tilted Q v j i := by
  intro i j
  simp only [tilted, hQ i j, add_comm (v i) (v j)]

theorem tilted_isPairProb (r v : B → ℝ) (hr : IsProb r) (Q : Matrix B B ℝ)
    (hQ : ∀ i j, 0 ≤ Q i j) (hmarg : ∀ i, ∑ j, tilted Q v i j = r i) :
    IsPairProb (tilted Q v) := by
  exact ⟨tilted_nonneg Q hQ v, by simp only [hmarg, hr.2]⟩

/-- Positive semidefiniteness survives the actual diagonal exponential tilt. -/
theorem tilted_posSemidef (Q : Matrix B B ℝ) (hQ : Q.PosSemidef) (v : B → ℝ) :
    (tilted Q v).PosSemidef := by
  have he : tilted Q v = diagonal (fun i => Real.exp (v i)) * Q *
      (diagonal (fun i => Real.exp (v i)))ᴴ := by
    ext i j
    simp only [tilted, diagonal_conjTranspose, star_trivial, diagonal_mul, mul_diagonal,
      Real.exp_add]
    ring
  rw [he]
  exact hQ.mul_mul_conjTranspose_same _

/-- The positive tilted marginal forces a positive diagonal atom at every label. -/
theorem marginal_sq_le_diagonal (r : B → ℝ) (hr : IsProb r)
    (μ : Matrix B B ℝ) (hμ : μ.PosSemidef)
    (hmarg : ∀ i, ∑ j, μ i j = r i) (i : B) : (r i)^2 ≤ μ i i := by
  have hsymm (j k : B) : μ j k = μ k j := by
    simpa only [star_trivial] using hμ.isHermitian.apply k j
  have hcol : (∑ j, μ j i) = r i := by
    simpa only [hsymm _ i] using hmarg i
  let x : B → ℝ := fun j => (if j = i then 1 else 0) - r i
  have h := hμ.dotProduct_mulVec_nonneg x
  have he : star x ⬝ᵥ (μ *ᵥ x) = μ i i - (r i)^2 := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, x, mul_sum]
    have hex (j k : B) :
        ((if j = i then 1 else 0) - r i) *
          (μ j k * ((if k = i then 1 else 0) - r i)) =
        (if j = i then if k = i then μ j k else 0 else 0) -
          r i * (if j = i then μ j k else 0) -
          r i * (if k = i then μ j k else 0) + (r i)^2 * μ j k := by
      split_ifs <;> ring
    simp only [hex, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      sum_ite_irrel, sum_const_zero, sum_ite_eq', Finset.mem_univ, if_true,
      hcol, hmarg, hr.2]
    ring
  rw [he] at h
  linarith

theorem tilted_diagonal_pos (r v : B → ℝ) (hr : IsProb r)
    (hrpos : ∀ i, 0 < r i) (Q : Matrix B B ℝ) (hQ : Q.PosSemidef)
    (hmarg : ∀ i, ∑ j, tilted Q v i j = r i) (i : B) : 0 < tilted Q v i i :=
  (sq_pos_of_pos (hrpos i)).trans_le
    (marginal_sq_le_diagonal r hr _ (tilted_posSemidef Q hQ v) hmarg i)

#print axioms exists_normalized_optimizer
#print axioms exists_normalized_optimizer_of_subprob
#print axioms tilted_diagonal_pos

end Extensions.RepetitionPairOptimizer
