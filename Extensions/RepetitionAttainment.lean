import Extensions.RepetitionEffectBound
import Extensions.RepetitionConvex
import Extensions.RepetitionStateSpace
import Mathlib.Topology.Order.Compact

/-!
# Compact physical tester sets and attained support functions

All optimization sets consist of the literal matrices or vectors used in
the repetition theorem. Nonzero local dimensions are explicit where needed
for nonemptiness and attainment.
-/

noncomputable section
namespace Extensions.RepetitionAttainment
open Matrix Finset RepetitionPolar RepetitionGram RepetitionOperational RepetitionMarginal
open scoped Classical MatrixOrder ComplexOrder Matrix.Norms.L2Operator

section Matrices
variable {A : Type} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem continuous_hsSq : Continuous (hsSq (I := A)) := by
  unfold hsSq Third.rt
  fun_prop

def positiveSphere (A : Type) [Fintype A] : Set (Matrix A A ℂ) :=
  {X | 0 ≤ X ∧ hsSq X = 1}

theorem positiveSphere_compact : IsCompact (positiveSphere A) := by
  let box : Set (Matrix A A ℂ) :=
    Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) 1))
  have hb : IsCompact box := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply hb.of_isClosed_subset
    (CStarAlgebra.isClosed_nonneg.inter (isClosed_eq continuous_hsSq continuous_const))
  intro X hX i _ j _
  rw [Metric.mem_closedBall, dist_zero_right]
  have he : ‖X i j‖ ^ 2 ≤ 1 := by
    have h := Finset.single_le_sum (f := fun p : A × A => ‖X p.1 p.2‖ ^ 2)
      (fun p _ => sq_nonneg _) (mem_univ (i,j))
    have hu : hsSq X = 1 := hX.2
    rw [← hsSq_eq_sum, hu] at h
    exact h
  nlinarith [norm_nonneg (X i j)]

theorem positiveSphere_nonempty [Nonempty A] : (positiveSphere A).Nonempty := by
  let a : A := Classical.choice inferInstance
  refine ⟨Matrix.single a a 1, ?_, ?_⟩
  · have h := (Matrix.posSemidef_self_mul_conjTranspose (Matrix.single a a (1 : ℂ))).nonneg
    simpa only [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same,
      mul_one] using h
  · simp only [hsSq, Third.rt, Matrix.conjTranspose_single, star_one,
      Matrix.single_mul_single_same, mul_one, Matrix.trace_single_eq_same, Complex.one_re]

end Matrices

section Laboratories
variable {L : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

def positiveTesters (H : L → Type) [∀ l, Fintype (H l)] :
    Set (∀ l, Matrix (H l) (H l) ℂ) :=
  Set.pi Set.univ (fun l => positiveSphere (H l))

omit [Fintype L] [DecidableEq L] in
theorem positiveTesters_compact : IsCompact (positiveTesters H) :=
  isCompact_univ_pi fun _ => positiveSphere_compact

omit [Fintype L] [DecidableEq L] in
theorem positiveTesters_nonempty [∀ l, Nonempty (H l)] :
    (positiveTesters H).Nonempty := by
  choose X hX using fun l => positiveSphere_nonempty (A := H l)
  exact ⟨X, fun l _ => hX l⟩

omit [DecidableEq L] [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)] in
theorem continuous_productMatrix : Continuous (productMatrix (H := H)) := by
  unfold productMatrix
  fun_prop

omit [∀ l, DecidableEq (H l)] in
theorem continuous_positiveScore (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    Continuous (fun X : ∀ l, Matrix (H l) (H l) ℂ => Third.rt (Ω * productMatrix X)) := by
  unfold Third.rt productMatrix
  fun_prop

/-- Positive normalized local tests attain their actual variational norm. -/
theorem positiveLocalNorm_attained [∀ l, Nonempty (H l)]
    (Ω : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hΩ : 0 ≤ Ω) :
    ∃ X : ∀ l, Matrix (H l) (H l) ℂ,
      (∀ l, 0 ≤ X l) ∧ (∀ l, hsSq (X l) = 1) ∧
        Third.rt (Ω * productMatrix X) = positiveLocalNorm Ω := by
  obtain ⟨X,hX,hmax⟩ := positiveTesters_compact.exists_isMaxOn
    (positiveTesters_nonempty (H := H)) (continuous_positiveScore Ω).continuousOn
  have hpos : ∀ l, 0 ≤ X l := fun l => (hX l (Set.mem_univ _)).1
  have hunit : ∀ l, hsSq (X l) = 1 := fun l => (hX l (Set.mem_univ _)).2
  refine ⟨X,hpos,hunit,le_antisymm (positiveLocalNorm_bound Ω X hpos hunit) ?_⟩
  rw [positiveLocalNorm_eq_sSup Ω hΩ]
  apply csSup_le (positiveLocalScores_nonempty Ω)
  rintro t ⟨Z,hZ,hZu,rfl⟩
  exact hmax (fun l _ => ⟨hZ l,hZu l⟩)

end Laboratories

section VectorAttainment
variable {A : Type} [Fintype A]

def unitVectors (A : Type) [Fintype A] : Set (A → ℂ) := {v | vecSq v = 1}

theorem continuous_vecSq : Continuous (vecSq (I := A)) := by
  unfold vecSq
  fun_prop

theorem unitVectors_compact : IsCompact (unitVectors A) := by
  have hb : IsCompact (Set.pi Set.univ (fun _ : A => Metric.closedBall (0 : ℂ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply hb.of_isClosed_subset (isClosed_eq continuous_vecSq continuous_const)
  intro v hv a _
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := Finset.single_le_sum (f := fun a => ‖v a‖^2)
    (fun a _ => sq_nonneg _) (mem_univ a)
  have he : (∑ a, ‖v a‖^2) = 1 := hv
  rw [he] at h
  nlinarith [norm_nonneg (v a)]

theorem unitVectors_nonempty [Nonempty A] : (unitVectors A).Nonempty := by
  classical
  let a : A := Classical.choice inferInstance
  refine ⟨fun b => if b = a then 1 else 0, ?_⟩
  change (∑ b, ‖if b = a then (1:ℂ) else 0‖^2) = 1
  have he (b : A) : ‖if b = a then (1:ℂ) else 0‖^2 = if b=a then 1 else 0 := by
    split_ifs <;> norm_num
  simp only [he, Finset.sum_ite_eq', mem_univ, if_true]

variable {L : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)]

def normalizedVectors (H : L → Type) [∀ l, Fintype (H l)] :
    Set (∀ l, H l → ℂ) := Set.pi Set.univ (fun l => unitVectors (H l))

omit [Fintype L] [DecidableEq L] in
theorem normalizedVectors_compact : IsCompact (normalizedVectors H) :=
  isCompact_univ_pi fun _ => unitVectors_compact

omit [Fintype L] [DecidableEq L] in
theorem normalizedVectors_nonempty [∀ l, Nonempty (H l)] :
    (normalizedVectors H).Nonempty := by
  choose x hx using fun l => unitVectors_nonempty (A := H l)
  exact ⟨x, fun l _ => hx l⟩

theorem continuous_productScore (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    Continuous (fun x : ∀ l, H l → ℂ => qform Y (productVector x)) := by
  unfold qform productVector
  fun_prop

omit [DecidableEq L] in
theorem productPureStates_compact : IsCompact (productPureStates (H := H)) := by
  have hc : Continuous (fun x : ∀ l, H l → ℂ => rankOne (productVector x)) := by
    unfold rankOne productVector
    fun_prop
  have he : productPureStates (H := H) =
      (fun x => rankOne (productVector x)) '' normalizedVectors H := by
    ext ρ
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,fun l _ => hx l,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,fun l => hx l (Set.mem_univ _),rfl⟩
  rw [he]
  exact normalizedVectors_compact.image hc

omit [DecidableEq L] in
theorem separableStates_compact : IsCompact (separableStates (H := H)) :=
  RepetitionConvex.isCompact_convexHull productPureStates_compact

/-- The actual product-state support of a positive score is attained. -/
theorem support_attained [∀ l, Nonempty (H l)]
    (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hY : 0 ≤ Y) :
    ∃ x : ∀ l, H l → ℂ, (∀ l, vecSq (x l) = 1) ∧
      qform Y (productVector x) = support Y := by
  obtain ⟨x,hx,hmax⟩ := normalizedVectors_compact.exists_isMaxOn
    (normalizedVectors_nonempty (H := H)) (continuous_productScore Y).continuousOn
  have hu : ∀ l, vecSq (x l) = 1 := fun l => hx l (Set.mem_univ _)
  refine ⟨x,hu,le_antisymm (support_bound Y x hu) ?_⟩
  apply csSup_le (Set.insert_nonempty _ _)
  rintro t (rfl | ⟨z,hz,rfl⟩)
  · exact qform_nonneg Y hY _
  · exact hmax (fun l _ => hz l)

end VectorAttainment
end Extensions.RepetitionAttainment
