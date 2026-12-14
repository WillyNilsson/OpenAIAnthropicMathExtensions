import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Exact finite ensembles for compact continuous probability mixtures

The statements below connect an actual Bochner integral over a compact
parameter space to a finite convex combination in finite dimension.
The proof uses Caratheodory's theorem and an explicit fixed-size padding
construction, so no closure-only ensemble premise is introduced.
-/

noncomputable section

namespace Extensions.RepetitionConvex

open Finset MeasureTheory
open scoped Classical

section Padding

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Pad an actual finite convex combination to a larger fixed finite index. -/
theorem pad_combination {ι : Type*} [Fintype ι] {n : ℕ}
    (e : ι ↪ Fin n) (s : Set V) (hs : s.Nonempty)
    (w : ι → ℝ) (z : ι → V)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hz : ∀ i, z i ∈ s) :
    ∃ (W : Fin n → ℝ) (Z : Fin n → V),
      (∀ j, 0 ≤ W j) ∧ (∑ j, W j = 1) ∧ (∀ j, Z j ∈ s) ∧
      (∑ j, W j • Z j = ∑ i, w i • z i) := by
  obtain ⟨z0, hz0⟩ := hs
  let W : Fin n → ℝ := fun j => ∑ i, if e i = j then w i else 0
  let Z : Fin n → V := fun j => if hj : ∃ i, e i = j then z hj.choose else z0
  have hZ (i : ι) : Z (e i) = z i := by
    have he : ∃ a, e a = e i := ⟨i, rfl⟩
    dsimp only [Z]
    rw [dif_pos he]
    exact congrArg z (e.injective he.choose_spec)
  refine ⟨W, Z, ?_, ?_, ?_, ?_⟩
  · intro j
    exact Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact hw i
      · exact le_refl 0
  · simp only [W]
    rw [Finset.sum_comm]
    simpa using hsum
  · intro j
    dsimp only [Z]
    split_ifs with hj
    · exact hz _
    · exact hz0
  · simp only [W, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ite_smul, zero_smul]
    simp [hZ]

end Padding

section CompactHull

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A compact set has a compact convex hull in a finite-dimensional real space. -/
theorem isCompact_convexHull {s : Set V} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  by_cases hn : s.Nonempty
  · let n := Module.finrank ℝ V + 1
    let K : Set ((Fin n → ℝ) × (Fin n → V)) :=
      stdSimplex ℝ (Fin n) ×ˢ {z | ∀ j, z j ∈ s}
    let F : ((Fin n → ℝ) × (Fin n → V)) → V := fun q => ∑ j, q.1 j • q.2 j
    have hK : IsCompact K :=
      (isCompact_stdSimplex ℝ (Fin n)).prod (isCompact_pi_infinite fun _ => hs)
    have hF : Continuous F := by
      exact continuous_finsetSum _ (fun j _ =>
        ((continuous_apply j).comp continuous_fst).smul
          ((continuous_apply j).comp continuous_snd))
    have he : convexHull ℝ s = F '' K := by
      apply Set.Subset.antisymm
      · intro x hx
        let t := Caratheodory.minCardFinsetOfMemConvexHull hx
        have ht : (t : Set V) ⊆ s := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hx
        have ha : AffineIndependent ℝ ((↑) : t → V) :=
          Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hx
        have hxt : x ∈ convexHull ℝ (t : Set V) :=
          Caratheodory.mem_minCardFinsetOfMemConvexHull hx
        obtain ⟨w, hw, hsum, hvec⟩ := Finset.mem_convexHull'.mp hxt
        have hcard : Fintype.card t ≤ Fintype.card (Fin n) := by
          simpa only [Fintype.card_fin, n] using
            ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
        obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
        have hw' : ∀ i : t, 0 ≤ w i := fun i => hw i i.property
        have hsum' : ∑ i : t, w i = 1 := by simpa only [Finset.univ_eq_attach, Finset.sum_attach] using hsum
        have hz' : ∀ i : t, (i : V) ∈ s := fun i => ht i.property
        obtain ⟨W, Z, hW, hWsum, hZ, hWZ⟩ :=
          pad_combination e s hn (fun i : t => w i) (fun i : t => (i : V)) hw' hsum' hz'
        refine ⟨(W, Z), ⟨⟨hW, hWsum⟩, hZ⟩, ?_⟩
        change (∑ j, W j • Z j) = x
        rw [hWZ]
        exact (Finset.sum_coe_sort t (fun y : V => w y • y)).trans hvec
      · rintro x ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
        exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 hz rfl
    rw [he]
    exact hK.image hF
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, convexHull_empty]
    exact isCompact_empty

end CompactHull

section Integral

variable {A V : Type*} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {μ : Measure A} [IsProbabilityMeasure μ]

/-- A continuous compact probability mixture lies in the actual convex hull
of its range, not merely its closure. -/
theorem integral_mem_convexHull_range (f : A → V) (hf : Continuous f)
    (hi : Integrable f μ) :
    (∫ a, f a ∂μ) ∈ convexHull ℝ (Set.range f) := by
  apply (convex_convexHull ℝ (Set.range f)).integral_mem
    (isCompact_convexHull (isCompact_range hf)).isClosed
    (Filter.Eventually.of_forall (fun a => subset_convexHull ℝ (Set.range f) ⟨a, rfl⟩)) hi

/-- An exact finite ensemble of actual parameter values represents every
continuous compact probability mixture in finite dimension. -/
theorem exists_finite_integral_ensemble (f : A → V) (hf : Continuous f)
    (hi : Integrable f μ) :
    ∃ (F : Type) (_ : Fintype F) (p : F → ℝ) (a : F → A),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      (∑ j, p j • f (a j)) = ∫ x, f x ∂μ := by
  obtain ⟨F, hF, p, z, hp, hsum, hz, he⟩ :=
    mem_convexHull_iff_exists_fintype.mp (integral_mem_convexHull_range f hf hi)
  choose a ha using hz
  refine ⟨F, hF, p, a, hp, hsum, ?_⟩
  simpa only [ha] using he

end Integral

end Extensions.RepetitionConvex
