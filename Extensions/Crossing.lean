import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Components of the crossed seven-site calculation. We prove the
dimension loss on restriction by double counting an annihilator, the
common charge inequality for two independent difference spaces, and
the final upper and lower resource arithmetic. The passage from an edge
assignment to the specific physical ports is a written argument. -/
namespace Extensions.Crossing
open LinearMap Module
noncomputable section

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Restricting an alternating form loses at most twice the codimension
after adding the radical to the retained subspace. -/
theorem rank_loss (B : LinearMap.BilinForm K V) (alt : B.IsAlt) (S : Submodule K V) :
    finrank K B.range + 2 * finrank K (S ⊔ B.ker : Submodule K V) ≤
      finrank K (B.restrict S).range + 2 * finrank K V := by
  let L := (B.restrict S).ker
  let f : L →ₗ[K] Dual K V := LinearMap.comp B (S.subtype.comp L.subtype)
  have incl : f.range ≤ (S ⊔ B.ker).dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    obtain ⟨s,hs,r,hr,rfl⟩ := Submodule.mem_sup.mp hv
    change B (x.val.val) (s+r) = 0
    rw [map_add]
    have a : B x.val.val s = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) (⟨s,hs⟩ : S)
    have b : B x.val.val r = 0 := by
      rw [← alt.neg_eq, LinearMap.mem_ker.mp hr]
      simp
    rw [a,b,add_zero]
  let g : f.ker →ₗ[K] V :=
    S.subtype.comp (L.subtype.comp f.ker.subtype)
  have inj : Function.Injective g := S.subtype_injective.comp
    (L.subtype_injective.comp f.ker.subtype_injective)
  have small : g.range ≤ S ⊓ B.ker := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val.val.property, show B (g x) = 0 from (show f x.val = 0 from x.property)⟩
  have b := Submodule.finrank_mono small
  rw [LinearMap.finrank_range_of_inj inj] at b
  have r := Submodule.finrank_mono incl
  have total := Subspace.finrank_add_finrank_dualAnnihilator_eq (S ⊔ B.ker : Submodule K V)
  have joined := Submodule.finrank_sup_add_finrank_inf_eq S B.ker
  have rb := B.finrank_range_add_finrank_ker
  have rs := (B.restrict S).finrank_range_add_finrank_ker
  have rf := f.finrank_range_add_finrank_ker
  change finrank K f.range + finrank K f.ker = finrank K (B.restrict S).ker at rf
  omega

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
  [FiniteDimensional K E] [FiniteDimensional K F]

/-- Two independent spaces of differences drawing on the same pair of
images must be charged together. Dimensions of overlaps need not add. -/
theorem combined (e : E →ₗ[K] V) (f : F →ₗ[K] V) (S T : Submodule K V)
    (separate : Function.Injective (e.coprod f))
    (ce : ∀ x, e x ∈ S ⊔ T) (cf : ∀ x, f x ∈ S ⊔ T) :
    finrank K E + finrank K F ≤ finrank K S + finrank K T := by
  have small : (e.coprod f).range ≤ S ⊔ T := by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact (S ⊔ T : Submodule K V).add_mem (ce x) (cf y)
  have h := Submodule.finrank_mono small
  rw [LinearMap.finrank_range_of_inj separate,Module.finrank_prod] at h
  have e := Submodule.finrank_sup_add_finrank_inf_eq S T
  omega

end

/-- Linear implication at arbitrary capacity w of the p-q bundle. -/
theorem obstruction (b w k e j hW hL a0 a2 a3 a5 q2 dl dr cB cC : ℝ)
    (qw : 0 ≤ q2) (ew : 0 ≤ e)
    (pair : 2*b-2*(4*b-k)+q2+e ≤ hW)
    (triple : 5*b-w-3*(4*b-k)+j ≤ hL)
    (overlap : cB+cC ≤ e+j)
    (left : a5+hW-cC ≤ dl) (right : a2+hW-cB ≤ dr)
    (logical : hL ≤ k-dr+a0+a5+a3-dl)
    (ports : a3-a2 ≤ q2) (cap : a0 ≤ 2*b) :
    6*k ≤ 21*b+w := by
  linarith

/-- The internal link use of one to four copies in the tree regime. -/
theorem split_use (n a b c e f : ℕ)
    (copies : a+b+c=n-1) (bsmall : b ≤ 1) (csmall : c ≤ 1)
    (first : e + c = n-1) (second : f + b = n-1) :
    b+c+e+f = 2*(n-1) ∧ e ≤ 1+a ∧ f ≤ 1+a := by
  omega

/-- The large-demand allocation gives exactly k bits within the
budget, consuming whole triangles and whole four-copy tree plans. -/
theorem mixed (b w k : ℕ) (large : 15*b ≤ 4*k) (cap : k ≤ 4*b)
    (fits : 6*k ≤ 21*b+w) :
    let d := 4*b-k
    let a := b-4*d
    a+4*d=b ∧ 4*a+15*d=k ∧ 3*a+6*d ≤ w := by
  dsimp only
  omega

end
end Extensions.Crossing
