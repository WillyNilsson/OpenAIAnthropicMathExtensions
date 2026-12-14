import Extensions.StarFactor

/-! Graph entropy in the stable-set formulation on the actual
positive support of a finite table. Two cells are adjacent when
they differ in both coordinates. -/
namespace Extensions.StarGraph
open Finset StarEntropy StarMeasure StarFactor
noncomputable section

variable {D : Type}

/-- An independent set in the disjointness graph on occupied cells. -/
def stable (p : D × D → ℝ) (s : Set (D × D)) :=
  (∀ e ∈ s, p e ≠ 0) ∧ ∀ e ∈ s, ∀ f ∈ s, e.1 = f.1 ∨ e.2 = f.2

def attached (v : D ⊕ D) (e : D × D) : Prop :=
  match v with
  | .inl i => e.1=i
  | .inr j => e.2=j

def starSet (p : D × D → ℝ) (v : D ⊕ D) := {e | p e ≠ 0 ∧ attached v e}

theorem stable_star (p : D × D → ℝ) (v) : stable p (starSet p v) := by
  refine ⟨fun _ h => h.1,?_⟩
  intro e he f hf
  cases v with
  | inl i => exact Or.inl (Eq.trans he.2 (Eq.symm hf.2))
  | inr j => exact Or.inr (Eq.trans he.2 (Eq.symm hf.2))

theorem contained [Nonempty D] {p : D × D → ℝ} {s : Set (D × D)} (hs : stable p s) :
    ∃ v, s ⊆ starSet p v := by
  classical
  by_cases ne : s.Nonempty
  · obtain ⟨e,he⟩ := ne
    by_cases row : ∀ f ∈ s, f.1=e.1
    · exact ⟨.inl e.1,fun f hf => ⟨hs.1 f hf,row f hf⟩⟩
    push Not at row
    obtain ⟨f,hf,other⟩ := row
    have same := (hs.2 f hf e he).resolve_left other
    refine ⟨.inr e.2,?_⟩
    intro g hg
    refine ⟨hs.1 g hg,?_⟩
    change g.2=e.2
    rcases hs.2 g hg e he with a|a
    · exact ((hs.2 g hg f hf).resolve_left (fun q => other (q.symm.trans a))).trans same
    exact a
  obtain ⟨d⟩ := ‹Nonempty D›
  exact ⟨.inl d,fun _ h => (ne ⟨_,h⟩).elim⟩

def indicators (p : D × D → ℝ) : Set (D × D → ℝ) :=
  {u | ∃ s, stable p s ∧ u = s.indicator (fun _ => 1)}

def packing (p : D × D → ℝ) := convexHull ℝ (indicators p)

variable [Fintype D]

def costs (p : D × D → ℝ) : Set ℝ :=
  {h | ∃ u ∈ packing p, (∀ e, p e ≠ 0 → 0 < u e) ∧ h = ent p u}

theorem support_price {x y : D → ℝ} (p : D × D → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (one : (∑ i, x i) + (∑ j, y j) = 1) :
    ∃ u ∈ packing p, ∀ e, p e ≠ 0 → u e = bill x y e := by
  classical
  let w := Sum.elim x y
  let a := fun v => (starSet p v).indicator (fun _ => (1:ℝ))
  have nw : ∀ v, 0 ≤ w v := by rintro (i|j); exact hx i; exact hy j
  have sw : (∑ v, w v) = 1 := by simpa [w,Fintype.sum_sum_type] using one
  have ia (v) : a v ∈ indicators p := ⟨_,stable_star p v,rfl⟩
  refine ⟨_,mem_convexHull_of_exists_fintype w a nw sw ia rfl,?_⟩
  intro e pe
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fintype.sum_sum_type,
    w,a,Set.indicator,starSet,attached,pe,mul_ite,bill]

theorem price_of_support [Nonempty D] {p : D × D → ℝ} {u : D × D → ℝ}
    (hu : u ∈ packing p) :
    ∃ x y : D → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) ∧
    (∑ i, x i) + (∑ j, y j) = 1 ∧ ∀ e, u e ≤ bill x y e := by
  classical
  obtain ⟨J,inst,w,t,nn,total,hmem,eq⟩ := mem_convexHull_iff_exists_fintype.mp hu
  have pick (i : J) : ∃ v, ∀ e, t i e ≤ (starSet p v).indicator (fun _ => (1:ℝ)) e := by
    obtain ⟨s,hs,r⟩ := hmem i
    obtain ⟨v,hv⟩ := contained hs
    refine ⟨v,?_⟩
    intro e
    by_cases h : e ∈ s
    · simp [r,h,hv h]
    rw [r,Set.indicator_of_notMem h]
    by_cases h' : e ∈ starSet p v <;> simp [h']
  choose v hv using pick
  let z (a : D ⊕ D) := ∑ i, if v i = a then w i else 0
  have n (a) : 0 ≤ z a := by
    refine sum_nonneg ?_
    intro i _
    split
    · exact nn i
    exact le_rfl
  have o : (∑ a, z a) = 1 := by
    unfold z
    rw [sum_comm]
    simpa using total
  refine ⟨z ∘ Sum.inl,z ∘ Sum.inr,fun _ => n _,fun _ => n _,?_,?_⟩
  · simpa only [Fintype.sum_sum_type,Function.comp_apply] using o
  intro e
  rw [← eq,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,bill,Function.comp_apply,z,← sum_add_distrib]
  refine sum_le_sum ?_
  intro i _
  refine (mul_le_mul_of_nonneg_left (hv i e) (nn i)).trans ?_
  cases v i with
  | inl a =>
    by_cases h : e.1=a
    · subst a
      simp only [starSet,Set.indicator,Set.mem_ofPred_eq,attached]
      split <;> simp [nn i]
    simp [starSet,Set.indicator,attached,h,Ne.symm h]
  | inr b =>
    by_cases h : e.2=b
    · subst b
      simp only [starSet,Set.indicator,Set.mem_ofPred_eq,attached]
      split <;> simp [nn i]
    simp [starSet,Set.indicator,attached,h,Ne.symm h]

/-- The value on the stable-set polytope of the disjointness graph
equals the greatest mean Schmidt entropy over pure ensembles realizing
the given diagonal density matrix. Neither optimum is assumed. -/
theorem graph_entropy_assistance [DecidableEq D] [Nonempty D]
    {p : D × D → ℝ} (hp : ∀ e, 0 ≤ p e) (one : (∑ e, p e) = 1) :
    ∃ h, IsGreatest (scores p) h ∧ IsLeast (costs p) h := by
  obtain ⟨h,hs,hh,lo⟩ := diagonal_assistance hp one
  refine ⟨h,hs,?_,?_⟩
  · obtain ⟨x,y,hx,hy,b,supp,e⟩ := hh
    obtain ⟨u,hu,eq⟩ := support_price p hx hy b
    refine ⟨u,hu,fun j hj => (eq j hj).symm ▸ supp j hj,?_⟩
    rw [e]
    unfold ent
    congr 1
    refine sum_congr rfl ?_
    intro j _
    by_cases q : p j=0
    · simp [q]
    rw [eq j q]
  rintro h' ⟨u,hu,supp,rfl⟩
  obtain ⟨x,y,hx,hy,b,le⟩ := price_of_support hu
  have pos (j) (q : p j ≠ 0) : 0 < bill x y j := (supp j q).trans_le (le j)
  refine (lo ⟨x,y,hx,hy,b,pos,rfl⟩).trans ?_
  unfold ent
  rw [neg_le_neg_iff]
  refine sum_le_sum ?_
  intro j _
  by_cases q : p j=0
  · simp [q]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (supp j q) (le j)) (hp j)
end
end Extensions.StarGraph
