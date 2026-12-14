import Extensions.StarEntropy
import Mathlib.Analysis.Convex.Birkhoff

/-! Exact pure-ensemble entropy of assistance for a diagonal state.
The coefficient matrix in each branch is supplied in Schmidt form.
Both the off-diagonal cancellation and optimization over all such
ensembles are included. Entropies use the natural logarithm. -/
namespace Extensions.StarMeasure
open Finset ComplexConjugate StarEntropy
noncomputable section

variable {D : Type} [Fintype D] [DecidableEq D]

def scores (p : D × D → ℝ) : Set ℝ :=
  {h | ∃ (Z K : Type) (_ : Fintype Z) (_ : Fintype K) (_ : DecidableEq K)
    (w : Z → ℝ) (L : Z → D → K → ℂ) (R : Z → D → K → ℂ) (c : Z → K → ℂ),
    (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
    (∀ z, ortho (L z)) ∧ (∀ z, ortho (R z)) ∧ (∀ z, (∑ i, prob (c z) i) = 1) ∧
    (∀ e f, (∑ z, (w z : ℂ) * (conj (synthesis (joint (L z) (R z)) (c z) e) *
          synthesis (joint (L z) (R z)) (c z) f)) = if e=f then (p e : ℂ) else 0) ∧
    (∑ z, w z * ent (prob (c z)) (prob (c z))) = h}

theorem score_bound {p : D × D → ℝ} {x y : D → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (budget : (∑ i, x i) + (∑ j, y j) ≤ 1)
    (support : ∀ e, p e ≠ 0 → 0 < bill x y e) :
    ∀ h ∈ scores p, h ≤ ent p (bill x y) := by
  rintro h ⟨Z,K,iz,ik,dk,w,L,R,c,hw,one,hl,hr,hc,off,rfl⟩
  apply ensemble_upper hx hy budget support Z K iz ik dk w L R c hw one hl hr hc
  intro e
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_sum,Complex.ofReal_mul,prob,Complex.normSq_eq_conj_mul_self]
  simpa using off e e

abbrev Signs (D : Type) := D → Bool

def sign (s : Signs D) (i : D) : ℝ := if s i then 1 else -1

def flip (i : D) : Signs D ≃ Signs D where
  toFun s j := if j=i then !(s j) else s j
  invFun s j := if j=i then !(s j) else s j
  left_inv s := by ext j; by_cases h : j=i <;> simp [h]
  right_inv s := by ext j; by_cases h : j=i <;> simp [h]

theorem cancel (i j : D) (h : i ≠ j) : (∑ s : Signs D, sign s i * sign s j) = 0 := by
  let f := fun s : Signs D => sign s i * sign s j
  have inv (s : Signs D) : f (flip i s) = -f s := by
    cases t : s i <;> cases u : s j <;> simp [f,sign,flip,t,u,Ne.symm h]
  have e := (flip i).sum_comp f
  simp_rw [inv,sum_neg_distrib] at e
  change (∑ s : Signs D, f s) = 0
  linarith

def basis (σ : Equiv.Perm D) (i k : D) : ℂ := if σ k = i then 1 else 0

theorem basis_ortho (σ : Equiv.Perm D) : ortho (basis σ) := by
  intro i j
  rw [sum_eq_single (σ i)]
  · simp [basis,eq_comm]
  · intro x _ h
    simp [basis,Ne.symm h]
  · simp

theorem coefficient (σ : Equiv.Perm D) (c : D → ℂ) (e : D × D) :
    synthesis (joint (basis (Equiv.refl D)) (basis σ)) c e =
      if σ e.1 = e.2 then c e.1 else 0 := by
  unfold synthesis
  rw [sum_eq_single e.1]
  · simp [joint,basis,ite_mul]
  · intro x _ h
    simp [joint,basis,h]
  · simp

def label (q : D → ℝ) (s : Signs D) (i : D) : ℂ := ↑(sign s i * Real.sqrt (q i))

omit [Fintype D] [DecidableEq D] in
theorem label_mass {q : D → ℝ} (h : ∀ i, 0 ≤ q i) (s : Signs D) :
    prob (label q s) = q := by
  ext i
  simp only [prob,label,Complex.normSq_ofReal]
  cases e : s i <;> simp [sign,e,Real.mul_self_sqrt (h i)]

def cell (σ : Equiv.Perm D) (q : D → ℝ) (e : D × D) : ℝ :=
  if σ e.1 = e.2 then q e.1 else 0

def out (σ : Equiv.Perm D) (q : D → ℝ) (s : Signs D) :=
    synthesis (joint (basis (Equiv.refl D)) (basis σ)) (label q s)

theorem signs_mean (σ : Equiv.Perm D) {q : D → ℝ} (h : ∀ i, 0 ≤ q i)
    (e f : D × D) :
    (∑ s : Signs D, conj (out σ q s e) * out σ q s f) =
    (Fintype.card (Signs D) : ℂ) * (if e=f then (cell σ q e : ℂ) else 0) := by
  by_cases same : e = f
  · subst f
    have eq (s : Signs D) : conj (out σ q s e) * out σ q s e = (cell σ q e : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self]
      unfold out cell
      rw [coefficient]
      split
      · exact congrArg Complex.ofReal (congrFun (label_mass h s) _)
      · simp
    simp [eq,nsmul_eq_mul]
  rw [if_neg same,mul_zero]
  unfold out
  by_cases he : σ e.1 = e.2
  · by_cases hf : σ f.1 = f.2
    · have diff : e.1 ≠ f.1 := by
        intro a
        exact same (Prod.ext a (by rw [← he,← hf,a]))
      have eq (s : Signs D) :
          conj (label q s e.1) * label q s f.1 =
          ((sign s e.1 * sign s f.1 : ℝ) : ℂ) *
             ((Real.sqrt (q e.1) : ℂ) * (Real.sqrt (q f.1) : ℂ)) := by
        simp only [label,Complex.conj_ofReal,Complex.ofReal_mul,map_mul]
        ring
      simp_rw [coefficient,if_pos he,if_pos hf,eq,← sum_mul,← Complex.ofReal_sum,
        cancel _ _ diff,Complex.ofReal_zero,zero_mul]
    simp [coefficient,hf]
  simp [coefficient,he]

theorem per_weight (w : ℝ) (σ : Equiv.Perm D) {q : D → ℝ} (h : ∀ i, 0 ≤ q i)
    (e f : D × D) :
    (∑ s : Signs D, ((w / Fintype.card (Signs D) : ℝ) : ℂ) *
       (conj (out σ q s e) * out σ q s f)) =
      if e=f then ((w * cell σ q e : ℝ) : ℂ) else 0 := by
  have pos : (Fintype.card (Signs D) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← mul_sum,signs_mean σ h,Complex.ofReal_div,Complex.ofReal_natCast,← mul_assoc,
    div_mul_cancel₀ _ pos]
  split <;> simp

theorem signs_sum (w : ℝ) (D : Type) [Fintype D] [DecidableEq D] :
    (∑ _s : Signs D, w / Fintype.card (Signs D)) = w := by
  have pos : (Fintype.card (Signs D) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ pos]

theorem realize {p : D × D → ℝ} (w : Equiv.Perm D → ℝ) (q : Equiv.Perm D → D → ℝ)
    (hw : ∀ σ, 0 ≤ w σ) (one : (∑ σ, w σ) = 1)
    (nn : ∀ σ i, 0 ≤ q σ i) (unit : ∀ σ, (∑ i, q σ i) = 1)
    (h : ∀ e, (∑ σ, w σ * cell σ (q σ) e) = p e) :
    (∑ σ, w σ * ent (q σ) (q σ)) ∈ scores p := by
  let Z := Equiv.Perm D × Signs D
  refine ⟨Z,D,inferInstanceAs (Fintype (Equiv.Perm D × Signs D)),inferInstance,
    inferInstance,fun z => w z.1 / Fintype.card (Signs D),
    fun _ => basis (Equiv.refl D),fun z => basis z.1,fun z => label (q z.1) z.2,
    fun z => div_nonneg (hw _) (by positivity),?_,fun _ => basis_ortho _,
    fun _ => basis_ortho _,?_,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [signs_sum,one]
  · intro z
    rw [label_mass (nn _)]
    exact unit _
  · intro e f
    change (∑ z : Equiv.Perm D × Signs D, ((w z.1 / Fintype.card (Signs D) : ℝ) : ℂ) *
        (conj (out z.1 (q z.1) z.2 e) * out z.1 (q z.1) z.2 f)) = _
    rw [Fintype.sum_prod_type]
    simp_rw [per_weight _ _ (nn _)]
    by_cases same : e=f
    · simp only [if_pos same,← Complex.ofReal_sum,h]
    simp [same]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro σ _
  simp_rw [label_mass (nn _),← sum_mul,signs_sum]

def assigned (x y : D → ℝ) (σ : Equiv.Perm D) (i : D) : ℝ := x i + y (σ i)

theorem identity_sum (x y : D → ℝ) (σ : Equiv.Perm D) :
    ent (cell σ (assigned x y σ)) (bill x y) = ent (assigned x y σ) (assigned x y σ) := by
  unfold ent
  rw [Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  rw [sum_eq_single (σ i)]
  · simp [cell,assigned,bill]
  · intro j _ hj
    simp [cell,Ne.symm hj]
  · simp

theorem certificate {p : D × D → ℝ} {M : Matrix D D ℝ} {x y : D → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (budget : (∑ i, x i) + (∑ j, y j) = 1)
    (hm : M ∈ doublyStochastic ℝ D)
    (h : ∀ e, p e = M e.1 e.2 * bill x y e) :
    IsGreatest (scores p) (ent p (bill x y)) := by
  have supp (e) (hn : p e ≠ 0) : 0 < bill x y e := by
    refine lt_of_le_of_ne (add_nonneg (hx e.1) (hy e.2)) ?_
    intro z
    apply hn
    rw [h,show bill x y e = 0 from z.symm,mul_zero]
  refine ⟨?_,fun a ha => score_bound hx hy budget.le supp a ha⟩
  obtain ⟨w,hw,one,hmul⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hm
  let q := assigned x y
  have mix (e : D × D) : (∑ σ, w σ * cell σ (q σ) e) = p e := by
    rw [h,← hmul,Matrix.sum_apply,sum_mul]
    refine sum_congr rfl ?_
    intro σ _
    have pe : σ.permMatrix ℝ e.1 e.2 = if σ e.1=e.2 then 1 else 0 := by
      simp [Equiv.toPEquiv_apply,eq_comm]
    rw [Matrix.smul_apply,smul_eq_mul,pe]
    by_cases g : σ e.1=e.2
    · simp [g,cell,q,assigned,bill]
    simp [g,cell]
  have nn (σ i) : 0 ≤ q σ i := add_nonneg (hx i) (hy _)
  have total (σ) : (∑ i, q σ i) = 1 := by
    unfold q assigned
    rw [sum_add_distrib,Equiv.sum_comp σ y,budget]
  have eq := weighted_log (fun σ => cell σ (q σ)) w (bill x y) mix
  simp_rw [q,identity_sum] at eq
  rw [← eq]
  exact realize w q hw one nn total mix
end
end Extensions.StarMeasure
