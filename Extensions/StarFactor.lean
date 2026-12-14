import Mathlib.Tactic.LinearCombination
import Extensions.StarMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.StdSimplex

/-! A diagonal probability table factors into the entrywise product
of a doubly stochastic matrix and a sum of endpoint prices.
The two factors certify the optimum over finite pure ensembles. -/
namespace Extensions.StarFactor
open Finset Filter Topology StarEntropy StarMeasure
noncomputable section

variable {D : Type} [Fintype D]

abbrev Price (D : Type) := D ⊕ D → ℝ

def val (w : Price D) (e : D × D) := w (.inl e.1) + w (.inr e.2)
def gain (p : D × D → ℝ) (w : Price D) := ∏ e, val w e ^ (p e)

theorem val_nn {w : Price D} (h : w ∈ stdSimplex ℝ (D ⊕ D)) (e : D × D) : 0 ≤ val w e :=
  add_nonneg (h.1 _) (h.1 _)

theorem maximum [Nonempty D] {p : D × D → ℝ} (hp : ∀ e, 0 ≤ p e) :
    ∃ w ∈ stdSimplex ℝ (D ⊕ D), IsMaxOn (gain p) (stdSimplex ℝ (D ⊕ D)) w ∧
      ∀ e, p e ≠ 0 → 0 < val w e := by
  let c : ℝ := (Fintype.card (D ⊕ D) : ℝ)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have h : (fun _ => c) ∈ stdSimplex ℝ (D ⊕ D) := by
    refine ⟨fun _ => hc.le,?_⟩
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hc' : 0 < gain p (fun _ => c) :=
    prod_pos fun _ _ => Real.rpow_pos_of_pos (add_pos hc hc) _
  have g : Continuous (gain p) := by
    unfold gain
    exact continuous_finsetProd _ fun e _ =>
      (show Continuous (fun w : Price D => val w e) by unfold val; fun_prop).rpow_const
          (fun _ => Or.inr (hp e))
  obtain ⟨w,hw,best⟩ := (isCompact_stdSimplex ℝ (D ⊕ D)).exists_isMaxOn
    ⟨_,h⟩ g.continuousOn
  refine ⟨w,hw,best,?_⟩
  intro e he
  refine lt_of_le_of_ne (val_nn hw e) ?_
  intro h0
  have pos := hc'.trans_le (best h)
  have zero : gain p w = 0 := prod_eq_zero (mem_univ e) (by rw [← h0,Real.zero_rpow he])
  exact pos.ne zero.symm

theorem log_gain {p : D × D → ℝ} {w : Price D}
    (h : ∀ e, p e ≠ 0 → 0 < val w e) :
    0 < gain p w ∧ Real.log (gain p w) = ∑ e, p e * Real.log (val w e) := by
  have nn (e) : 0 < val w e ^ p e := by
    by_cases pe : p e = 0
    · simp [pe]
    exact Real.rpow_pos_of_pos (h e pe) _
  refine ⟨prod_pos (fun i _ => nn i),?_⟩
  unfold gain
  rw [Real.log_prod (fun i _ => (nn i).ne')]
  apply sum_congr rfl
  intro e _
  by_cases pe : p e = 0
  · simp [pe]
  exact Real.log_rpow (h e pe) _

theorem right_max {f : ℝ → ℝ} {c : ℝ} (d : HasDerivAt f c 0)
    (maxi : ∀ t, 0 < t → t < 1 → f t ≤ f 0) : c ≤ 0 := by
  by_contra! h
  have ev := d.tendsto_slope_zero_right.eventually_const_lt h
  have e : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 1 :=
    (nhdsGT_basis_of_exists_gt ⟨1,zero_lt_one⟩).mem_of_mem zero_lt_one
  obtain ⟨t,ht,hu⟩ := (e.and ev).exists
  rw [zero_add,smul_eq_mul] at hu
  exact hu.not_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht.1).le
    (sub_nonpos.mpr (maxi t ht.1 ht.2)))

def arc (w v : Price D) (t : ℝ) : Price D := (1-t) • w + t • v
def potential (p : D × D → ℝ) (w v : Price D) (t : ℝ) :=
  ∑ e, p e * Real.log (val (arc w v t) e)

omit [Fintype D] in
theorem arc_val (w v : Price D) (t : ℝ) (e : D × D) :
    val (arc w v t) e = val w e + t * (val v e - val w e) := by
  simp only [val,arc,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem price_test {p : D × D → ℝ} (one : (∑ e, p e) = 1)
    {w v : Price D} (hw : w ∈ stdSimplex ℝ (D ⊕ D))
    (best : IsMaxOn (gain p) (stdSimplex ℝ (D ⊕ D)) w)
    (supp : ∀ e, p e ≠ 0 → 0 < val w e) (hv : v ∈ stdSimplex ℝ (D ⊕ D)) :
    (∑ e, (p e / val w e) * val v e) ≤ 1 := by
  have der : HasDerivAt (potential p w v)
      (∑ e, ((p e / val w e) * val v e - p e)) 0 := by
    unfold potential
    refine HasDerivAt.fun_sum ?_
    intro e _
    by_cases pe : p e = 0
    · simp [pe,hasDerivAt_const]
    have ww := (supp e pe).ne'
    simp_rw [arc_val]
    have g := ((hasDerivAt_id' (0:ℝ)).mul_const (val v e-val w e)).const_add (val w e)
    have h := (g.log (by simpa using ww)).const_mul (p e)
    have slope : p e / val w e * val v e - p e =
        p e * ((val v e-val w e)/val w e) := by
      field_simp
    rw [slope]
    simpa only [zero_mul,add_zero,one_mul] using h
  have bound (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      potential p w v t ≤ potential p w v 0 := by
    have inS : arc w v t ∈ stdSimplex ℝ (D ⊕ D) :=
      convex_stdSimplex ℝ _ hw hv (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel _ _)
    have h (e) (pe : p e ≠ 0) : 0 < val (arc w v t) e := by
      rw [arc_val,show val w e + t*(val v e-val w e) =
        (1-t)*val w e+t*val v e by ring]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') (supp e pe))
        (mul_nonneg ht.le (val_nn hv e))
    have l := Real.log_le_log (log_gain h).1 (best inS)
    rw [(log_gain h).2,(log_gain supp).2] at l
    simpa [potential,show arc w v 0 = w by simp [arc]] using l
  have u := right_max der bound
  rw [sum_sub_distrib,one,sub_nonpos] at u
  exact u

variable [DecidableEq D]

def unitCost (i : D ⊕ D) : Price D := fun j => if i=j then 1 else 0

theorem unit_in (i : D ⊕ D) : unitCost i ∈ stdSimplex ℝ (D ⊕ D) := by
  constructor
  · intro j
    unfold unitCost
    split <;> simp
  simp [unitCost]

theorem substochastic [Nonempty D] {p : D × D → ℝ} (hp : ∀ e, 0 ≤ p e)
    (one : (∑ e, p e) = 1) :
    ∃ (x y : D → ℝ) (r : D → D → ℝ),
      (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) ∧
      (∑ i, x i) + (∑ j, y j) = 1 ∧ (∀ i j, 0 ≤ r i j) ∧
      (∀ i, (∑ j, r i j) ≤ 1) ∧ (∀ j, (∑ i, r i j) ≤ 1) ∧
      ∀ e, p e = r e.1 e.2 * bill x y e := by
  obtain ⟨w,hw,best,supp⟩ := maximum hp
  let r (i j : D) := p (i,j) / val w (i,j)
  refine ⟨w ∘ Sum.inl,w ∘ Sum.inr,r,fun _ => hw.1 _,fun _ => hw.1 _,?_,
          fun i j => div_nonneg (hp _) (val_nn hw _),?_,?_,?_⟩
  · simpa only [Fintype.sum_sum_type,Function.comp_apply] using hw.2
  · intro i
    have q := price_test one hw best supp (unit_in (.inl i))
    rw [Fintype.sum_prod_type] at q
    simpa [val,unitCost,r,mul_ite] using q
  · intro j
    have q := price_test one hw best supp (unit_in (.inr j))
    rw [Fintype.sum_prod_type] at q
    simpa [val,unitCost,r,mul_ite] using q
  intro e
  change p e = (p e / val w e) * val w e
  by_cases pe : p e = 0
  · simp [pe]
  exact (div_mul_cancel₀ _ (supp e pe).ne').symm

def missing (r : D → D → ℝ) (i : D) := 1 - ∑ j, r i j
def other (r : D → D → ℝ) (j : D) := 1 - ∑ i, r i j

omit [DecidableEq D] in
theorem slack_equal (r : D → D → ℝ) :
    (∑ i, missing r i) = ∑ j, other r j := by
  unfold missing other
  rw [sum_sub_distrib,sum_sub_distrib,sum_comm (f:=r)]

omit [DecidableEq D] in
theorem no_cost_on_slack {p : D × D → ℝ} (one : (∑ e, p e) = 1)
    {x y : D → ℝ} {r : D → D → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (budget : (∑ i, x i) + (∑ j, y j) = 1)
    (hr : ∀ i, 0 ≤ missing r i) (hc : ∀ j, 0 ≤ other r j)
    (info : ∀ e, p e = r e.1 e.2 * bill x y e) :
    (∀ i, missing r i * x i = 0) ∧ (∀ j, other r j * y j = 0) := by
  have a : (∑ e, p e) = (∑ i, (∑ j, r i j) * x i) + ∑ j, (∑ i, r i j) * y j := by
    rw [Fintype.sum_prod_type]
    simp_rw [info,bill,mul_add,sum_add_distrib,Finset.sum_mul]
    congr 1
    rw [sum_comm]
  have z : (∑ i, missing r i*x i) + (∑ j, other r j*y j) = 0 := by
    simp only [missing,other,sub_mul,one_mul,sum_sub_distrib]
    linarith
  have left (i) := mul_nonneg (hr i) (hx i)
  have right (j) := mul_nonneg (hc j) (hy j)
  have r1 := sum_nonneg (s:=univ) (fun i _ => left i)
  have r2 := sum_nonneg (s:=univ) (fun j _ => right j)
  constructor
  · intro i
    have e := single_le_sum (s:=univ) (fun k _ => left k) (mem_univ i)
    linarith [left i]
  intro j
  have e := single_le_sum (s:=univ) (fun k _ => right k) (mem_univ j)
  linarith [right j]

omit [DecidableEq D] in
theorem fill_sum {u v : D → ℝ} (hu : ∀ i, 0 ≤ u i)
    (bal : (∑ i, u i) = ∑ j, v j) (i : D) :
    (∑ j, u i * v j / (∑ a, u a)) = u i := by
  rw [← sum_div,← mul_sum,← bal]
  by_cases h : (∑ a, u a) = 0
  · have z := single_le_sum (s:=univ) (fun k _ => hu k) (mem_univ i)
    have ui := le_antisymm (z.trans_eq h) (hu i)
    simp [ui]
  exact mul_div_cancel_right₀ _ h

/-- Fill the deficits without changing the table. -/
theorem fill {p : D × D → ℝ} (one : (∑ e, p e) = 1)
    {x y : D → ℝ} {r : D → D → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (budget : (∑ i, x i) + (∑ j, y j) = 1)
    (nn : ∀ i j, 0 ≤ r i j)
    (h1 : ∀ i, (∑ j, r i j) ≤ 1) (h2 : ∀ j, (∑ i, r i j) ≤ 1)
    (info : ∀ e, p e = r e.1 e.2 * bill x y e) :
    ∃ M ∈ doublyStochastic ℝ D, ∀ e, p e = M e.1 e.2 * bill x y e := by
  have hr (i) : 0 ≤ missing r i := sub_nonneg.mpr (h1 i)
  have hc (j) : 0 ≤ other r j := sub_nonneg.mpr (h2 j)
  obtain ⟨lx,ly⟩ := no_cost_on_slack one hx hy budget hr hc info
  let b := ∑ i, missing r i
  have hb : 0 ≤ b := sum_nonneg (fun i _ => hr i)
  let M := Matrix.of fun i j => r i j + missing r i * other r j / b
  refine ⟨M,mem_doublyStochastic_iff_sum.mpr ⟨?_,?_,?_⟩,?_⟩
  · intro i j
    exact add_nonneg (nn i j) (div_nonneg (mul_nonneg (hr i) (hc j)) hb)
  · intro i
    simp only [M,Matrix.of_apply,sum_add_distrib]
    rw [fill_sum hr (slack_equal r),missing,add_sub_cancel]
  · intro j
    simp only [M,Matrix.of_apply,sum_add_distrib]
    have eq (i) : missing r i * other r j / b =
        other r j * missing r i / (∑ a, other r a) := by
      rw [mul_comm,← slack_equal]
    simp_rw [eq]
    rw [fill_sum hc (slack_equal r).symm,other,add_sub_cancel]
  intro e
  rw [info]
  simp only [M,Matrix.of_apply,add_mul]
  have z : missing r e.1 * other r e.2 * bill x y e = 0 := by
    unfold bill
    linear_combination other r e.2 * lx e.1 + missing r e.1 * ly e.2
  rw [div_mul_eq_mul_div,z,zero_div,add_zero]

def prices (p : D × D → ℝ) : Set ℝ :=
  {h | ∃ x y : D → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) ∧
    (∑ i, x i) + (∑ j, y j) = 1 ∧
    (∀ e, p e ≠ 0 → 0 < bill x y e) ∧ h = ent p (bill x y)}

/-- Every finite diagonal probability table has a finite pure ensemble
achieving the minimum endpoint-price entropy. Each coefficient vector
is normalized. The average matrix must match the specified density
matrix on every entry. Entropies on both sides use natural logs. -/
theorem diagonal_assistance [Nonempty D] {p : D × D → ℝ} (hp : ∀ e, 0 ≤ p e)
    (one : (∑ e, p e) = 1) :
    ∃ h, IsGreatest (scores p) h ∧ IsLeast (prices p) h := by
  obtain ⟨x,y,r,hx,hy,budget,nn,row,col,info⟩ := substochastic hp one
  obtain ⟨M,hm,hM⟩ := fill one hx hy budget nn row col info
  have best := certificate hx hy budget hm hM
  have supp (e) (hn : p e ≠ 0) : 0 < bill x y e := by
    refine lt_of_le_of_ne (add_nonneg (hx e.1) (hy e.2)) ?_
    intro z
    apply hn
    rw [info,show bill x y e = 0 from z.symm,mul_zero]
  refine ⟨_,best,⟨⟨x,y,hx,hy,budget,supp,rfl⟩,?_⟩⟩
  rintro h ⟨x',y',hx',hy',budget',support,rfl⟩
  exact score_bound hx' hy' budget'.le support _ best.1
end
end Extensions.StarFactor
