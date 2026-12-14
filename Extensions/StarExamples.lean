import Extensions.StarFactor
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! Two entropy values from the original entanglement of assistance
examples. Scores here are measured in nats. Divide by log 2 for bits. -/
namespace Extensions.StarExamples
open Finset StarEntropy StarMeasure
noncomputable section

def binary (t : ℝ) := -(t*Real.log t + (1-t)*Real.log (1-t))

def table (t a b : ℝ) (e : Fin 2 × Fin 2) : ℝ :=
  if e.1=0 then (if e.2=0 then t*a else (1-t)*b)
  else (if e.2=0 then (1-t)*(1-b) else t*(1-a))

/-- The diagonal two-qubit formula, with arbitrary probabilities on
the two diagonals, including zero total mass on either one. -/
theorem qubit (t a b : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (scores (table t a b)) (t*binary a+(1-t)*binary b) := by
  let x : Fin 2 → ℝ := ![a*b,(1-a)*(1-b)]
  let y : Fin 2 → ℝ := ![a*(1-b),b*(1-a)]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i=j then t else 1-t
  have hx (i) : 0 ≤ x i := by
    fin_cases i
    · exact mul_nonneg ha.1 hb.1
    exact mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
  have hy (j) : 0 ≤ y j := by
    fin_cases j
    · exact mul_nonneg ha.1 (sub_nonneg.mpr hb.2)
    exact mul_nonneg hb.1 (sub_nonneg.mpr ha.2)
  have cost : (∑ i, x i) + (∑ j, y j) = 1 := by
    simp [Fin.sum_univ_succ,x,y]
    ring
  have hm : M ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_,?_,?_⟩
    · intro i j
      change 0 ≤ if i=j then t else 1-t
      split
      · exact ht.1
      exact sub_nonneg.mpr ht.2
    · intro i
      fin_cases i <;> simp [M,Fin.sum_univ_succ]
    intro j
    fin_cases j <;> simp [M,Fin.sum_univ_succ]
  let q : Fin 2 × Fin 2 → ℝ := fun e =>
    if e.1=0 then (if e.2=0 then a else b) else (if e.2=0 then 1-b else 1-a)
  have eq : bill x y = q := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [x,y,bill,q] <;> ring
  have rel (e : Fin 2 × Fin 2) : table t a b e = M e.1 e.2 * bill x y e := by
    rw [eq]
    obtain ⟨i,j⟩ := e
    fin_cases i <;> fin_cases j <;> simp [table,M,q]
  have h := certificate hx hy cost hm rel
  rw [eq] at h
  have val : ent (table t a b) q = t*binary a+(1-t)*binary b := by
    simp [ent,Fintype.sum_prod_type,Fin.sum_univ_succ,table,q,binary]
    ring
  rwa [val] at h

/-- The diagonal of two copies of diag(1/3,1/3,1/3,0) after bringing
each terminal's registers together. Words are in binary order. -/
def doubleLaw (e : Fin 4 × Fin 4) : ℝ :=
  if e.1=0 ∨ e.2=0 ∨ (e.1=1 ∧ e.2=2) ∨ (e.1=2 ∧ e.2=1) then 1/9 else 0

def a : ℝ := (1+2*Real.sqrt 7)/18
def b : ℝ := (4-Real.sqrt 7)/18
def price : Fin 4 → ℝ := ![a,b,b,0]

def rest : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := (2*Real.sqrt 7-1)/27
  let s := (5-Real.sqrt 7)/9
  let t := (4+Real.sqrt 7)/9
  Matrix.of ![![r,s,s,2*r],![s,0,t,0],![s,t,0,0],![2*r,0,0,1-2*r]]

theorem radical : 2 ≤ Real.sqrt 7 ∧ Real.sqrt 7 ≤ 3 := by
  constructor <;> nlinarith [Real.sqrt_nonneg (7:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]

theorem prices : (∀ i, 0 ≤ price i) ∧ (∑ i, price i) + (∑ j, price j) = 1 := by
  constructor
  · intro i
    fin_cases i <;> simp [price,a,b] <;> linarith [radical.1,radical.2]
  simp [price,Fin.sum_univ_succ,a,b]
  ring

set_option maxHeartbeats 600000 in
theorem feasible_rest : rest ∈ doublyStochastic ℝ (Fin 4) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [rest] <;> linarith [radical.1,radical.2]
  · intro i
    fin_cases i <;> simp [rest,Fin.sum_univ_succ] <;> ring
  intro j
  fin_cases j <;> simp [rest,Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 600000 in
theorem distribution (e) : doubleLaw e = rest e.1 e.2 * bill price price e := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  obtain ⟨i,j⟩ := e
  fin_cases i <;> fin_cases j <;> simp [doubleLaw,rest,bill,price,a,b] <;> nlinarith only [sq]

/-- The upper and lower bounds coincide on the two-copy example. -/
theorem two_copies :
    IsGreatest (scores doubleLaw)
      (-(Real.log (2*a) + 4*Real.log (a+b) + 2*Real.log a + 2*Real.log (2*b))/9) := by
  have h := certificate prices.1 prices.1 prices.2 feasible_rest distribution
  have eq : ent doubleLaw (bill price price) =
      -(Real.log (2*a) + 4*Real.log (a+b) + 2*Real.log a + 2*Real.log (2*b))/9 := by
    simp [ent,Fintype.sum_prod_type,Fin.sum_univ_succ,doubleLaw,bill,price,
      ← two_mul,show b+a=a+b by ring]
    ring
  rwa [eq] at h

def singleLaw (i j : ℕ) : ℝ := if i=1 ∧ j=1 then 0 else 1/3

theorem product_law (e : Fin 4 × Fin 4) :
    doubleLaw e = singleLaw (e.1.val / 2) (e.2.val / 2) *
                  singleLaw (e.1.val % 2) (e.2.val % 2) := by
  obtain ⟨i,j⟩ := e
  fin_cases i <;> fin_cases j <;> norm_num [doubleLaw,singleLaw] <;> decide

theorem split_mass {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x/(x+y) ∈ Set.Icc (0:ℝ) 1 ∧ (x+y)*(x/(x+y))=x ∧ (x+y)*(1-x/(x+y))=y := by
  have h : 0 ≤ x+y := add_nonneg hx hy
  rcases h.eq_or_lt with e|e
  · have u : x=0 := by linarith
    have v : y=0 := by linarith
    simp [u,v]
  have z := mul_div_cancel₀ x e.ne'
  exact ⟨⟨div_nonneg hx h, (div_le_one e).mpr (by linarith)⟩,z,
    by rw [mul_sub,mul_one,z]; ring⟩

theorem all_qubits (p : Fin 2 × Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) (one : (∑ i, p i) = 1) :
    IsGreatest (scores p)
      ((p (0,0)+p (1,1)) * binary (p (0,0)/(p (0,0)+p (1,1))) +
       (p (0,1)+p (1,0)) * binary (p (0,1)/(p (0,1)+p (1,0)))) := by
  let t := p (0,0)+p (1,1)
  have f : 1-t = p (0,1)+p (1,0) := by
    simp [Fintype.sum_prod_type,Fin.sum_univ_succ] at one
    unfold t
    linarith
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨add_nonneg (hp _) (hp _),by linarith [hp (0,1),hp (1,0)]⟩
  obtain ⟨ha,aa,ad⟩ := split_mass (hp (0,0)) (hp (1,1))
  obtain ⟨hb,ab,ac⟩ := split_mass (hp (0,1)) (hp (1,0))
  have g := qubit t _ _ ht ha hb
  have eq : table t (p (0,0)/(p (0,0)+p (1,1))) (p (0,1)/(p (0,1)+p (1,0))) = p := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [table,f]
    · exact aa
    · exact ab
    · exact ac
    · exact ad
  rw [eq,f] at g
  exact g

/- The four squared amplitudes and the two mixing weights, in the
order of Eq. (27) of the 1998 preprint. The statement below compares
the resulting symbolic entropy, with no numerical approximation. -/
def base : ℝ := 5 + Real.sqrt 7
def A2 : ℝ := (6-24/base)⁻¹
def B2 : ℝ := (9-18/base)⁻¹
def C2 : ℝ := base/18
def D2 : ℝ := (3-12/base)⁻¹
def w₁ : ℝ := 1/6-2/(3*base)
def w₂ : ℝ := 2/(3*base)
def h (x : ℝ) := -x*Real.log x

def published : ℝ :=
  4*w₁*(2*h A2+2*h B2) + 2*w₁*(h D2+2*h B2) + 6*w₂*(2*h C2+h B2)

theorem entries : A2=a ∧ B2=2*b ∧ C2=a+b ∧ D2=2*a := by
  have he : 0 < base := by unfold base; positivity
  have eq : base^2-10*base+18 = 0 := by
    unfold base
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
  have l : 7 ≤ base := by unfold base; linarith [radical.1]
  have aa : a=(2*base-9)/18 := by unfold a base; ring
  have bb : b=(9-base)/18 := by unfold b base; ring
  rw [aa,bb]
  unfold A2 B2 C2 D2
  refine ⟨?_,?_,?_,?_⟩
  · apply inv_eq_of_mul_eq_one_right
    field_simp
    nlinarith
  · apply inv_eq_of_mul_eq_one_right
    field_simp
    nlinarith
  · ring
  apply inv_eq_of_mul_eq_one_right
  field_simp
  nlinarith

theorem weights :
    4*w₁*a=1/9 ∧ (12*w₁+6*w₂)*(2*b)=2/9 ∧ 6*w₂*(a+b)=2/9 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  have he : 0 < 5 + Real.sqrt 7 := by positivity
  unfold w₁ w₂ a b base
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> nlinarith

/-- The entropy expression of Eq. (29) is the maximum over all finite
ensembles of the specified diagonal state, in natural log units. -/
theorem appendix_optimum : IsGreatest (scores doubleLaw) published := by
  obtain ⟨ha,hb,hc,hd⟩ := entries
  obtain ⟨u,v,w⟩ := weights
  have eq : published = -(Real.log (2*a) + 4*Real.log (a+b) +
        2*Real.log a + 2*Real.log (2*b))/9 := by
    unfold published h
    rw [ha,hb,hc,hd]
    linear_combination
      -(2 * Real.log a + Real.log (2*a)) * u - Real.log (2*b) * v - 2*Real.log (a+b) * w
  rw [eq]
  exact two_copies
end
end Extensions.StarExamples
