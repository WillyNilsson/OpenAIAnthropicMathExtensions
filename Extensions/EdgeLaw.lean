import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Classical flow certificates for uniform edge tables at full row rank.
One unit is one product edge's input mass. -/
namespace Extensions.EdgeLaw
open Finset
noncomputable section

abbrev Letter := Fin 10
abbrev Word (n : ℕ) := Fin n → Letter
def live {n : ℕ} (a : ℕ) (x : Word n) : Prop := ∀ i, (x i).val < a

def half (i j : Letter) : Prop :=
  (i.val < 2 ∧ j.val < 2) ∨
  (2 ≤ i.val ∧ i.val < 6 ∧ (j.val=i.val ∨ j.val=i.val%2)) ∨
  (6 ≤ i.val ∧ i.val < 8 ∧ (j.val=i.val ∨ j.val=i.val+2))

def blocked (i j : Letter) : Prop :=
  (i.val < 4 ∧ j.val < 2) ∨
  (4 ≤ i.val ∧ i.val < 8 ∧ (j.val=2*i.val-6 ∨ j.val=2*i.val-5))

def mixed (i j : Letter) : Prop :=
  i.val < 8 ∧ (j.val=i.val+2 ∨ j.val=i.val%2)

def edge (E : Letter → Letter → Prop) {n : ℕ} (x y : Word n) : Prop :=
  ∀ i, E (x i) (y i)

def Supply (E : Letter → Letter → Prop) (n : ℕ) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ f : Word n → Word n → ℝ,
    (∀ x y, 0 ≤ f x y) ∧ (∀ x y, f x y ≤ 1) ∧ (∀ x y, ¬edge E x y → f x y = 0) ∧
    (∀ x, live 8 x → (∑ y, f x y) = a) ∧ (∀ y, (∑ x, f x y) ≤ a)

variable {n : ℕ}

theorem zero (E : Letter → Letter → Prop) (n : ℕ) : Supply E n 0 := by
  refine ⟨le_rfl,fun _ _ => 0,?_⟩
  simp

/-- All columns of a closed square of the support graph are saturated. -/
theorem saturated {E : Letter → Letter → Prop} {a : ℝ} {D : Word n → Prop}
    [DecidablePred D] (f : Word n → Word n → ℝ)
    (nn : ∀ x y, 0 ≤ f x y) (supp : ∀ x y, ¬edge E x y → f x y = 0)
    (rows : ∀ x, live 8 x → (∑ y, f x y) = a)
    (cols : ∀ y, (∑ x, f x y) ≤ a) (l : ∀ x, D x → live 8 x)
    (cl : ∀ x y, D x → edge E x y → D y) {y : Word n} (hy : D y) :
    (∑ x ∈ univ.filter D, f x y) = a := by
  let S := univ.filter D
  have eq (x) (hx : x ∈ S) : (∑ y ∈ S, f x y) = a := by
    have d := (mem_filter.mp hx).2
    rw [← rows x (l x d)]
    apply sum_subset (filter_subset _ _)
    intro y _ h
    exact supp x y (fun e => h (mem_filter.mpr ⟨mem_univ _,cl x y d e⟩))
  have red (y) : (∑ x ∈ S, f x y) ≤ a :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => nn x y)).trans (cols y)
  have both : (∑ j ∈ S, ∑ x ∈ S, f x j) = ∑ _ ∈ S, a := by
    rw [sum_comm]
    exact sum_congr rfl eq
  apply le_antisymm (red y)
  by_contra! h
  have g : (∑ j ∈ S, ∑ x ∈ S, f x j) < ∑ _ ∈ S, a :=
    sum_lt_sum (fun j _ => red j) ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,h⟩
  exact g.ne both

variable {a : ℝ}

theorem half_upper (h : Supply half n a) : a ≤ 1 := by
  classical
  obtain ⟨_,f,nn,cap,supp,rows,cols⟩ := h
  let y : Word n := fun _ => 2
  have sm : live 6 y := fun _ => by decide
  have e : (∑ x ∈ univ.filter (live 6), f x y) = a := by
    refine saturated (E:=half) (D:=live 6) f nn supp rows cols ?_ ?_ sm
    · exact fun x hx i => lt_trans (hx i) (by decide)
    intro x z hx hz i
    have e := hz i
    have g := hx i
    have hi := Nat.mod_lt (x i).val (by decide : 0 < 2)
    unfold half at e
    omega
  rw [← e,sum_eq_single y]
  · exact cap _ _
  · intro x _ hxy
    apply supp
    intro he
    apply hxy
    funext i
    have h := he i
    change half (x i) 2 at h
    apply Fin.ext
    change (x i).val = 2
    have hi := Nat.mod_lt (x i).val (by decide : 0 < 2)
    unfold half at h
    omega
  · intro h
    exact (h (mem_filter.mpr ⟨mem_univ _,sm⟩)).elim

theorem half_lower (n : ℕ) : Supply half n 1 := by
  classical
  refine ⟨zero_le_one,(fun x y => if live 8 x ∧ x=y then 1 else 0),?_,?_,?_,?_,?_⟩
  · intro x y
    dsimp only
    split <;> simp
  · intro x y
    dsimp only
    split <;> simp
  · intro x y hn
    dsimp only
    split
    · rename_i h
      obtain ⟨l,rfl⟩ := h
      exfalso
      apply hn
      intro i
      have g := l i
      unfold half
      omega
    · rfl
  · intro x hx
    rw [sum_eq_single x]
    · simp [hx]
    · intro y _ h
      simp [Ne.symm h]
    · simp
  · intro y
    rw [sum_eq_single y]
    · dsimp only
      split <;> simp
    · intro x _ h
      simp [h]
    · simp

theorem blocked_upper (hn : 0 < n) (h : Supply blocked n a) : a = 0 := by
  classical
  obtain ⟨_,f,nn,_,supp,rows,cols⟩ := h
  let y : Word n := fun _ => 2
  have sm : live 4 y := fun _ => by decide
  have e : (∑ x ∈ univ.filter (live 4), f x y) = a := by
    refine saturated (E:=blocked) (D:=live 4) f nn supp rows cols ?_ ?_ sm
    · exact fun x hx i => lt_trans (hx i) (by decide)
    intro x z hx hz i
    have e := hz i
    have g := hx i
    unfold blocked at e
    omega
  rw [← e]
  apply sum_eq_zero
  intro x hx
  apply supp
  intro he
  let i : Fin n := ⟨0,hn⟩
  have g : (x i).val < 4 := (mem_filter.mp hx).2 i
  have h := he i
  change blocked (x i) 2 at h
  unfold blocked at h
  omega

def sided (k : ℕ) := if k=0 then mixed else if k=2 then half else blocked

instance mixed_dec : DecidableRel mixed := by
  intro i j
  unfold mixed
  infer_instance

instance sided_dec (k : ℕ) : DecidableRel (sided k) := by
  intro i j
  unfold sided
  split_ifs
  · infer_instance
  · unfold half; infer_instance
  · unfold blocked; infer_instance

def degree (j : Letter) := if j.val < 2 then 4 else 1

set_option maxHeartbeats 1400000 in
theorem letter_counts (k : ℕ) :
    (∀ i : Letter, (∑ j, if sided k i j then (1:ℕ) else 0) = if i.val < 8 then 2 else 0) ∧
    (∀ j : Letter, (∑ i, if sided k i j then (1:ℕ) else 0) = degree j) := by
  by_cases a : k = 0
  · subst k
    decide
  by_cases b : k = 2
  · subst k
    decide
  have eq : sided k = sided 4 := by simp [sided,a,b]
  simp only [eq]
  decide

def factor (y : Word n) : ℝ := ∏ i, (degree (y i) : ℝ)
def appear (x y : Word n) : ℝ := ∏ i, if mixed (x i) (y i) then (1:ℝ) else 0

theorem col_count (y : Word n) : (∑ x, appear x y) = factor y := by
  have eq := Fintype.prod_sum (κ:=fun _ : Fin n => Letter)
    (fun i j => if mixed j (y i) then (1:ℝ) else 0)
  rw [← show (∏ i, ∑ j, if mixed j (y i) then (1:ℝ) else 0) =
      ∑ x, appear x y from eq]
  apply prod_congr rfl
  intro i _
  have g : (∑ j, if mixed j (y i) then (1:ℕ) else 0) = degree (y i) :=
    (letter_counts 0).2 (y i)
  exact_mod_cast g

theorem row_count (x : Word n) (hx : live 8 x) :
    (∑ y, appear x y) = 2^n := by
  have eq := Fintype.prod_sum (κ:=fun _ : Fin n => Letter)
    (fun i j => if mixed (x i) j then (1:ℝ) else 0)
  rw [← show (∏ i, ∑ j, if mixed (x i) j then (1:ℝ) else 0) =
      ∑ y, appear x y from eq]
  convert (prod_congr (s₁:=univ) (s₂:=univ) (g:=fun _ : Fin n => (2:ℝ)) rfl ?_) using 1
  · simp
  intro i _
  have g : (∑ j, if mixed (x i) j then (1:ℕ) else 0) = 2 :=
    ((letter_counts 0).1 (x i)).trans (if_pos (hx i))
  exact_mod_cast g

def exchange (a : Letter) := Equiv.swap
  (⟨a.val%2,by omega⟩ : Letter) (⟨(a.val+2)%10,by omega⟩ : Letter)

theorem exchange_mixed : ∀ i j, (mixed i (exchange i j) ↔ mixed i j) ∧
    (mixed i j → degree j * degree (exchange i j) = 4) := by
  decide

def reverse (x : Word n) : Word n ≃ Word n :=
  Equiv.piCongrRight (fun i => exchange (x i))

theorem reverse_good (x y : Word n) :
    edge mixed x (reverse x y) ↔ edge mixed x y :=
  forall_congr' (fun i => (exchange_mixed (x i) (y i)).1)

theorem reverse_degree {x y : Word n} (e : edge mixed x y) :
    factor y * factor (reverse x y) = ((2:ℝ)^n)^2 := by
  unfold factor
  rw [← prod_mul_distrib]
  calc
    _ = ∏ _i : Fin n, (4:ℝ) := by
      refine prod_congr rfl ?_
      intro i _
      have h := (exchange_mixed (x i) (y i)).2 (e i)
      change (degree (y i) : ℝ) * (degree (exchange (x i) (y i)) : ℝ) = 4
      exact_mod_cast h
    _ = _ := by
      rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm,pow_mul]
      norm_num

theorem on_edge {x y : Word n} (h : edge mixed x y) : appear x y = 1 :=
  prod_eq_one fun i _ => if_pos (h i)

theorem off_edge {x y : Word n} (h : ¬edge mixed x y) : appear x y = 0 := by
  unfold edge at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (if_neg hi)

def send (x y : Word n) :=
  appear x y * ((2:ℝ)^n)^2 / (((2:ℝ)^n)^2 + (factor y)^2)

theorem pair_send (x y : Word n) :
    send x y + send x (reverse x y) = appear x y := by
  unfold send
  by_cases e : edge mixed x y
  · rw [on_edge e,on_edge ((reverse_good x y).mpr e),one_mul]
    have h := congrArg (fun t : ℝ => t^2) (reverse_degree e)
    field_simp
    linarith
  rw [off_edge e,off_edge (mt (reverse_good x y).mp e)]
  simp

/-- A direct feasible flow carrying at least half the input in the
all-mixed graph at every tensor power. -/
theorem mixed_lower (n : ℕ) : Supply mixed n ((2:ℝ)^n/2) := by
  refine ⟨by positivity,send,?_,?_,?_,?_,?_⟩
  · intro x y
    unfold send
    by_cases h : edge mixed x y
    · rw [on_edge h]
      positivity
    rw [off_edge h]
    simp
  · intro x y
    unfold send
    by_cases h : edge mixed x y
    · rw [on_edge h,one_mul]
      exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
    rw [off_edge h]
    simp
  · intro x y h
    simp [send,off_edge h]
  · intro x hx
    have e := sum_congr (s₁:=univ) rfl (fun y _ => pair_send x y)
    rw [sum_add_distrib,(reverse x).sum_comp (send x),row_count x hx] at e
    linarith
  · intro y
    unfold send
    rw [← Finset.sum_div,← Finset.sum_mul,col_count]
    have h := mul_nonneg (show 0 ≤ (2:ℝ)^n by positivity) (sq_nonneg (2^n-factor y))
    apply (div_le_iff₀ (by positivity)).mpr
    linarith

/-- With total input mass 16^n and 8^n live rows, a success fraction
p asks for p·2^n units at each row, and the same cap at each column. -/
def feasible (k n : ℕ) (p : ℝ) := Supply (sided k) n (p * 2^n)

/-- Uniformly positive, exponentially small, and zero, in that order.
The full closed formula for the first optimum is proved in the article. -/
theorem contrast (n : ℕ) (hn : 0 < n) :
    feasible 0 n (1/2) ∧ IsGreatest {p | feasible 2 n p} ((1/2:ℝ)^n) ∧
      IsGreatest {p | feasible 4 n p} 0 := by
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · change Supply mixed n ((1/2)*2^n)
    rw [one_div,inv_mul_eq_div]
    exact mixed_lower n
  · change Supply half n ((1/2)^n*2^n)
    rw [← mul_pow,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_pow]
    exact half_lower n
  · intro p hp
    have e : p * 2^n ≤ 1 := half_upper (n:=n) hp
    rwa [div_pow,one_pow,le_div_iff₀ (by positivity)]
  · change Supply blocked n (0*2^n)
    rw [zero_mul]
    exact zero _ _
  · intro p hp
    have e : p * 2^n = 0 := blocked_upper hn hp
    exact ((mul_eq_zero.mp e).resolve_right (by positivity)).le
end
end Extensions.EdgeLaw
