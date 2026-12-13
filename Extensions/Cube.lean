import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite sign-cube fourth moment argument. An induction exposes one
sign at a time. A linear form has fourth moment at most 3 times squared
variance, and the same argument gives the sufficient constant 27 for
a centered quadratic form. No independence lemma is taken on trust. -/
namespace Extensions.Cube
open Finset
noncomputable section

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Box (n : ℕ) := Fin n → Fin n → ℝ

variable {n : ℕ}

def cons (b : Bool) (x : Bits n) : Bits (n+1) :=
  Fin.cons (α:=fun _ => Bool) b x

def sgn (b : Bool) : ℝ := if b then 1 else -1

def vector (x : Bits n) : Vec n := fun i => sgn (x i)
def center (x : Bits n) : Box n :=
  fun i j => vector x i * vector x j - if i=j then 1 else 0

def av (f : Bits n → ℝ) := (∑ x, f x) / 2^n

theorem avg_const (c : ℝ) : av (fun _ : Bits n => c) = c := by
  simp only [av,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem halves (f : Bits (n+1) → ℝ) :
    av f = av (fun x => (f (cons true x)+f (cons false x))/2) := by
  unfold av
  let e : Bool × Bits n ≃ Bits (n+1) := Fin.consEquiv (fun _ => Bool)
  rw [← e.sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
  rw [pow_succ]
  change ((∑ x, f (cons true x)) + ∑ x, f (cons false x)) * _⁻¹ = _
  ring

def liftVec (n : ℕ) : Vec n →ₗ[ℝ] Vec (n+1) where
  toFun x := Fin.cons (α:=fun _ => ℝ) 0 x
  map_add' x y := by ext i; cases i using Fin.cases <;> simp
  map_smul' c x := by ext i; cases i using Fin.cases <;> simp

def headVec (n : ℕ) : Vec (n+1) := Fin.cons (α:=fun _ => ℝ) 1 (fun _ => 0)

def liftBox (n : ℕ) : Box n →ₗ[ℝ] Box (n+1) where
  toFun x := fun i j => Fin.cases 0 (fun a => Fin.cases 0 (x a) j) i
  map_add' x y := by
    ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp
  map_smul' c x := by
    ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

def crossBox (n : ℕ) : Vec n →ₗ[ℝ] Box (n+1) where
  toFun x := fun i j => Fin.cases (Fin.cases 0 x j) (fun a => Fin.cases (x a) (fun _ => 0) j) i
  map_add' x y := by
    ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp
  map_smul' c x := by
    ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

theorem split_vec (b : Bool) (x : Bits n) :
    vector (cons b x) = liftVec n (vector x) + sgn b • headVec n := by
  ext i
  cases i using Fin.cases <;> simp [vector,cons,liftVec,headVec]

theorem split_box (b : Bool) (x : Bits n) :
    center (cons b x) = liftBox n (center x) + sgn b • crossBox n (vector x) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    cases b <;> simp [center,vector,cons,sgn,liftBox,crossBox,mul_comm,Ne.symm (Fin.succ_ne_zero _)] <;>
    split_ifs <;> norm_num

def v2 (a : Bits n → ℝ) := av (fun i => (a i)^2)
def v4 (a : Bits n → ℝ) := av (fun i => (a i)^4)

theorem split_moments (w : Bits (n+1) → ℝ) (a b : Bits n → ℝ)
    (pair : ∀ t x, w (cons t x) = a x + sgn t * b x) :
    av w = av a ∧ v2 w = v2 a + v2 b ∧
    v4 w = v4 a + 6 * av (fun x => (a x)^2*(b x)^2) + v4 b := by
  refine ⟨?_,?_,?_⟩
  · rw [halves]
    congr 1; funext x; simp only [pair,sgn,if_false,Bool.false_eq_true,if_true]; ring
  · unfold v2
    rw [halves]
    have eq (x : Bits n) :
        (w (cons true x)^2+w (cons false x)^2)/2 = (a x)^2+(b x)^2 := by
      simp only [pair,sgn,if_false,Bool.false_eq_true,if_true]; ring
    simp_rw [eq]
    rw [av,sum_add_distrib,add_div]; rfl
  · unfold v4
    rw [halves]
    have eq (x : Bits n) :
        (w (cons true x)^4+w (cons false x)^4)/2 =
           (a x)^4+6*((a x)^2*(b x)^2)+(b x)^4 := by
      simp only [pair,sgn,if_false,Bool.false_eq_true,if_true]; ring
    simp_rw [eq]
    simp only [av,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]

theorem linear_moment (n : ℕ) (f : Vec n →ₗ[ℝ] ℝ) :
    let a := fun x => f (vector x)
    av a = 0 ∧ v4 a ≤ 3 * v2 a ^ 2 := by
  induction n with
  | zero =>
    have e (x : Bits 0) : vector x = 0 := by ext i; exact Fin.elim0 i
    dsimp
    simp [e,v4,v2,avg_const]
  | succ n ih =>
    let a := fun x => (f.comp (liftVec n)) (vector x)
    let b := fun _ : Bits n => f (headVec n)
    have h := ih (f.comp (liftVec n))
    change av a = 0 ∧ v4 a ≤ 3*v2 a^2 at h
    obtain ⟨eq,sq,four⟩ :=
      split_moments (fun x => f (vector x)) a b (by
        intro t x
        rw [split_vec,map_add,map_smul,smul_eq_mul]
        rfl)
    have mixed : av (fun x => a x ^ 2 * b x ^ 2) = v2 a * (f (headVec n))^2 := by
      simp only [v2,av,b,← sum_mul]
      ring
    dsimp only
    rw [eq,four,sq,mixed]
    have s : v2 b = (f (headVec n))^2 := by simp only [v2,b,avg_const]
    have t : v4 b = (f (headVec n))^4 := by simp only [v4,b,avg_const]
    rw [s,t]
    exact ⟨h.1,by nlinarith only [h.2,show 0 ≤ f (headVec n)^4 by positivity]⟩

theorem mixed (a b : Bits n → ℝ)
    (ha : v4 a ≤ 27*v2 a^2) (hb : v4 b ≤ 3*v2 b^2) :
    av (fun x => a x ^ 2 * b x ^ 2) ≤ 9 * v2 a * v2 b := by
  have pos (v : Bits n → ℝ) : 0 ≤ v2 v :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have f : 0 ≤ v4 b :=
    div_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity)
  have p := mul_le_mul ha hb f (by positivity)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Bits n))
    (fun x => a x ^ 2) (fun x => b x ^ 2)
  have h : (av (fun x => a x ^ 2 * b x ^ 2))^2 ≤ v4 a * v4 b := by
    simp only [v4,av, div_pow,div_mul_div_comm,pow_two (2^n : ℝ)]
    simp only [← pow_mul] at cs
    exact div_le_div_of_nonneg_right cs (by positivity)
  have h' : 0 ≤ 9 * v2 a * v2 b :=
    mul_nonneg (mul_nonneg (by norm_num) (pos a)) (pos b)
  nlinarith only [h,p,h']

theorem quadratic_moment (n : ℕ) (f : Box n →ₗ[ℝ] ℝ) :
    let a := fun x => f (center x)
    av a = 0 ∧ v4 a ≤ 27 * v2 a ^ 2 := by
  induction n with
  | zero =>
    have e (x : Bits 0) : center x = 0 := by ext i; exact Fin.elim0 i
    dsimp
    simp [e,v4,v2,avg_const]
  | succ n ih =>
    let a := fun x => (f.comp (liftBox n)) (center x)
    let b := fun x => (f.comp (crossBox n)) (vector x)
    have h := ih (f.comp (liftBox n))
    change av a = 0 ∧ v4 a ≤ 27*v2 a^2 at h
    have j : v4 b ≤ 3*v2 b^2 := (linear_moment n (f.comp (crossBox n))).2
    obtain ⟨eq,sq,four⟩ :=
      split_moments (fun x => f (center x)) a b (by
        intro t x
        rw [split_box,map_add,map_smul,smul_eq_mul]
        rfl)
    dsimp only
    rw [eq,four,sq]
    exact ⟨h.1,by nlinarith only [h.2,j,mixed a b h.2 j,sq_nonneg (v2 b)]⟩

end
end Extensions.Cube
