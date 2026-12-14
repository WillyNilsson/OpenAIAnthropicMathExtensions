import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators

/-! A strictly positive table with arbitrarily delayed unbounded gains from
grouping purifications. All flows are in unnormalized cell units. -/
namespace Extensions.Grouping
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def Can (p : V → V → ℝ) (z : ℝ) :=
  ∃ f : V → V → ℝ, (∀ i j, 0 ≤ f i j ∧ f i j ≤ p i j) ∧
    (∀ i, (∑ j, f i j) = z) ∧ (∀ j, (∑ i, f i j) ≤ z)

theorem rectangle (S : Finset V) {p : V → V → ℝ} {z : ℝ}
    (h : Can p z) (low : ∀ i ∈ S, ∀ j ∈ S, p i j ≤ 1) :
    (2*(S.card:ℝ)-Fintype.card V)*z ≤ (S.card:ℝ)^2 := by
  obtain ⟨f,hf,hr,hc⟩ := h
  have a : ∑ i ∈ S, ∑ j ∈ S, f i j ≤ (S.card:ℝ)^2 := by
    calc
      _ ≤ ∑ _i ∈ S, ∑ _j ∈ S, (1:ℝ) :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => (hf i j).2.trans (low i hi j hj)
      _ = _ := by simp [sq]
  have b : ∑ j ∈ Sᶜ, ∑ i ∈ S, f i j ≤ ((Fintype.card V:ℝ)-S.card)*z := by
    calc
      _ ≤ ∑ _j ∈ Sᶜ, z := by
        apply sum_le_sum
        intro j _
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
          (fun i _ _ => (hf i j).1)).trans (hc j)
      _ = _ := by simp [card_compl,Nat.cast_sub (card_le_univ S)]
  rw [sum_comm] at b
  have t := add_le_add a b
  rw [← sum_add_distrib] at t
  simp_rw [sum_add_sum_compl,hr] at t
  rw [sum_const,nsmul_eq_mul] at t
  linarith

def weight (S : Finset V) (q : ℝ) (i j : V) :=
  if i ∈ S then (if j ∈ S then (0:ℝ) else q)
  else if j ∈ S then q else q * ((Sᶜ.card:ℝ)-S.card)/Sᶜ.card

theorem avoid (S : Finset V) (q : ℝ) (hq : 0 ≤ q)
    (hs : 2*S.card ≤ Fintype.card V) (hd : 0 < Fintype.card V)
    {p : V → V → ℝ} (pos : ∀ i j, 0 ≤ p i j)
    (rich : ∀ i j, ¬(i ∈ S ∧ j ∈ S) → q ≤ p i j) :
    Can p (((Fintype.card V:ℝ)-S.card)*q) := by
  have hx : (Sᶜ.card:ℝ) = (Fintype.card V:ℝ)-S.card := by
    rw [card_compl,Nat.cast_sub (card_le_univ S)]
  have he : (S.card:ℝ) ≤ Sᶜ.card := by
    exact_mod_cast (show S.card ≤ Sᶜ.card by rw [card_compl]; omega)
  have hp : (0:ℝ) < Sᶜ.card := by
    exact_mod_cast (show 0 < Sᶜ.card by rw [card_compl]; omega)
  have row (i : V) : (∑ j, weight S q i j) = ((Fintype.card V:ℝ)-S.card)*q := by
    rw [← sum_add_sum_compl S,← hx]
    by_cases hi : i ∈ S
    · have h₀ (j) (hj : j ∈ S) : weight S q i j = 0 := by simp [weight,hi,hj]
      have h₁ (j) (hj : j ∈ Sᶜ) : weight S q i j = q := by
        simp [weight,hi,mem_compl.mp hj]
      rw [sum_congr rfl h₀,sum_congr rfl h₁]
      simp
    · have h₀ (j) (hj : j ∈ S) : weight S q i j = q := by simp [weight,hi,hj]
      have h₁ (j) (hj : j ∈ Sᶜ) :
          weight S q i j = q * ((Sᶜ.card:ℝ)-S.card)/Sᶜ.card := by
        simp [weight,hi,mem_compl.mp hj]
      rw [sum_congr rfl h₀,sum_congr rfl h₁,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      field_simp
      ring
  refine ⟨weight S q,?_,row,?_⟩
  · intro i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simpa [weight,hi,hj] using pos i j
    · exact ⟨by simpa [weight,hi,hj] using hq,
        by simpa [weight,hi,hj] using rich i j (by simp [hj])⟩
    · exact ⟨by simpa [weight,hi,hj] using hq,
        by simpa [weight,hi,hj] using rich i j (by simp [hi])⟩
    simp only [weight,if_neg hi,if_neg hj]
    refine ⟨div_nonneg (mul_nonneg hq (sub_nonneg.mpr he)) hp.le,
      le_trans ?_ (rich i j (by simp [hi]))⟩
    exact (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hq)
  · intro j
    have e (i) : weight S q i j = weight S q j i := by
      unfold weight
      split_ifs <;> rfl
    simp_rw [e]
    exact (row j).le

variable {n : ℕ}

def corner (S : Finset V) (q : ℝ) (i j : V) : ℝ :=
  if i ∈ S ∧ j ∈ S then 1 else q

def power (S : Finset V) (q : ℝ) (n : ℕ) (x y : Fin n → V) : ℝ :=
  ∏ i, corner S q (x i) (y i)

def block (S : Finset V) (n : ℕ) := Fintype.piFinset (fun _ : Fin n => S)

omit [Fintype V] [DecidableEq V] in
theorem block_size (S : Finset V) : (block S n).card = S.card^n := by
  simp [block]

omit [Fintype V] in
theorem outside (S : Finset V) {q : ℝ} (hq : 1 ≤ q)
    (x y : Fin n → V) (h : ¬(x ∈ block S n ∧ y ∈ block S n)) :
    q ≤ power S q n x y := by
  have he : ∃ i, ¬(x i ∈ S ∧ y i ∈ S) := by
    by_contra! h0
    exact h ⟨Fintype.mem_piFinset.mpr fun i => (h0 i).1,
      Fintype.mem_piFinset.mpr fun i => (h0 i).2⟩
  obtain ⟨i,hi⟩ := he
  unfold power
  rw [← mul_prod_erase _ _ (mem_univ i), show corner S q (x i) (y i) = q by simp [corner,hi]]
  apply le_mul_of_one_le_right (by linarith : 0 ≤ q)
  exact Finset.one_le_prod fun j _ => by unfold corner; split <;> simp [hq]

/-- Every possible per-row weight remains bounded independently of q
when the low corner occupies more than half of the words on each side. -/
theorem before (S : Finset V) {q z : ℝ} (hc : Fintype.card V ^ n < 2*S.card^n)
    (h : Can (power S q n) z) :
    z ≤ ((S.card:ℝ)^n)^2 / (2*(S.card:ℝ)^n-(Fintype.card V:ℝ)^n) := by
  have he : 0 < 2*(S.card:ℝ)^n-(Fintype.card V:ℝ)^n := by
    exact sub_pos.mpr (by exact_mod_cast hc)
  apply (le_div_iff₀ he).mpr
  rw [mul_comm]
  have low : ∀ i ∈ block S n, ∀ j ∈ block S n, power S q n i j ≤ 1 := by
    intro x hx y hy
    have e (i : Fin n) : corner S q (x i) (y i) = 1 :=
      if_pos ⟨Fintype.mem_piFinset.mp hx i,Fintype.mem_piFinset.mp hy i⟩
    simp [power,e]
  simpa only [block_size,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using
    rectangle (block S n) h low

/-- At or below the half-size threshold the displayed per-row weight,
linear in q, is actually achieved by the explicit flow. -/
theorem after_threshold [Nonempty V] (S : Finset V) {q : ℝ} (hq : 1 ≤ q)
    (hc : 2*S.card^n ≤ Fintype.card V ^ n) :
    Can (power S q n) (((Fintype.card V:ℝ)^n - (S.card:ℝ)^n)*q) := by
  have hs : 2*(block S n).card ≤ Fintype.card (Fin n → V) := by
    simpa only [block_size,Fintype.card_fun,Fintype.card_fin] using hc
  have hp (x y : Fin n → V) : 0 ≤ power S q n x y := by
    apply Finset.prod_nonneg
    intro i _
    unfold corner
    split <;> linarith
  simpa only [block_size,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using
    avoid (block S n) q (by linarith) hs Fintype.card_pos hp (outside S hq)

/-- Place the first small-corner regime at any prescribed size n+1. -/
theorem choose_sizes (n : ℕ) (hn : 0 < n) :
    ∃ r d : ℕ, 0 < r ∧ r < d ∧
      (∀ j ≤ n, d^j < 2*r^j) ∧ (∀ j ≥ n+1, 2*r^j < d^j) := by
  let root (k : ℕ) := (1/2:ℝ) ^ ((k:ℝ)⁻¹)
  have he (k) (hk : 0 < k) : root k ^ k = (1/2:ℝ) :=
    Real.rpow_inv_natCast_pow (by norm_num) hk.ne'
  have et : root n < root (n+1) := by
    apply Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
    simpa only [one_div] using one_div_lt_one_div_of_lt
      (by positivity : 0 < (n:ℝ)) (by norm_cast; omega : (n:ℝ)<((n+1:ℕ):ℝ))
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn et
  have pos : 0 < (q:ℝ) := lt_trans (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/2) _) h₁
  have small : (q:ℝ)<1 := h₂.trans (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  have p : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast pos)
  let r := q.num.toNat
  let d := q.den
  have hd : 0 < (d:ℝ) := by exact_mod_cast q.den_pos
  have val : (q:ℝ)=(r:ℝ)/d := by
    rw [Rat.cast_def]
    have a : (r:ℤ)=q.num := Int.toNat_of_nonneg p.le
    rw [← a, Int.cast_natCast]
  have lt : r < d := by
    rw [val] at small
    have := (div_lt_iff₀ hd).mp small
    rw [one_mul] at this
    exact_mod_cast this
  refine ⟨r,d,by unfold r; omega,lt,?_,?_⟩
  · intro j hj
    have lo := (pow_lt_pow_left₀ h₁ (by unfold root; positivity) hn.ne').trans_le
      (pow_le_pow_of_le_one pos.le small.le hj)
    rw [he n hn,val,div_pow] at lo
    have h := (div_lt_div_iff₀ (by norm_num : (0:ℝ)<2) (pow_pos hd j)).mp lo
    rw [one_mul,mul_comm _ (2:ℝ)] at h
    exact_mod_cast h
  · intro j hj
    have hi := (pow_le_pow_of_le_one pos.le small.le hj).trans_lt
      (pow_lt_pow_left₀ h₂ pos.le (Nat.succ_ne_zero n))
    rw [he (n+1) (by omega),val,div_pow] at hi
    have h := (div_lt_div_iff₀ (pow_pos hd j) (by norm_num : (0:ℝ)<2)).mp hi
    rw [one_mul,mul_comm _ (2:ℝ)] at h
    exact_mod_cast h

end
end Extensions.Grouping
