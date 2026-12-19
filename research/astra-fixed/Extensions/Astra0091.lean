import Extensions.Astra0090

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem echoFactorWeight (p : ℕ) :
    EchoWeight (fun x => x.factorization p) := by
  constructor
  · intro x y hx hy
    rw [Nat.factorization_mul hx.ne' hy.ne',Finsupp.add_apply]
  · intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      by_cases one : x = 1
      · simp [one]
      obtain ⟨q,hq,r,eq⟩ := Nat.exists_prime_and_dvd one
      have hq2 : 2 ≤ q := hq.two_le
      have hr : 0 < r := by
        by_contra bad
        rw [show r = 0 by omega,Nat.mul_zero] at eq
        omega
      have lt : r < x := by
        have := Nat.mul_le_mul_right r hq2
        omega
      have first : 2^(q.factorization p) ≤ q := by
        rw [hq.factorization,Finsupp.single_apply]
        split
        · rw [pow_one]
          exact hq2
        · rw [pow_zero]
          omega
      rw [eq,Nat.factorization_mul hq.ne_zero hr.ne',
        Finsupp.add_apply,pow_add]
      exact Nat.mul_le_mul first (ih r lt hr)

theorem echoFactorSeparation : EchoSeparating := by
  intro x y hx hy ne
  by_contra fail
  apply ne
  apply Nat.eq_of_factorization_eq hx.ne' hy.ne'
  intro p
  by_contra hp
  exact fail ⟨_,echoFactorWeight p,hp⟩

variable {a b C : ℕ}

theorem echoZeroBound (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n) :
    EchoZeroBound a b (2*a*b+1) :=
  echoZeroBound_of_separation ha hb ind echoFactorSeparation

def EchoNearBound (a b C : ℕ) : Prop :=
  ∀ n d i j x y : ℕ, i ≤ a*(2^n+1) → j ≤ a*(2^n+1) →
    x ≤ a^d → y ≤ a^d →
    x*a^i < 2*(y*b^j) → y*b^j < 2*(x*a^i) →
    x*a^i ≠ y*b^j →
      y*b^j ≤ ((x*a^i : ℕ)-(y*b^j : ℕ) : ℤ).natAbs*a^(C*(d+1)*(n+1))

theorem echoNearScale (u v : ℤ) (R : ℕ) (hr : 1 ≤ R)
    (nz : u+v ≠ 0)
    (near : u.natAbs < 2*v.natAbs → v.natAbs < 2*u.natAbs →
      u.natAbs ≠ v.natAbs →
      v.natAbs ≤ ((u.natAbs : ℤ)-v.natAbs).natAbs*R) :
    max u.natAbs v.natAbs ≤ 2*((u+v).natAbs*R) := by
  have big : (u+v).natAbs ≤ (u+v).natAbs*R := by
    simpa using Nat.mul_le_mul_left (u+v).natAbs hr
  by_cases left : u.natAbs < 2*v.natAbs
  · by_cases right : v.natAbs < 2*u.natAbs
    · by_cases diff : u.natAbs ≠ v.natAbs
      · have gap : ((u.natAbs : ℤ)-v.natAbs).natAbs ≤ (u+v).natAbs := by
          omega
        have := (near left right diff).trans (Nat.mul_le_mul_right R gap)
        omega
      · omega
    · omega
  · omega

theorem echoNearBound_form (ha : 2 ≤ a) (hb : 2 ≤ b)
    (near : EchoNearBound a b C) : EchoFormBound a b (C+1) := by
  intro m n d hm u v hu hv bin nz
  let E := C*(d+1)*(n+1)
  have index (p i x : ℕ) (hp : 2 ≤ p)
      (pos : 0 < x*p^i) (cap : x*p^i < a^(m+1)) :
      i ≤ a*(2^n+1) := by
    have px : 0 < x := by
      by_contra bad
      rw [show x = 0 by omega,Nat.zero_mul] at pos
      omega
    have low : 2^i ≤ x*p^i := by
      apply (Nat.pow_le_pow_left hp i).trans
      simpa using Nat.mul_le_mul_right (p^i) px
    have high : a^(m+1) ≤ 2^(a*(2^n+1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left ((Nat.le_succ a).trans (echoTwoPow a)) _).trans
        (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (Nat.succ_le_succ hm))
    by_contra bad
    exact (low.trans_lt (cap.trans_le high)).not_ge
      (Nat.pow_le_pow_right (by decide) (by omega))
  apply le_trans (b := 2*((u+v).natAbs*a^E))
  · apply echoNearScale u v (a^E) (Nat.pow_pos (by omega)) nz
    intro left right diff
    obtain ⟨i,x,hx,eu⟩ := hu
    obtain ⟨j,y,hy,ev⟩ := hv
    have su := congrArg Int.natAbs eu
    have sv := congrArg Int.natAbs ev
    rw [Int.natAbs_mul] at su sv
    change u.natAbs = x.natAbs*a^i at su
    change v.natAbs = y.natAbs*b^j at sv
    have top := bin.2
    have hi := index a i x.natAbs ha (by omega) (by omega)
    have hj := index b j y.natAbs hb (by omega) (by omega)
    rw [su,sv] at left right diff ⊢
    exact near n d i j x.natAbs y.natAbs hi hj hx hy left right diff
  · rw [mul_left_comm]
    apply Nat.mul_le_mul_left
    have step : E+1 ≤ (C+1)*(d+1)*(n+1) := by
      unfold E
      rw [Nat.succ_mul C,Nat.add_mul]
      have : 1 ≤ (d+1)*(n+1) := Nat.mul_pos (by omega) (by omega)
      omega
    apply le_trans _ (Nat.pow_le_pow_right (by omega) step)
    rw [pow_succ,Nat.mul_comm (a^E)]
    exact Nat.mul_le_mul_right _ ha

theorem echoPairLoss_of_form (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n)
    (form : EchoFormBound a b C) (H k : ℕ) :
    let L := echoBudget (max C (2*a*b+1)) H (k+k)
    EchoLoss L ∧ ∃ s, EchoPairLoss L a b H k s := by
  let D := max C (2*a*b+1)
  have f : EchoFormBound a b D := by
    intro m n d hm u v hu hv bin ne
    apply (form m n d hm u v hu hv bin ne).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))))
  have z : EchoZeroBound a b D := by
    intro m d u v hu hv bin eq
    exact (echoZeroBound ha hb ind m d u v hu hv bin eq).trans
      (Nat.mul_le_mul_right _ (le_max_right _ _))
  exact echoPairLoss_of_bounds ha hb f z H k

theorem echoPairLoss_of_near (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n)
    (near : EchoNearBound a b C) (H k : ℕ) :
    let L := echoBudget (max (C+1) (2*a*b+1)) H (k+k)
    EchoLoss L ∧ ∃ s, EchoPairLoss L a b H k s :=
  echoPairLoss_of_form ha hb ind (echoNearBound_form ha hb near) H k

end
end FixedQuery.Astra
