import Extensions.Astra0084

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def EchoScale (p : ℕ) (P Q : ℤ → Prop) : Prop :=
  ∀ z, Q z ↔ ∃ x, P x ∧ z = (p : ℤ)*x

def EchoSums (k : ℕ) (P : ℤ → Prop) (z : ℤ) : Prop :=
  ∃ l : List ℤ, l.length ≤ k ∧ (∀ x ∈ l, P x) ∧ l.sum = z

theorem EchoScale.sums {p : ℕ} {P Q : ℤ → Prop}
    (move : EchoScale p P Q) (k : ℕ) :
    EchoScale p (EchoSums k P) (EchoSums k Q) := by
  intro z
  constructor
  · rintro ⟨l,hl,ok,rfl⟩
    induction l generalizing k with
    | nil => exact ⟨0,⟨[],by simp,by simp,rfl⟩,by simp⟩
    | cons x l ih =>
      obtain ⟨y,hy,eq⟩ := (move x).mp (ok x (by simp))
      obtain ⟨v,⟨s,hs,good,rfl⟩,he⟩ :=
        ih l.length le_rfl (fun w hw => ok w (List.mem_cons_of_mem _ hw))
      refine ⟨y+s.sum,⟨y::s,?_,?_,rfl⟩,?_⟩
      · simp only [List.length_cons] at hl ⊢
        omega
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hy
        · exact good w hw
      · rw [List.sum_cons,eq,he,mul_add]
  · rintro ⟨_,⟨l,hl,ok,rfl⟩,rfl⟩
    induction l generalizing k with
    | nil => exact ⟨[],by simp,by simp,by simp⟩
    | cons x l ih =>
      obtain ⟨s,hs,good,he⟩ :=
        ih l.length le_rfl (fun w hw => ok w (List.mem_cons_of_mem _ hw))
      refine ⟨(p : ℤ)*x::s,?_,?_,?_⟩
      · simp only [List.length_cons] at hl ⊢
        omega
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact (move _).mpr ⟨x,ok x (by simp),rfl⟩
        · exact good w hw
      · rw [List.sum_cons,List.sum_cons,he,mul_add]

def EchoPower (b X H : ℕ) (z : ℤ) : Prop :=
  ∃ (d : ℤ) (i : ℕ), d.natAbs ≤ H ∧ X ≤ b^i ∧ z = d*(b^i : ℕ)

theorem echoPower_move (b X Y H j : ℕ)
    (ray : ∀ i, Y ≤ b^i ↔ ∃ m, X ≤ b^m ∧ i = m+j) :
    EchoScale (b^j) (EchoPower b X H) (EchoPower b Y H) := by
  intro z
  constructor
  · rintro ⟨d,i,hd,hi,rfl⟩
    obtain ⟨m,hm,rfl⟩ := (ray i).mp hi
    refine ⟨d*(b^m : ℕ),⟨d,m,hd,hm,rfl⟩,?_⟩
    rw [pow_add,Nat.cast_mul]
    ac_rfl
  · rintro ⟨_,⟨d,m,hd,hm,rfl⟩,rfl⟩
    refine ⟨d,m+j,hd,(ray _).mpr ⟨m,hm,rfl⟩,?_⟩
    rw [pow_add,Nat.cast_mul]
    ac_rfl

theorem echoReturnGap (p q r x : ℕ) (hp : 0 < p) (hx : x < r)
    (near : r*((q : ℤ)-p).natAbs ≤ p) :
    x*q < x*p+p ∧ x*p < x*q+p := by
  have gap : x*((q : ℤ)-p).natAbs < p := by
    by_cases e : ((q : ℤ)-p).natAbs = 0
    · simpa [e] using hp
    · exact (Nat.mul_lt_mul_of_pos_right hx (Nat.pos_of_ne_zero e)).trans_le near
  have aux (u v : ℕ) : u ≤ v+((u : ℤ)-v).natAbs := by
    have e := Int.natAbs_add_le (v : ℤ) ((u : ℤ)-v)
    rw [show (v : ℤ)+((u : ℤ)-v) = u by omega] at e
    exact e
  have l := Nat.mul_le_mul_left x (aux q p)
  have g := Nat.mul_le_mul_left x (aux p q)
  rw [Nat.mul_add] at l
  rw [Nat.mul_add,← neg_sub (q : ℤ) (p : ℤ),Int.natAbs_neg] at g
  omega

theorem echoSecondRay {a b t h n j r : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (lo : b^n < a^t) (hi : a^t < b^(n+1)) (acc : b^(n+1) < r)
    (near : r*((b^j : ℕ)-(a^h : ℕ) : ℤ).natAbs ≤ a^h) :
    ∀ i, a^(t+h) ≤ b^i ↔ ∃ m, a^t ≤ b^m ∧ i = m+j := by
  have step (x : ℕ) (hx : x < r) :=
    echoReturnGap (a^h) (b^j) r x (Nat.pow_pos (by omega)) hx near
  have left : b^(n+j) < a^(t+h) := by
    rw [pow_add,pow_add]
    have le := Nat.mul_le_mul_right (a^h) lo
    rw [Nat.succ_mul] at le
    exact (step _ (lo.trans (hi.trans acc))).1.trans_le le
  have right : a^(t+h) < b^(n+j+1) := by
    rw [show n+j+1 = n+1+j by omega,pow_add a,pow_add b]
    have le := Nat.mul_le_mul_right (a^h) hi
    rw [Nat.succ_mul] at le
    have := (step _ acc).2
    omega
  have cut (X m : ℕ) (l : b^m < X) (u : X < b^(m+1)) (i : ℕ) :
      X ≤ b^i ↔ m < i := by
    constructor
    · intro e
      by_contra bad
      exact l.not_ge (e.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    · intro e
      exact u.le.trans (Nat.pow_le_pow_right (by omega) e)
  intro i
  simp only [cut _ _ left right,cut _ _ lo hi]
  constructor
  · intro e
    exact ⟨i-j,by omega,by omega⟩
  · rintro ⟨m,hm,rfl⟩
    omega

def EchoHigh (a b H k t : ℕ) (u v : ℤ) : Prop :=
  EchoSums k (EchoPower a (a^t) H) u ∧ EchoSums k (EchoPower b (a^t) H) v

theorem echoHigh_move {a b t h n j r : ℕ} (H k : ℕ)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (lo : b^n < a^t) (hi : a^t < b^(n+1)) (acc : b^(n+1) < r)
    (near : r*((b^j : ℕ)-(a^h : ℕ) : ℤ).natAbs ≤ a^h) :
    ∀ x y, EchoHigh a b H k (t+h) x y ↔
      ∃ u v, EchoHigh a b H k t u v ∧
        x = (a^h : ℕ)*u ∧ y = (b^j : ℕ)*v := by
  have first : ∀ i, a^(t+h) ≤ a^i ↔ ∃ m, a^t ≤ a^m ∧ i = m+h := by
    have exp (s i : ℕ) : a^s ≤ a^i ↔ s ≤ i := by
      constructor
      · intro e
        by_contra bad
        exact (Nat.pow_lt_pow_right (by omega : 1 < a) (by omega : i < s)).not_ge e
      · exact Nat.pow_le_pow_right (by omega)
    intro i
    simp only [exp]
    constructor
    · intro e
      exact ⟨i-h,by omega,by omega⟩
    · rintro ⟨m,hm,rfl⟩
      omega
  have second := echoSecondRay ha hb lo hi acc near
  have moveA := (echoPower_move _ _ _ H _ first).sums k
  have moveB := (echoPower_move _ _ _ H _ second).sums k
  intro x y
  unfold EchoHigh
  rw [moveA x,moveB y]
  constructor
  · rintro ⟨⟨u,hu,ex⟩,⟨v,hv,ey⟩⟩
    exact ⟨u,v,⟨hu,hv⟩,ex,ey⟩
  · rintro ⟨u,v,⟨hu,hv⟩,ex,ey⟩
    exact ⟨⟨u,hu,ex⟩,⟨v,hv,ey⟩⟩

end
end FixedQuery.Astra
