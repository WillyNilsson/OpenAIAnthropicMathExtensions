import Extensions.Astra0085

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def EchoBin (a m X : ℕ) : Prop :=
  a^m ≤ X ∧ X < a^(m+1)

theorem echoBin_exists {a X : ℕ} (ha : 2 ≤ a) (hx : 0 < X) :
    ∃ m, EchoBin a m X := by
  have ex : ∃ m : ℕ, X < a^(m+1) := by
    refine ⟨X,?_⟩
    have e := (echoTwoPow (X+1)).trans (Nat.pow_le_pow_left ha (X+1))
    omega
  let m := Nat.find ex
  refine ⟨m,?_,Nat.find_spec ex⟩
  cases e : m with
  | zero =>
    rw [pow_zero]
    omega
  | succ k =>
    have hk : k < m := by omega
    exact Nat.le_of_not_gt (Nat.find_min ex hk)

theorem EchoBin.close {a i j X Y : ℕ} (src : EchoBin a i X)
    (dst : EchoBin a j Y) (ha : 2 ≤ a) (le : X ≤ a*Y) :
    i ≤ j+1 := by
  have gap : a^i < a^(j+1+1) := by
    rw [pow_succ a (j+1),Nat.mul_comm (a^(j+1))]
    exact (src.1.trans le).trans_lt
      (Nat.mul_lt_mul_of_pos_left dst.2 (by omega))
  by_contra bad
  exact gap.not_ge (Nat.pow_le_pow_right (by omega) (by omega))

theorem echoBin_shift {a h r q m x y : ℕ}
    (ha : 2 ≤ a) (hr : 2 ≤ r)
    (near : r*((q : ℤ)-(a^h : ℕ)).natAbs ≤ a^h)
    (src : EchoBin a m (max x y)) :
    ∃ M, EchoBin a M (max (a^h*x) (q*y)) ∧
      h+m ≤ M+1 ∧ M ≤ h+m+1 := by
  let p := a^h
  have hp : 0 < p := Nat.pow_pos (by omega : 0 < a)
  have gap : 2*((q : ℤ)-p).natAbs ≤ p :=
    (Nat.mul_le_mul_right _ hr).trans near
  have left : p ≤ a*q := by
    have := Nat.mul_le_mul_right q ha
    omega
  have right : q ≤ a*p := by
    have := Nat.mul_le_mul_right p ha
    omega
  have inc (n : ℕ) : n ≤ a*n := by
    have := Nat.mul_le_mul_right n ha
    omega
  have low : p*max x y ≤ a*max (p*x) (q*y) := by
    rcases le_total y x with e | e
    · rw [max_eq_left e]
      exact (le_max_left _ _).trans (inc _)
    · rw [max_eq_right e]
      apply (Nat.mul_le_mul_right y left).trans
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (le_max_right _ _)
  have high : max (p*x) (q*y) ≤ a*(p*max x y) := by
    apply max_le
    · exact (Nat.mul_le_mul_left p (le_max_left _ _)).trans (inc _)
    · apply (Nat.mul_le_mul_right y right).trans
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left a (Nat.mul_le_mul_left p (le_max_right _ _))
  have scaled : EchoBin a (h+m) (p*max x y) := by
    unfold EchoBin
    rw [pow_add a h m,Nat.add_assoc h m 1,pow_add a h (m+1)]
    exact ⟨Nat.mul_le_mul_left p src.1,Nat.mul_lt_mul_of_pos_left src.2 hp⟩
  have pos : 0 < max (p*x) (q*y) := by
    by_contra bad
    have z : max (p*x) (q*y) = 0 := by omega
    rw [z,Nat.mul_zero] at low
    exact (Nat.pow_pos (by omega : 0 < a) : 0 < a^(h+m)).not_ge
      (scaled.1.trans low)
  obtain ⟨M,dst⟩ := echoBin_exists ha pos
  exact ⟨M,dst,scaled.close dst ha low,dst.close scaled ha high⟩

def EchoPairLoss (L : ℕ → ℕ) (a b H k s : ℕ) : Prop :=
  ∀ t ≥ s, ∀ u v, EchoHigh a b H k t u v →
    ∀ m, EchoBin a m (max u.natAbs v.natAbs) →
      a^m ≤ (u+v).natAbs*a^(L m)

variable {L : ℕ → ℕ} {a b H k s : ℕ}

theorem EchoPairLoss.envelope (loss : EchoPairLoss L a b H k s)
    {t h r q : ℕ} {u v : ℤ} (ha : 2 ≤ a) (ht : s ≤ t) (hr : 2 ≤ r)
    (near : r*((q : ℤ)-(a^h : ℕ)).natAbs ≤ a^h)
    (old : EchoHigh a b H k t u v)
    (new : EchoHigh a b H k (t+h) ((a^h : ℕ)*u) ((q : ℤ)*v)) :
    EchoEnvelope L a 1 1 h q u v := by
  by_cases z : u = 0 ∧ v = 0
  · exact Or.inl z
  have pos : 0 < max u.natAbs v.natAbs := by omega
  obtain ⟨m,src⟩ := echoBin_exists ha pos
  obtain ⟨M,dst,align,_⟩ := echoBin_shift ha hr near src
  refine Or.inr ⟨m,M,(le_max_right _ _).trans src.2.le,
    loss t ht u v old m src,?_,align⟩
  apply loss (t+h) (by omega) _ _ new M
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact dst

def EchoPowerCut (a b H k K R t : ℕ) : Prop :=
  EchoGood a K t (EchoHigh a b H k (t+R))

theorem EchoLoss.powerCutTransfer (hl : EchoLoss L)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n)
    (loss : EchoPairLoss L a b H k s) (D K T R : ℕ) :
    ∃ N, ∀ h ≥ N, ∀ r j : ℕ, a^(T+R)*b < r → h ≤ r^D →
      r*((b^j : ℕ)-(a^h : ℕ) : ℤ).natAbs ≤ a^h →
      ∀ t ≤ T, s ≤ t+R → 0 < t+R →
        (EchoPowerCut a b H k K R t ↔ EchoPowerCut a b H k K R (t+h)) := by
  obtain ⟨N,transfer⟩ := hl.cutTransfer a D K T 1 1 ha
  refine ⟨N,?_⟩
  intro h hh r j big speed near t ht late positive
  have pos : 0 < a^(t+R) := Nat.pow_pos (by omega)
  obtain ⟨n,lower,upper⟩ := echoBin_exists hb pos
  have lo : b^n < a^(t+R) :=
    lt_of_le_of_ne lower (Ne.symm (ind (t+R) positive n))
  have acc : b^(n+1) < r := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_right b
      (lower.trans (Nat.pow_le_pow_right (by omega) (by omega)))).trans_lt big
  have hr : 2 ≤ r := by omega
  have move := echoHigh_move H k ha hb lo upper acc near
  unfold EchoPowerCut
  rw [show t+h+R = t+R+h by omega]
  refine transfer h hh r (b^j) t ht speed near _ _ move ?_
  intro u v old
  exact loss.envelope ha late hr near old
    ((move _ _).mpr ⟨u,v,old,rfl,rfl⟩)

end
end FixedQuery.Astra
