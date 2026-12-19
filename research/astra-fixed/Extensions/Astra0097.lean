import Extensions.Astra0096

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem echoSignViaGap {p q r : ℕ} {u v : ℤ}
    (hp : 0 < p) (small : v.natAbs < r)
    (near : r*((q : ℤ)-p).natAbs ≤ p)
    (zero : u+v = 0 → v = 0) :
    (0 < u+v ↔ 0 < (p : ℤ)*u+(q : ℤ)*v) ∧
    (u+v < 0 ↔ (p : ℤ)*u+(q : ℤ)*v < 0) := by
  have err : (((q : ℤ)-p)*v).natAbs < p := by
    rw [Int.natAbs_mul,Nat.mul_comm]
    by_cases e : ((q : ℤ)-p).natAbs = 0
    · simpa [e] using hp
    exact (Nat.mul_lt_mul_of_pos_right small (Nat.pos_of_ne_zero e)).trans_le near
  have eq : (p : ℤ)*u+(q : ℤ)*v =
      (p : ℤ)*(u+v)+((q : ℤ)-p)*v := by
    rw [mul_add,sub_mul]
    omega
  rw [eq]
  rcases lt_trichotomy (u+v) 0 with neg | z | pos
  · have e := mul_le_mul_of_nonneg_left (show u+v ≤ -1 by omega)
      (show (0 : ℤ) ≤ p by omega)
    rw [mul_neg_one] at e
    omega
  · have hv := zero z
    have hu : u = 0 := by omega
    simp [hu,hv]
  · have e := mul_le_mul_of_nonneg_left (show 1 ≤ u+v by omega)
      (show (0 : ℤ) ≤ p by omega)
    rw [mul_one] at e
    omega

theorem EchoPairLoss.signReturn {L : ℕ → ℕ} {a b H k s t h j r : ℕ}
    {u v : ℤ} (loss : EchoPairLoss L a b H k s)
    (ha : 2 ≤ a) (ht : s ≤ t) (high : EchoHigh a b H k t u v)
    (small : v.natAbs < r)
    (near : r*((b^j : ℕ)-(a^h : ℕ) : ℤ).natAbs ≤ a^h) :
    (0 < u+v ↔ 0 < (a^h : ℕ)*u+(b^j : ℕ)*v) ∧
    (u+v < 0 ↔ (a^h : ℕ)*u+(b^j : ℕ)*v < 0) := by
  apply echoSignViaGap (Nat.pow_pos (by omega : 0 < a)) small near
  intro z
  by_contra bad
  have pos : 0 < max u.natAbs v.natAbs := by omega
  obtain ⟨m,bin⟩ := echoBin_exists ha pos
  have e := loss t ht u v high m bin
  rw [z,Int.natAbs_zero,Nat.zero_mul] at e
  exact (Nat.pow_pos (by omega : 0 < a) : 0 < a^m).not_ge e

structure EchoCutCopy (a b H k K R T Y h j : ℕ) : Prop where
  cuts : ∀ t ≤ T, EchoPowerCut a b H k K R t ↔ EchoPowerCut a b H k K R (t+h)
  bits : ∀ t ≤ T, echoWindowBit a b H k K R t = echoWindowBit a b H k K R (t+h)
  second : ∀ t ≤ T, 0 < t → ∀ i,
    a^(t+h) ≤ b^i ↔ ∃ m, a^t ≤ b^m ∧ i = m+j
  signs : ∀ u v : ℤ, EchoHigh a b H k R u v → v.natAbs ≤ Y →
    (0 < u+v ↔ 0 < (a^h : ℕ)*u+(b^j : ℕ)*v) ∧
    (u+v < 0 ↔ (a^h : ℕ)*u+(b^j : ℕ)*v < 0)

variable {a b C H k K R P : ℕ}

theorem echoCutCopies (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n)
    (near : EchoNearBound a b C)
    (hr : echoRadius a b C H k K ≤ R) (hp : 0 < P) (T Y N : ℕ) :
    ∃ h j : ℕ, N < h ∧ N < j ∧ P ∣ h ∧ P ∣ j ∧
      EchoCutCopy a b H k K R T Y h j := by
  obtain ⟨pos,hl,loss,_⟩ := echoRadius_spec ha hb ind near H k K
  obtain ⟨M,transfer⟩ := hl.powerCutTransfer ha hb ind loss 2 K T R
  obtain ⟨S,returns⟩ := echoSimultaneousReturn ha hb hp (N+M)
  let r := S+a^(T+R)*b+Y+1
  have big : a^(T+R)*b < r := by unfold r; omega
  have ry : Y < r := by unfold r; omega
  obtain ⟨h,j,hh,hj,ph,pj,speed,close⟩ :=
    returns r (by unfold r; omega)
  have cuts (t : ℕ) (ht : t ≤ T) :
      EchoPowerCut a b H k K R t ↔ EchoPowerCut a b H k K R (t+h) :=
    transfer h (by omega) r j big speed close t ht (by omega) (by omega)
  refine ⟨h,j,by omega,by omega,ph,pj,cuts,?_,?_,?_⟩
  · intro t ht
    have bit := (echoPowerBit_spec ha hb ind near H k K R hr).1
    have e := (bit t).trans ((cuts t ht).trans (bit (t+h)).symm)
    revert e
    cases echoWindowBit a b H k K R t <;>
      cases echoWindowBit a b H k K R (t+h) <;> simp
  · intro t ht pt
    obtain ⟨n,lower,upper⟩ :=
      echoBin_exists hb (Nat.pow_pos (by omega : 0 < a) : 0 < a^t)
    have lo : b^n < a^t := lt_of_le_of_ne lower (Ne.symm (ind t pt n))
    have acc : b^(n+1) < r := by
      rw [pow_succ]
      exact (Nat.mul_le_mul_right b
        (lower.trans (Nat.pow_le_pow_right (by omega) (by omega)))).trans_lt big
    exact echoSecondRay ha hb lo upper acc close
  · intro u v high bound
    exact loss.signReturn ha hr high (bound.trans_lt ry) close

theorem echoGoodMultiples (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n)
    (near : EchoNearBound a b C)
    (hr : echoRadius a b C H k K ≤ R) (hp : 0 < P) (N : ℕ) :
    ∃ h > N, P ∣ h ∧ ∀ t ≤ R, EchoPowerCut a b H k K R (h+t) := by
  obtain ⟨h,j,hh,_,ph,_,copy⟩ := echoCutCopies ha hb ind near hr hp R 0 N
  have seed := ((echoRadius_spec ha hb ind near H k K).2.2.2 R hr).1
  refine ⟨h,hh,ph,?_⟩
  intro t ht
  rw [Nat.add_comm h t]
  exact (copy.cuts t ht).mp (seed t ht)

end
end FixedQuery.Astra
