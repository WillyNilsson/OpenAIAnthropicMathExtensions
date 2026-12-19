import Extensions.Astra0082

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {L : ℕ → ℕ}

theorem echoTopCap {a m h C x : ℕ} (ha : 2 ≤ a)
    (low : a^m ≤ x*a^(L m)) (small : x ≤ a^C*a^h) :
    m ≤ h+L m+C := by
  have le : a^m ≤ a^(h+L m+C) := by
    calc
      _ ≤ x*a^(L m) := low
      _ ≤ a^C*a^h*a^(L m) := Nat.mul_le_mul_right _ small
      _ = _ := by rw [pow_add,pow_add]; ac_rfl
  by_contra bad
  exact (Nat.pow_lt_pow_right (by omega : 1 < a)
    (by omega : h+L m+C < m)).not_ge le

theorem EchoLoss.returnMargin (hl : EchoLoss L)
    (a D C E F : ℕ) (ha : 2 ≤ a) :
    ∃ N, ∀ h ≥ N, ∀ r m M x y T : ℕ,
      h ≤ r^D → T < a^C → a^m ≤ x*a^(L m) →
      (x ≤ T ∨ (y ≤ T*a^h ∧ a^M ≤ y*a^(L M) ∧ h+m ≤ M+F)) →
      ∀ g : ℕ, 0 < g → x ≤ T+g →
        a^(h+m+E) < r*(g*a^h) := by
  obtain ⟨N,win⟩ := hl.window a D ((C+E)*D) (C+F) (by omega)
  refine ⟨N,?_⟩
  intro h hh r m M x y T hr ht low small g hg hx
  have scale : a^((L m+(C+E))*D) < h := by
    rw [Nat.add_mul,Nat.mul_comm (L m) D]
    rcases small with old | ⟨new,lower,align⟩
    · have cap := echoTopCap (L := L) (h := 0) (C := C) ha low
        (by simpa using old.trans ht.le)
      exact (win h hh m (by omega)).2 m (by omega)
    · have cap := echoTopCap (L := L) (h := h) (C := C) ha lower
        (new.trans (Nat.mul_le_mul_right _ ht.le))
      exact (win h hh M (by omega)).2 m (by omega)
  have factor : a^(L m+(C+E)) < r := by
    by_contra bad
    have le := Nat.pow_le_pow_left (Nat.le_of_not_gt bad) D
    rw [← pow_mul] at le
    exact scale.not_ge (hr.trans le)
  have ratio : x ≤ g*a^C := by
    calc
      _ ≤ T+g := hx
      _ ≤ g*T+g := Nat.add_le_add
        (by simpa using Nat.mul_le_mul_right T hg) le_rfl
      _ = g*(T+1) := (Nat.mul_succ g T).symm
      _ ≤ _ := Nat.mul_le_mul_left g ht
  calc
    a^(h+m+E) = a^h*a^m*a^E := by rw [pow_add,pow_add]
    _ ≤ a^h*(g*a^C*a^(L m))*a^E :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (low.trans (Nat.mul_le_mul_right _ ratio)))
    _ = a^(L m+(C+E))*(g*a^h) := by rw [pow_add,pow_add]; ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right factor
      (Nat.mul_pos hg (Nat.pow_pos (by omega)))

theorem echoScaledError (p q r z : ℕ) (u v : ℤ)
    (near : r*((q : ℤ)-p).natAbs ≤ p) (size : v.natAbs ≤ z) :
    r*((u+v).natAbs*p) ≤ r*((p : ℤ)*u+q*v).natAbs+p*z ∧
    r*((p : ℤ)*u+q*v).natAbs ≤ r*((u+v).natAbs*p)+p*z := by
  let X : ℤ := (p : ℤ)*(u+v)
  let Y : ℤ := (p : ℤ)*u+q*v
  have norm : X.natAbs = (u+v).natAbs*p := by
    unfold X
    rw [Int.natAbs_mul]
    exact Nat.mul_comm p (u+v).natAbs
  have diff : Y-X = ((q : ℤ)-p)*v := by
    unfold Y X
    rw [mul_add,sub_mul]
    omega
  have err : r*(Y-X).natAbs ≤ p*z := by
    rw [diff,Int.natAbs_mul,← Nat.mul_assoc]
    exact Nat.mul_le_mul near size
  have back := Int.natAbs_add_le Y (-(Y-X))
  rw [show Y + -(Y-X) = X by omega,Int.natAbs_neg] at back
  have forth := Int.natAbs_add_le X (Y-X)
  rw [show X+(Y-X) = Y by omega] at forth
  rw [← norm]
  constructor
  · apply (Nat.mul_le_mul_left r back).trans
    rw [Nat.mul_add]
    exact Nat.add_le_add le_rfl err
  · apply (Nat.mul_le_mul_left r forth).trans
    rw [Nat.mul_add]
    exact Nat.add_le_add le_rfl err

theorem EchoLoss.binCompare (hl : EchoLoss L)
    (a D C E F : ℕ) (ha : 2 ≤ a) :
    ∃ N, ∀ h ≥ N, ∀ (r q m M T : ℕ) (u v : ℤ),
      h ≤ r^D → T < a^C →
      r*((q : ℤ)-(a^h : ℕ)).natAbs ≤ a^h →
      v.natAbs ≤ a^(m+E) →
      let x := (u+v).natAbs
      let y := ((a^h : ℕ) * u + (q : ℤ)*v).natAbs
      a^m ≤ x*a^(L m) →
      (x ≤ T ∨ (a^M ≤ y*a^(L M) ∧ h+m ≤ M+F)) →
      (T < x → T*a^h < y) ∧ (x < T → y < T*a^h) := by
  obtain ⟨N,margin⟩ := hl.returnMargin a D C E F ha
  refine ⟨N,?_⟩
  intro h hh r q m M T u v hr ht near size x y low cap
  have error := echoScaledError (a^h) q r (a^(m+E)) u v near size
  rw [← pow_add,← Nat.add_assoc h m E] at error
  change r*(x*a^h) ≤ r*y+a^(h+m+E) ∧
    r*y ≤ r*(x*a^h)+a^(h+m+E) at error
  constructor
  · intro high
    by_contra bad
    have le := Nat.le_of_not_gt bad
    have gap := margin h hh r m M x y T hr ht low
      (Or.inr ⟨le,cap.resolve_left high.not_ge⟩) (x-T) (by omega) (by omega)
    have split : r*(x*a^h) = r*(T*a^h)+r*((x-T)*a^h) := by
      rw [← Nat.mul_add,← Nat.add_mul,Nat.add_sub_of_le high.le]
    have upper := Nat.mul_le_mul_left r le
    omega
  · intro old
    by_contra bad
    have gap := margin h hh r m M x y T hr ht low
      (Or.inl old.le) (T-x) (by omega) (by omega)
    have split : r*(T*a^h) = r*(x*a^h)+r*((T-x)*a^h) := by
      rw [← Nat.mul_add,← Nat.add_mul,Nat.add_sub_of_le old.le]
    have lower := Nat.mul_le_mul_left r (Nat.le_of_not_gt bad)
    omega

end
end FixedQuery.Astra
