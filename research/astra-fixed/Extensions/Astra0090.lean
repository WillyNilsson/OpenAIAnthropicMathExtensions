import Extensions.Astra0089

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

structure EchoWeight (w : ℕ → ℕ) : Prop where
  mul : ∀ x y : ℕ, 0 < x → 0 < y → w (x*y) = w x + w y
  small : ∀ x : ℕ, 0 < x → 2^(w x) ≤ x

variable {w : ℕ → ℕ} {a b : ℕ}

theorem EchoWeight.le (hw : EchoWeight w) {x : ℕ} (hx : 0 < x) :
    w x ≤ x := by
  have := (echoTwoPow (w x)).trans (hw.small x hx)
  omega

theorem EchoWeight.power (hw : EchoWeight w) {x : ℕ} (hx : 0 < x)
    (n : ℕ) : w (x^n) = n*w x := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.zero_mul]
    have := (echoTwoPow (w 1)).trans (hw.small 1 (by decide))
    omega
  | succ n ih =>
    rw [pow_succ,hw.mul _ _ (Nat.pow_pos hx) hx,ih,Nat.succ_mul]

theorem EchoWeight.cap (hw : EchoWeight w) {x d : ℕ}
    (hx : 0 < x) (size : x ≤ a^d) : w x ≤ a*d := by
  have inc : a ≤ 2^a := (Nat.le_succ a).trans (echoTwoPow a)
  have bound := (hw.small x hx).trans
    (size.trans (Nat.pow_le_pow_left inc d))
  rw [← pow_mul] at bound
  by_contra bad
  exact (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ))
    (by omega : a*d < w x)).not_ge bound

theorem echoDetBound {i j A B C D E t : ℕ}
    (det : C*B < A*D) (hb : B ≤ t) (hd : D ≤ t)
    (first : i*A ≤ j*B+E) (second : j*D ≤ i*C+E) :
    i ≤ 2*(E*t) := by
  have gap := Nat.mul_le_mul_left i (show C*B+1 ≤ A*D from det)
  rw [Nat.mul_succ,← Nat.mul_assoc i C B,← Nat.mul_assoc i A D] at gap
  have left := Nat.mul_le_mul_right D first
  have right := Nat.mul_le_mul_right B second
  rw [Nat.add_mul,mul_right_comm j B D] at left
  rw [Nat.add_mul] at right
  have ub := Nat.mul_le_mul_left E hb
  have ud := Nat.mul_le_mul_left E hd
  omega

def EchoSeparating : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → x ≠ y →
    ∃ w : ℕ → ℕ, EchoWeight w ∧ w x ≠ w y

theorem echoIndependentRows (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n)
    (sep : EchoSeparating) :
    ∃ f g : ℕ → ℕ, EchoWeight f ∧ EchoWeight g ∧
      f a*g b ≠ g a*f b := by
  have pa : 0 < a := by omega
  have pb : 0 < b := by omega
  obtain ⟨f,hf,diff⟩ := sep b 1 pb (by decide) (by omega)
  have pos : 0 < f b := by
    have := (echoTwoPow (f 1)).trans (hf.small 1 (by decide))
    omega
  obtain ⟨g,hg,ne⟩ := sep (a^(f b)) (b^(f a))
    (Nat.pow_pos pa) (Nat.pow_pos pb) (ind (f b) pos (f a))
  rw [hg.power pa,hg.power pb,Nat.mul_comm (f b) (g a)] at ne
  exact ⟨f,g,hf,hg,ne.symm⟩

theorem echoExponentBound {f g : ℕ → ℕ} {i j x y d : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hf : EchoWeight f) (hg : EchoWeight g)
    (det : f a*g b ≠ g a*f b)
    (px : 0 < x) (py : 0 < y)
    (hx : x ≤ a^d) (hy : y ≤ a^d)
    (eq : x*a^i = y*b^j) :
    i ≤ 2*a*b*d := by
  have row (v : ℕ → ℕ) (hv : EchoWeight v) :
      i*v a ≤ j*v b+a*d ∧ j*v b ≤ i*v a+a*d := by
    have e := congrArg v eq
    rw [hv.mul _ _ px (Nat.pow_pos ha),hv.mul _ _ py (Nat.pow_pos hb),
      hv.power ha,hv.power hb] at e
    have left := hv.cap px hx
    have right := hv.cap py hy
    omega
  rw [show 2*a*b*d = 2*(a*d*b) by ac_rfl]
  rcases lt_or_gt_of_ne det with lt | gt
  · exact echoDetBound lt (hg.le hb) (hf.le hb)
      (row g hg).1 (row f hf).2
  · exact echoDetBound gt (hf.le hb) (hg.le hb)
      (row f hf).1 (row g hg).2

theorem echoZeroBound_of_rows {f g : ℕ → ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hf : EchoWeight f) (hg : EchoWeight g)
    (det : f a*g b ≠ g a*f b) :
    EchoZeroBound a b (2*a*b+1) := by
  intro m d u v hu hv bin zero
  obtain ⟨i,x,hx,eu⟩ := hu
  obtain ⟨j,y,hy,ev⟩ := hv
  have same : u.natAbs = v.natAbs := by omega
  have low := bin.1
  rw [max_eq_left same.ge,eu,Int.natAbs_mul] at low
  have eq : x.natAbs*a^i = y.natAbs*b^j := by
    rw [eu,ev,Int.natAbs_mul,Int.natAbs_mul] at same
    exact same
  have pos : 0 < x.natAbs*a^i :=
    (Nat.pow_pos (by omega : 0 < a)).trans_le low
  have nonzero (z n : ℕ) (p : 0 < z*n) : 0 < z := by
    by_contra bad
    rw [show z = 0 by omega,Nat.zero_mul] at p
    exact (Nat.lt_irrefl _ p)
  have px := nonzero _ _ pos
  rw [eq] at pos
  have py := nonzero _ _ pos
  have exp := echoExponentBound (by omega : 0 < a) (by omega : 0 < b)
    hf hg det px py hx hy eq
  have bound : a^m ≤ a^(d+i) := by
    rw [pow_add]
    exact low.trans (Nat.mul_le_mul_right _ hx)
  have le : m ≤ d+i := by
    by_contra bad
    exact (Nat.pow_lt_pow_right (by omega : 1 < a)
      (by omega : d+i < m)).not_ge bound
  rw [Nat.mul_succ,Nat.succ_mul (2*a*b) d]
  omega

theorem echoZeroBound_of_separation (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n)
    (sep : EchoSeparating) :
    EchoZeroBound a b (2*a*b+1) := by
  obtain ⟨_,_,hf,hg,det⟩ := echoIndependentRows ha hb ind sep
  exact echoZeroBound_of_rows ha hb hf hg det

end
end FixedQuery.Astra
