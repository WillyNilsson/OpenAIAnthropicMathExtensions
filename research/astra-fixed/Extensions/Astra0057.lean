import Extensions.Astra0056

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def threePeriodProbe (B q p : ℕ) : Bool :=
  decide (0 < p ∧ p ≤ q ∧
    (threePowTrace B q q).1 = (threePowTrace B q (q+p)).1)

theorem three_period_probe_exists (B : ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ p : ℕ, threePeriodProbe B q p = true := by
  obtain ⟨p,hp,hpq,hpow⟩ := three_power_period B hq
  refine ⟨p,?_⟩
  rw [threePeriodProbe,decide_eq_true_iff,
    (three_pow_trace B q q).1,(three_pow_trace B q (q+p)).1]
  exact ⟨hp,hpq,hpow q (q+p) le_rfl (by omega) (by rw [Nat.add_mod_right])⟩

theorem three_period_probe {B q p : ℕ} (hq : 0 < q)
    (h : threePeriodProbe B q p = true) :
    0 < q*p ∧ q*p ≤ q*q ∧ ThreeReadPeriod B q (q*p) := by
  rw [threePeriodProbe,decide_eq_true_iff,
    (three_pow_trace B q q).1,(three_pow_trace B q (q+p)).1] at h
  obtain ⟨hp,hpq,he⟩ := h
  have step (n : ℕ) (hn : q ≤ n) :
      B^(n+p) % q = B^n % q := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show q+r+p = q+p+r by omega,pow_add B (q+p) r,pow_add B q r,
      Nat.mul_mod (B^(q+p)) (B^r),Nat.mul_mod (B^q) (B^r),he]
  have many (n : ℕ) (hn : q ≤ n) (k : ℕ) :
      B^(n+p*k) % q = B^n % q := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,step _ (by omega),ih]
  refine ⟨Nat.mul_pos hq hp,Nat.mul_le_mul_left q hpq,?_⟩
  intro i j hij
  rcases hij with rfl | ⟨hi,hj,hr⟩
  · simp
  obtain ⟨h₁,h₂⟩ := three_rem_factor hr
  have hx : i+p*(j/p) = j+p*(i/p) := by
    have := Nat.mod_add_div i p
    have := Nat.mod_add_div j p
    omega
  have hy : B^i % q = B^j % q :=
    (many i hi (j/p)).symm.trans
      ((congrArg (fun n => B^n % q) hx).trans (many j hj (i/p)))
  have hm : (i*B^i) % q = (j*B^j) % q := by
    rw [Nat.mul_mod,Nat.mul_mod j (B^j),h₁,hy]
  have quot (n : ℕ) :
      ((n % q : ℕ) : ℤ) + (q : ℤ) * ((n / q : ℕ) : ℤ) = (n : ℤ) := by
    simpa only [Int.natCast_add,Int.natCast_mul] using
      congrArg (fun x : ℕ => (x : ℤ)) (Nat.mod_add_div n q)
  have hi' := quot (i*B^i)
  have hj' := quot (j*B^j)
  rw [hm] at hi'
  simp only [Int.natCast_mul,Int.natCast_pow] at hi' hj'
  refine ⟨((i*B^i/q : ℕ) : ℤ) - ((j*B^j/q : ℕ) : ℤ),?_⟩
  rw [mul_sub]
  unfold Three.A
  omega

theorem three_trace_width (n : ℕ) :
    n < 2^(threePowTrace 2 1 n).2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact Nat.pow_pos (by omega)
    have hh := ih (n/2) (by omega)
    rw [threePowTrace,if_neg hn]
    change n < 2^((threePowTrace 2 1 (n/2)).2+1)
    rw [pow_succ]
    omega

theorem three_digit_sign {x : ℕ} {a b : ℤ}
    (ha : a ≠ 0) (hb : b.natAbs < x) (s : Three.Sign) :
    s.matchesValue (a * (x : ℤ) + b) ↔ s.matchesValue a := by
  have h : b.natAbs < (a * (x : ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact hb.trans_le (Nat.le_mul_of_pos_left _ (by omega))
  have he : s.matchesValue (a * (x : ℤ) + b) ↔
      s.matchesValue (a * (x : ℤ)) := by
    cases s <;> simp only [Three.Sign.matchesValue] <;> omega
  exact he.trans (three_sign_scale_pos (by omega) s)

theorem three_quadratic_high {x : ℕ} {a b c : ℤ}
    (hx : b.natAbs+c.natAbs < x) (s : Three.Sign) :
    s.matchesValue ((a * (x : ℤ) + b) * (x : ℤ) + c) ↔
      s.matchesValue (if a = 0 then if b = 0 then c else b else a) := by
  by_cases ha : a = 0
  · rw [if_pos ha,ha,zero_mul,zero_add]
    by_cases hb : b = 0
    · rw [if_pos hb,hb,zero_mul,zero_add]
    rw [if_neg hb]
    exact three_digit_sign hb (by omega) s
  rw [if_neg ha]
  have h : b.natAbs < (a * (x : ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact lt_of_lt_of_le (show b.natAbs < x by omega)
      (Nat.le_mul_of_pos_left _ (by omega))
  have hn : a * (x : ℤ) + b ≠ 0 := by omega
  exact (three_digit_sign (x := x) (b := c) hn (by omega) s).trans
    (three_digit_sign ha (by omega) s)

def threeQuadraticClip (B d : ℕ) (a b c : ℤ) : ℤ :=
  let k := (threePowTrace 2 1 (b.natAbs+c.natAbs)).2
  let x := ((B^(min d k) : ℕ) : ℤ)
  (a*x+b)*x+c

theorem three_quadratic_clip {B : ℕ} (hB : 2 ≤ B)
    (d : ℕ) (a b c : ℤ) (s : Three.Sign) :
    s.matchesValue (threeQuadraticClip B d a b c) ↔
      s.matchesValue ((a * (B : ℤ)^d + b) * (B : ℤ)^d + c) := by
  let k := (threePowTrace 2 1 (b.natAbs+c.natAbs)).2
  have hk : b.natAbs+c.natAbs < B^k :=
    (three_trace_width _).trans_le (Nat.pow_le_pow_left hB k)
  unfold threeQuadraticClip
  change s.matchesValue ((a * ((B^(min d k) : ℕ) : ℤ) + b) *
    ((B^(min d k) : ℕ) : ℤ) + c) ↔ _
  by_cases hd : d ≤ k
  · rw [min_eq_left hd,Int.natCast_pow]
  rw [min_eq_right (show k ≤ d by omega),← Int.natCast_pow]
  have hh := hk.trans_le (Nat.pow_le_pow_right (by omega : 0 < B)
    (show k ≤ d by omega))
  exact (three_quadratic_high hk s).trans (three_quadratic_high hh s).symm

def threeLiftPoly (B d e u v r : ℕ) (a b c : ℤ) : ℤ :=
  let w := a * (B : ℤ)^e
  threeQuadraticClip B d ((w+b)*u)
    ((w+b)*r + (w*((d+e : ℕ) : ℤ)+b*d)*v + c*u) (c*r)

theorem three_lift_poly {B d e u v r n : ℕ}
    (hB : 2 ≤ B) (hv : 0 < v) (hn : v*n = u*B^d+r)
    (a b c : ℤ) (s : Three.Sign) :
    s.matchesValue (threeLiftPoly B d e u v r a b c) ↔
      s.matchesValue (Three.row B a b c (n+d+e) (n+d) n) := by
  have he := congrArg (fun x : ℕ => (x : ℤ)) hn
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at he
  unfold threeLiftPoly
  rw [three_quadratic_clip hB]
  let w := a * (B : ℤ)^e
  have fac :
      (((w+b)*u * (B : ℤ)^d +
        ((w+b)*r + (w*((d+e : ℕ) : ℤ)+b*d)*v + c*u)) *
        (B : ℤ)^d + c*r) =
      (threeSlope B d e a b c * (n : ℤ) + threeIntercept B d e a b) * v := by
    calc
      _ = ((w+b)*(B : ℤ)^d+c) * ((u : ℤ)*(B : ℤ)^d+r) +
          (w*((d+e : ℕ) : ℤ)+b*d)*(B : ℤ)^d*v := by ring
      _ = _ := by
        rw [← he]
        simp only [w,threeSlope,threeIntercept,Int.natCast_add,pow_add]
        ring
  rw [fac]
  exact (three_sign_scale_pos (by omega) s).trans
    (three_affine_sign hB n d e a b c s)

def threeLiftSign (B K d e u v r : ℕ) (a b c : ℤ) : ℤ :=
  if K < e ∧ a ≠ 0 then a
  else threeLiftPoly B d (min e K) u v r a b c

theorem three_lift_sign {B K d e u v r n : ℕ} {a b c : ℤ}
    (hB : 2 ≤ B) (hv : 0 < v) (hn : v*n = u*B^d+r)
    (hb : b.natAbs < 2^K) (hc : c.natAbs < 2^K) (s : Three.Sign) :
    s.matchesValue (threeLiftSign B K d e u v r a b c) ↔
      s.matchesValue (Three.row B a b c (n+d+e) (n+d) n) := by
  unfold threeLiftSign
  by_cases h : K < e ∧ a ≠ 0
  · rw [if_pos h]
    have hx : 2^(K+1) ≤ B^e :=
      (Nat.pow_le_pow_left hB (K+1)).trans
        (Nat.pow_le_pow_right (by omega : 0 < B) h.1)
    rw [pow_succ] at hx
    have hpow : b.natAbs+c.natAbs < B^e := by omega
    have hp := three_top_sign (m := n) (d := d) (e := e)
      hB h.2 (by omega) hpow
    have hm := three_top_sign (m := n) (d := d) (e := e)
      (a := -a) (b := -b) (c := -c) hB (by omega) (by omega)
      (by simpa only [Int.natAbs_neg] using hpow)
    rw [show Three.row B (-a) (-b) (-c) (n+d+e) (n+d) n =
      -Three.row B a b c (n+d+e) (n+d) n by unfold Three.row; ring] at hm
    cases s <;> simp only [Three.Sign.matchesValue] <;> omega
  rw [if_neg h,three_lift_poly hB hv hn]
  by_cases he : e ≤ K
  · rw [min_eq_left he]
  have ha : a = 0 := by omega
  simp only [Three.row,ha,zero_mul]

end
end FixedQuery.Astra
