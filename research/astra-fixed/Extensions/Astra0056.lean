import Extensions.Astra0055

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def threeLiftRem (B d u v r P : ℕ) : ℕ :=
  (u * (threePowTrace B (v*P) d).1 + r) % (v*P)

theorem three_lift_rem (B d u v r P : ℕ) :
    threeLiftRem B d u v r P = (u*B^d+r) % (v*P) := by
  unfold threeLiftRem
  rw [(three_pow_trace B (v*P) d).1]
  rw [Nat.add_mod,Nat.add_mod (u*B^d) r,
    Nat.mul_mod u (B^d % (v*P)),Nat.mod_mod,← Nat.mul_mod]

theorem three_lift_integral (B d u v r P : ℕ) :
    v ∣ threeLiftRem B d u v r P ↔
      ∃ n : ℕ, v*n = u*B^d+r := by
  rw [three_lift_rem]
  constructor
  · intro h
    have hd : v ∣ v*P*((u*B^d+r)/(v*P)) :=
      dvd_mul_of_dvd_left (dvd_mul_right v P) _
    have hs := dvd_add h hd
    rw [Nat.mod_add_div] at hs
    obtain ⟨n,hn⟩ := hs
    exact ⟨n,hn.symm⟩
  · rintro ⟨n,hn⟩
    rw [← hn,Nat.mul_mod_mul_left]
    exact dvd_mul_right _ _

theorem three_lift_decode {B d u v r n : ℕ} (hv : 0 < v)
    (hn : v*n = u*B^d+r) (P : ℕ) :
    threeLiftRem B d u v r P / v = n % P := by
  rw [three_lift_rem,← hn,Nat.mul_mod_mul_left,Nat.mul_div_cancel_left _ hv]

theorem three_clip_numerator {B : ℕ} (hB : 2 ≤ B) (d u r k : ℕ) :
    u*B^(min d k)+r = u*B^d+r ∨
      (2^k ≤ u*B^(min d k)+r ∧ 2^k ≤ u*B^d+r) := by
  by_cases hd : d ≤ k
  · exact Or.inl (by rw [min_eq_left hd])
  by_cases hu : u = 0
  · exact Or.inl (by simp [hu])
  rw [min_eq_right (by omega : k ≤ d)]
  have hl := (Nat.pow_le_pow_left hB k).trans
    (Nat.le_mul_of_pos_left (B^k) (by omega : 0 < u))
  have hh := Nat.mul_le_mul_left u
    (Nat.pow_le_pow_right (by omega : 0 < B) (by omega : k ≤ d))
  exact Or.inr ⟨by omega,by omega⟩

def threeLiftPass (B d u v r P k T : ℕ) : Bool :=
  decide (v ∣ threeLiftRem B d u v r P) &&
    decide (v*T ≤ u*B^(min d k)+r)

theorem three_lift_pass {B d u v r P k T : ℕ}
    (hB : 2 ≤ B) (hv : 0 < v) (hk : v*T ≤ 2^k) :
    threeLiftPass B d u v r P k T = true ↔
      ∃ n : ℕ, v*n = u*B^d+r ∧ T ≤ n := by
  rw [threeLiftPass,Bool.and_eq_true,decide_eq_true_iff,
    decide_eq_true_iff,three_lift_integral]
  have hc : v*T ≤ u*B^(min d k)+r ↔ v*T ≤ u*B^d+r := by
    rcases three_clip_numerator hB d u r k with he | ⟨hl,hh⟩ <;> omega
  rw [hc]
  constructor
  · rintro ⟨⟨n,hn⟩,ht⟩
    refine ⟨n,hn,?_⟩
    by_contra h
    have := Nat.mul_lt_mul_of_pos_left (by omega : n < T) hv
    omega
  · rintro ⟨n,hn,ht⟩
    exact ⟨⟨n,hn⟩,hn ▸ Nat.mul_le_mul_left v ht⟩

def threeLiftRep (B d u v r P k q : ℕ) : ℕ :=
  if v*q ≤ u*B^(min d k)+r then
    q*P + threeLiftRem B d u v r P / v
  else (u*B^(min d k)+r) / v

theorem three_lift_phase {B d u v r P k q n : ℕ}
    (hB : 2 ≤ B) (hv : 0 < v) (hP : 0 < P)
    (hk : v*q ≤ 2^k) (hn : v*n = u*B^d+r) :
    ThreePhase q P n (threeLiftRep B d u v r P k q) ∧
      threeLiftRep B d u v r P k q < q*P+P := by
  have hq := Nat.le_mul_of_pos_right q hP
  unfold threeLiftRep
  by_cases h : v*q ≤ u*B^(min d k)+r
  · rw [if_pos h,three_lift_decode hv hn]
    have hlarge : v*q ≤ v*n := by
      rcases three_clip_numerator hB d u r k with he | ⟨hl,hh⟩ <;> omega
    have hqn : q ≤ n := by
      by_contra hx
      exact (not_lt_of_ge hlarge)
        (Nat.mul_lt_mul_of_pos_left (by omega : n < q) hv)
    have hr := Nat.mod_lt n hP
    refine ⟨Or.inr ⟨hqn,by omega,?_⟩,by omega⟩
    rw [Nat.add_mod (q*P)]
    simp
  · rw [if_neg h]
    have he : u*B^(min d k)+r = v*n := by
      rcases three_clip_numerator hB d u r k with he | ⟨hl,hh⟩ <;> omega
    have hnq : n < q := by
      by_contra hx
      exact h (he.symm ▸ Nat.mul_le_mul_left v (by omega : q ≤ n))
    rw [he,Nat.mul_div_cancel_left _ hv]
    exact ⟨Or.inl rfl,by omega⟩

def threeLiftResidue (B q P k d e u v r : ℕ) (a b c z : ℤ) : Bool :=
  let i := threeLiftRep B d u v r P k q
  decide ((q : ℤ) ∣ a * threeModReading B q (i+d+e) +
    b * threeModReading B q (i+d) + c * threeModReading B q i - z)

theorem three_lift_residue {B q P k d e u v r n : ℕ}
    (hB : 2 ≤ B) (hv : 0 < v) (hP : 0 < P)
    (hp : ThreeReadPeriod B q P) (hk : v*q ≤ 2^k)
    (hn : v*n = u*B^d+r) (a b c z : ℤ) :
    threeLiftResidue B q P k d e u v r a b c z = true ↔
      (q : ℤ) ∣ Three.row B a b c (n+d+e) (n+d) n - z := by
  let i := threeLiftRep B d u v r P k q
  have hni : ThreePhase q P n i :=
    (three_lift_phase hB hv hP hk hn).1
  have hin : ThreePhase q P i n := by
    rcases hni with he | ⟨hl,hr,he⟩
    · exact Or.inl he.symm
    · exact Or.inr ⟨hr,hl,he.symm⟩
  unfold threeLiftResidue
  rw [decide_eq_true_iff,three_mod_row]
  constructor
  · intro h
    exact three_residue_move hp hin (Or.inl rfl) (Or.inl rfl) a b c z h
  · intro h
    exact three_residue_move hp hni (Or.inl rfl) (Or.inl rfl) a b c z h

end
end FixedQuery.Astra
