import Extensions.Astra0045

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def threeGapSlope (B e : ℕ) (a b : ℤ) : ℤ :=
  a * (B : ℤ)^e + b

def threeGapBracket (B e : ℕ) (a b : ℤ) (k : ℕ) : ℤ :=
  threeGapSlope B e a b * (k : ℤ) + -(b * (e : ℤ))

def threeLexValue (x c : ℤ) (m : ℕ) : ℤ :=
  if x = 0 then (if m = 0 then 0 else c) else x

theorem three_bracket_control {a h : ℤ} {m k U : ℕ}
    (hm : m ≤ k) (hcase : m ≤ U ∨ (a ≠ 0 ∧ h.natAbs ≤ U))
    (hx : a * (k : ℤ) + h ≠ 0) :
    m ≤ (a * (k : ℤ) + h).natAbs * (U+1) := by
  have hp : 0 < (a * (k : ℤ) + h).natAbs := by omega
  have hu := Nat.le_mul_of_pos_left U hp
  rw [Nat.mul_succ]
  rcases hcase with hsmall | ⟨ha,hh⟩
  · omega
  have hk : k ≤ (a * (k : ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem three_sign_scale_pos {x y : ℤ} (hy : 0 < y) (s : Three.Sign) :
    s.matchesValue (x*y) ↔ s.matchesValue x := by
  have hp := three_pos_factor (v := x) hy
  have hn := three_pos_factor (v := -x) hy
  rw [neg_mul] at hn
  cases s <;> simp only [Three.Sign.matchesValue] <;> omega

theorem three_lex_scaled {x c w : ℤ} {m U : ℕ}
    (hw : 0 < w) (hc : c.natAbs * (U+1) < w.natAbs)
    (hx : x ≠ 0 → m ≤ x.natAbs * (U+1)) (s : Three.Sign) :
    s.matchesValue (x*w + c * (m : ℤ)) ↔
      s.matchesValue (threeLexValue x c m) := by
  by_cases hz : x = 0
  · subst x
    by_cases hm : m = 0
    · simp [threeLexValue,hm]
    simp only [threeLexValue,if_neg hm,zero_mul,zero_add]
    exact three_sign_scale_pos (by omega) s
  have hstrict : (c * (m : ℤ)).natAbs < (x*w).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul]
    calc
      _ ≤ c.natAbs * (x.natAbs * (U+1)) :=
        Nat.mul_le_mul_left _ (hx hz)
      _ = x.natAbs * (c.natAbs * (U+1)) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hc (by omega)
  have hkeep : s.matchesValue (x*w + c * (m : ℤ)) ↔
      s.matchesValue (x*w) := by
    cases s <;> simp only [Three.Sign.matchesValue] <;> omega
  rw [threeLexValue,if_neg hz,hkeep]
  exact three_sign_scale_pos hw s

theorem three_row_lex {B m d e U : ℕ} {a b c : ℤ}
    (hB : 2 ≤ B) (hd : c.natAbs * (U+1) < B^d)
    (hcase : m ≤ U ∨
      (threeGapSlope B e a b ≠ 0 ∧ b.natAbs * e ≤ U))
    (s : Three.Sign) :
    s.matchesValue (Three.row B a b c (m+d+e) (m+d) m) ↔
      s.matchesValue (threeLexValue
        (threeGapBracket B e a b (m+d+e)) c m) := by
  have heq : threeSlope B d e a b c * (m : ℤ) +
      threeIntercept B d e a b =
      threeGapBracket B e a b (m+d+e) * (B : ℤ)^d + c * (m : ℤ) := by
    simp only [threeSlope,threeIntercept,threeGapBracket,threeGapSlope,
      Int.natCast_add,pow_add]
    ring
  rw [← three_affine_sign hB,heq]
  refine three_lex_scaled (U := U)
    (pow_pos (by omega : (0 : ℤ) < B) d) ?_ ?_ s
  · simpa only [Int.natAbs_pow,Int.natAbs_natCast] using hd
  · unfold threeGapBracket
    apply three_bracket_control (by omega)
    simpa only [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] using hcase

theorem three_slide_middle {B q P D U m d e : ℕ} {l : List ThreeTest}
    (hB : 2 ≤ B) (hq : 0 < q) (hP : 0 < P)
    (hp : ThreeReadPeriod B q P)
    (hD : q ≤ D) (hd : D ≤ d) (hm : q ≤ m) (hu : m+d ≤ U)
    (hpow : (threeLoad l).1 * (U+1) < B^D)
    (h : threeFits B q l m d e) :
    ∃ n f : ℕ, D ≤ f ∧ f < D+P ∧ m ≤ n ∧ n+f = m+d ∧
      ThreePhase q P m n ∧ ThreePhase q P d f ∧
      threeFits B q l n f e := by
  let t := (d-D) / P
  let f := D + (d-D) % P
  let n := m + P*t
  have hf : D ≤ f := by unfold f; omega
  have hl : f < D+P := by
    have hr := Nat.mod_lt (d-D) hP
    unfold f
    omega
  have he : d = f + P*t := by
    have hr := Nat.mod_add_div (d-D) P
    unfold f t
    omega
  have hmn : m ≤ n := by unfold n; omega
  have hmid : n+f = m+d := by unfold n; omega
  have hnphase : ThreePhase q P m n := by
    refine Or.inr ⟨hm,by omega,?_⟩
    unfold n
    rw [Nat.add_mul_mod_self_left]
  have hfphase : ThreePhase q P d f := by
    refine Or.inr ⟨by omega,by omega,?_⟩
    rw [he,Nat.add_mul_mod_self_left]
  refine ⟨n,f,hf,hl,hmn,hmid,hnphase,hfphase,?_⟩
  intro u ht
  cases u with
  | residue a b c r =>
    exact three_residue_move hp hnphase hfphase (Or.inl rfl)
      a b c r (h (.residue a b c r) ht)
  | sign a b c s =>
    have hc := ((three_load_spec l).2 a b c s ht).2.1
    have bound (j : ℕ) (hj : D ≤ j) : c.natAbs * (U+1) < B^j :=
      (Nat.mul_le_mul_right _ hc).trans_lt
        (hpow.trans_le (Nat.pow_le_pow_right (by omega : 0 < B) hj))
    have hv := h (.sign a b c s) ht
    have hmlex := three_row_lex (a := a) (b := b) (e := e) (m := m)
      hB (bound d hd) (Or.inl (by omega)) s
    have hnlex := three_row_lex (a := a) (b := b) (e := e) (m := n)
      hB (bound f hf) (Or.inl (by omega)) s
    rw [ThreeTest.holds,hmlex] at hv
    rw [ThreeTest.holds,hnlex,hmid]
    simpa only [threeLexValue,if_neg (show m ≠ 0 by omega),
      if_neg (show n ≠ 0 by omega)] using hv

end
end FixedQuery.Astra
