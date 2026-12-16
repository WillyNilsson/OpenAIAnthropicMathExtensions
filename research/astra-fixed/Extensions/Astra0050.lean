import Extensions.Astra0049

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem three_farey_nonneg {C H X Y m n : ℕ} {h c : ℤ}
    (hX : 0 < X) (hY : 0 < Y) (hm : 0 < m) (hn : 0 < n)
    (hg : ThreeFarey C H X Y m n)
    (hh : h.natAbs ≤ H) (hc : c.natAbs ≤ C) :
    0 ≤ h * (X : ℤ) + c * m ↔ 0 ≤ h * (Y : ℤ) + c * n := by
  have hx : (0 : ℤ) < X := by omega
  have hy : (0 : ℤ) < Y := by omega
  by_cases hz : c = 0
  · subst c
    simp only [zero_mul,add_zero,three_pos_factor hx,three_pos_factor hy]
  obtain ⟨hl,hu⟩ := hg h.natAbs hh c.natAbs (by omega) hc
  have formula (u v : ℤ) : 0 ≤ u + v ↔
      (0 ≤ u ∧ v.natAbs ≤ u.natAbs) ∨
      (0 ≤ v ∧ u.natAbs ≤ v.natAbs) := by omega
  have habs (u : ℤ) (v : ℕ) :
      (u * (v : ℤ)).natAbs = u.natAbs * v := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
  have hm' : (0 : ℤ) < m := by omega
  have hn' : (0 : ℤ) < n := by omega
  simp only [formula,habs,hl,hu,three_pos_factor hx,three_pos_factor hy,
    three_pos_factor hm',three_pos_factor hn']

theorem three_farey_zero_slope {B C U m n d f e : ℕ} {a b c : ℤ}
    (hB : 2 ≤ B) (hm : 0 < m) (hn : 0 < n)
    (hs : threeGapSlope B e a b = 0)
    (hb : b.natAbs * e ≤ U) (hc : c.natAbs ≤ C)
    (hg : ThreeFarey C U (B^d) (B^f) m n) (s : Three.Sign) :
    s.matchesValue (Three.row B a b c (m+d+e) (m+d) m) ↔
    s.matchesValue (Three.row B a b c (n+f+e) (n+f) n) := by
  let x := -(b * (e : ℤ))
  have hx : x.natAbs ≤ U := by
    simpa only [x,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] using hb
  have fac (i j : ℕ) :
      threeSlope B j e a b c * (i : ℤ) + threeIntercept B j e a b =
        x * ((B^j : ℕ) : ℤ) + c * i := by
    calc
      _ = threeGapBracket B e a b (i+j+e) * (B : ℤ)^j + c * i := by
        simp only [threeSlope,threeIntercept,threeGapBracket,threeGapSlope,
          Int.natCast_add,pow_add]
        ring
      _ = _ := by
        simp only [threeGapBracket,hs,zero_mul,zero_add,x,Int.natCast_pow]
  have hd : 0 < B^d := Nat.pow_pos (by omega)
  have hf : 0 < B^f := Nat.pow_pos (by omega)
  have hp := three_farey_nonneg hd hf hm hn hg hx hc
  have hneg := three_farey_nonneg (h := -x) (c := -c) hd hf hm hn hg
    (by simpa only [Int.natAbs_neg] using hx)
    (by simpa only [Int.natAbs_neg] using hc)
  simp only [neg_mul] at hneg
  rw [← three_affine_sign hB,← three_affine_sign hB,fac,fac]
  cases s <;> simp only [Three.Sign.matchesValue] <;> omega

theorem three_middle_slope_sign {B U m d e : ℕ} {a b c : ℤ}
    (hB : 2 ≤ B) (hs : threeGapSlope B e a b ≠ 0)
    (hb : b.natAbs * e ≤ U) (hm : U < m+d)
    (hd : c.natAbs * (U+1) < B^d) (s : Three.Sign) :
    s.matchesValue (Three.row B a b c (m+d+e) (m+d) m) ↔
    s.matchesValue (threeGapSlope B e a b) := by
  have hstrict : (b * (e : ℤ)).natAbs <
      (threeGapSlope B e a b * ((m+d+e : ℕ) : ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast]
    exact lt_of_lt_of_le (show b.natAbs * e < m+d+e by omega)
      (Nat.le_mul_of_pos_left _ (by omega : 0 < (threeGapSlope B e a b).natAbs))
  have hn : threeGapBracket B e a b (m+d+e) ≠ 0 := by
    unfold threeGapBracket
    omega
  rw [three_row_lex (a := a) (b := b) (m := m) (e := e)
    hB hd (Or.inr ⟨hs,hb⟩) s,threeLexValue,if_neg hn]
  have keep : s.matchesValue (threeGapBracket B e a b (m+d+e)) ↔
      s.matchesValue (threeGapSlope B e a b * ((m+d+e : ℕ) : ℤ)) := by
    unfold threeGapBracket
    cases s <;> simp only [Three.Sign.matchesValue] <;> omega
  exact keep.trans (three_sign_scale_pos (by omega) s)

theorem three_farey_move {B q P K U D T m d e : ℕ} {l : List ThreeTest}
    (hB : 2 ≤ B) (hq : 0 < q) (hP : 0 < P)
    (hp : ThreeReadPeriod B q P)
    (hK : (threeLoad l).1 < 2^K) (he : (threeLoad l).1 * e ≤ U)
    (hm : q ≤ m) (hmid : U < m+d)
    (hd : K+P ≤ d) (hqd : q ≤ d)
    (hold : (threeLoad l).1 * (U+1) < B^d)
    (hD : K+P ≤ D) (hqD : q ≤ D) (hT : U+q ≤ T)
    (hsmall : ((threeLoad l).1+1)*(T+P) < B^D)
    (hwide : (threeLoad l).1*(threeLoad l).1*P < B^D)
    (h : threeFits B q l m d e) :
    ∃ n f : ℕ, D < f ∧ f ≤ D+P*P ∧ T ≤ n ∧ n ≤ (U+1)*B^f ∧
      ThreePhase q P m n ∧ ThreePhase q P d f ∧ threeFits B q l n f e := by
  obtain ⟨f,n,hf,hmax,hr,htn,hcap,hnr,hg⟩ :=
    three_farey_representative (H := U) hB hP (by omega : 0 < m)
      hK hd hD hsmall hwide
  have hmn : ThreePhase q P m n := Or.inr ⟨hm,by omega,hnr.symm⟩
  have hdf : ThreePhase q P d f := Or.inr ⟨hqd,by omega,hr⟩
  refine ⟨n,f,hf,hmax,htn,hcap,hmn,hdf,fun t ht => ?_⟩
  cases t with
  | residue a b c r =>
    exact three_residue_move hp hmn hdf (Or.inl rfl)
      a b c r (h (.residue a b c r) ht)
  | sign a b c s =>
    obtain ⟨hb,hc,_⟩ := (three_load_spec l).2 a b c s ht
    have hbe := (Nat.mul_le_mul_right e hb).trans he
    have hv := h (.sign a b c s) ht
    by_cases hs : threeGapSlope B e a b = 0
    · exact (three_farey_zero_slope hB (by omega) (by omega) hs hbe hc hg s).mp hv
    have hcd := (Nat.mul_le_mul_right (U+1) hc).trans_lt hold
    have hcf := (Nat.mul_le_mul (show c.natAbs ≤ (threeLoad l).1+1 by omega)
      (show U+1 ≤ T+P by omega)).trans_lt
        (hsmall.trans_le (Nat.pow_le_pow_right (by omega : 0 < B) hf.le))
    exact (three_middle_slope_sign hB hs hbe (by omega : U < n+f) hcf s).mpr
      ((three_middle_slope_sign hB hs hbe hmid hcd s).mp hv)

theorem three_middle_window {B q P K U D m d e : ℕ} {l : List ThreeTest}
    (hB : 2 ≤ B) (hq : 0 < q) (hP : 0 < P)
    (hp : ThreeReadPeriod B q P)
    (hK : (threeLoad l).1 < 2^K) (he : (threeLoad l).1 * e ≤ U)
    (hm : q ≤ m) (hd : D ≤ d) (hD : K+P ≤ D) (hqD : q ≤ D)
    (hsmall : ((threeLoad l).1+1)*(U+q+P) < B^D)
    (hwide : (threeLoad l).1*(threeLoad l).1*P < B^D)
    (h : threeFits B q l m d e) :
    ∃ n f : ℕ, D ≤ f ∧ f ≤ D+P*P ∧ q ≤ n ∧ threeFits B q l n f e ∧
      ((n+f = m+d ∧ m ≤ n) ∨ (U < m+d ∧ U < n+f)) := by
  have hpow := (Nat.mul_le_mul (Nat.le_succ (threeLoad l).1)
    (show U+1 ≤ U+q+P by omega)).trans_lt hsmall
  by_cases hu : m+d ≤ U
  · obtain ⟨n,f,hf,hl,hn,hmn,_,_,hr⟩ :=
      three_slide_middle hB hq hP hp hqD hd hm hu hpow h
    have hpp := Nat.le_mul_of_pos_left P hP
    exact ⟨n,f,hf,by omega,by omega,hr,Or.inl ⟨hmn,hn⟩⟩
  · obtain ⟨n,f,hf,hl,hn,_,_,_,hr⟩ :=
      three_farey_move hB hq hP hp hK he hm (by omega)
        (hD.trans hd) (hqD.trans hd)
        (hpow.trans_le (Nat.pow_le_pow_right (by omega : 0 < B) hd))
        hD hqD (le_refl _) hsmall hwide h
    exact ⟨n,f,hf.le,hl,by omega,hr,Or.inr ⟨by omega,by omega⟩⟩

end
end FixedQuery.Astra
