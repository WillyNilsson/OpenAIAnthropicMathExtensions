import Extensions.Astra0050

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem three_middle_pump {B q P K U m d e : ℕ} {l : List ThreeTest}
    (hB : 2 ≤ B) (hq : 0 < q) (hP : 0 < P)
    (hp : ThreeReadPeriod B q P)
    (hK : (threeLoad l).1 < 2^K) (he : (threeLoad l).1 * e ≤ U)
    (hm : q ≤ m) (hmid : U < m+d)
    (hd : K+P ≤ d) (hqd : q ≤ d)
    (hold : (threeLoad l).1 * (U+1) < B^d)
    (h : threeFits B q l m d e) (R : ℕ) :
    ∃ n f : ℕ, R < n ∧ R < f ∧ ThreePhase q P m n ∧
      ThreePhase q P d f ∧ threeFits B q l n f e := by
  let T := U+q+R+1
  let C := (threeLoad l).1
  let D := K+P+q+R+(C+1)*(T+P)+C*C*P
  have hD : K+P ≤ D := by unfold D; omega
  have hqD : q ≤ D := by unfold D; omega
  have hT : U+q ≤ T := by unfold T; omega
  have hs : (C+1)*(T+P) < B^D :=
    (show (C+1)*(T+P) ≤ D by unfold D; omega).trans_lt (Nat.lt_pow_self hB)
  have hw : C*C*P < B^D :=
    (show C*C*P ≤ D by unfold D; omega).trans_lt (Nat.lt_pow_self hB)
  obtain ⟨n,f,hf,_,hn,_,hmn,hdf,hr⟩ :=
    three_farey_move hB hq hP hp hK he hm hmid hd hqd hold
      hD hqD hT hs hw h
  have hRT : R < T := by unfold T; omega
  have hRD : R ≤ D := by unfold D; omega
  exact ⟨n,f,hRT.trans_le hn,hRD.trans_lt hf,hmn,hdf,hr⟩

theorem three_upper_log_window {B q P K m d e : ℕ} {l : List ThreeTest}
    (hB : 2 ≤ B) (hq : 0 < q) (hP : 0 < P)
    (hp : ThreeReadPeriod B q P)
    (hK : (threeLoad l).1 < 2^K)
    (h : threeFits B q l m d e) :
    ∃ g ≤ K+q+P, ThreePhase q P e g ∧ threeFits B q l m d g := by
  by_cases he : e ≤ K+q+P
  · exact ⟨e,he,Or.inl rfl,h⟩
  obtain ⟨g,hr,_,hpos,hl⟩ := three_shift_residue hP (K+q) e
  have hg := hpos (by omega)
  have heg : ThreePhase q P e g := Or.inr ⟨by omega,by omega,hr.symm⟩
  refine ⟨g,hl,heg,fun t ht => ?_⟩
  cases t with
  | residue a b c r =>
    exact three_residue_move hp (Or.inl rfl) (Or.inl rfl) heg
      a b c r (h (.residue a b c r) ht)
  | sign a b c s =>
    obtain ⟨hb,hc,_⟩ := (three_load_spec l).2 a b c s ht
    have hv := h (.sign a b c s) ht
    by_cases ha : a = 0
    · simpa only [ThreeTest.holds,Three.row,ha,zero_mul,zero_add] using hv
    have wins (i : ℕ) (hi : K < i) :
        s.matchesValue (Three.row B a b c (m+d+i) (m+d) m) ↔
          s.matchesValue a := by
      have hx : 2^(K+1) ≤ B^i :=
        (Nat.pow_le_pow_left hB (K+1)).trans
          (Nat.pow_le_pow_right (by omega : 0 < B) hi)
      rw [pow_succ] at hx
      have hpow : b.natAbs + c.natAbs < B^i := by omega
      have h₁ := three_top_sign (m := m) (d := d) (e := i)
        hB ha (by omega) hpow
      have h₂ := three_top_sign (m := m) (d := d) (e := i)
        (a := -a) (b := -b) (c := -c) hB (by omega) (by omega)
        (by simpa only [Int.natAbs_neg] using hpow)
      have hn : Three.row B (-a) (-b) (-c) (m+d+i) (m+d) m =
          -Three.row B a b c (m+d+i) (m+d) m := by
        unfold Three.row
        ring
      rw [hn] at h₂
      cases s <;> simp only [Three.Sign.matchesValue] <;> omega
    exact (wins g (by omega)).mpr ((wins e (by omega)).mp hv)

theorem three_middle_window_or_pump {B q K E D U : ℕ} {l : List ThreeTest}
    (hB : 2 ≤ B) (hq : 0 < q)
    (hK : (threeLoad l).1 < 2^K) (hE : K+q+q*q ≤ E)
    (hU : (threeLoad l).1 * E ≤ U) (hD : K+q*q ≤ D)
    (hsmall : ((threeLoad l).1+1)*(U+q+q*q) < B^D)
    (hwide : (threeLoad l).1*(threeLoad l).1*(q*q) < B^D)
    (T : ℕ) :
    (∃ m d e : ℕ, T ≤ m ∧ threeFits B q l m d e) ↔
    ∃ g ≤ E,
      (∃ n f : ℕ, f ≤ D+q*q*(q*q) ∧ threeFits B q l n f g ∧
        (T ≤ n ∨ (q ≤ n ∧ D ≤ f ∧ U < n+f))) ∨
      (∃ m < q, T ≤ m ∧ ∃ i < q*q,
        threeFits B q l m (max D (threeGapFloor B m g l)+i) g) := by
  obtain ⟨P,hP,hpq,hp⟩ := three_read_period B hq
  have hqq := Nat.le_mul_of_pos_left q hq
  have hqD : q ≤ D := by omega
  have hKD : K+P ≤ D := by omega
  have hs := (Nat.mul_le_mul_left ((threeLoad l).1+1)
    (show U+q+P ≤ U+q+q*q by omega)).trans_lt hsmall
  have hw := (Nat.mul_le_mul_left ((threeLoad l).1*(threeLoad l).1)
    hpq).trans_lt hwide
  have hpow := (Nat.mul_le_mul (Nat.le_succ (threeLoad l).1)
    (show U+1 ≤ U+q+q*q by omega)).trans_lt hsmall
  have bound (g : ℕ) (hg : g ≤ E) : (threeLoad l).1 * g ≤ U :=
    (Nat.mul_le_mul_left _ hg).trans hU
  constructor
  · rintro ⟨m,d,e,ht,h⟩
    obtain ⟨g,hg,_,hr⟩ := three_upper_log_window hB hq hP hp hK h
    have hge : g ≤ E := by omega
    refine ⟨g,hge,?_⟩
    by_cases hd : D ≤ d
    · by_cases hm : q ≤ m
      · obtain ⟨n,f,hf,hl,hn,hfit,hflag⟩ :=
          three_middle_window hB hq hP hp hK (bound g hge)
            hm hd hKD hqD hs hw hr
        have hpp := Nat.mul_le_mul hpq hpq
        refine Or.inl ⟨n,f,by omega,hfit,?_⟩
        rcases hflag with ⟨_,hmn⟩ | ⟨_,hu⟩
        · exact Or.inl (ht.trans hmn)
        · exact Or.inr ⟨hn,hf,hu⟩
      · have hx := (Nat.mul_le_mul (Nat.le_succ (threeLoad l).1)
          (show m+1 ≤ U+q+q*q by omega)).trans_lt hsmall
        exact Or.inr ⟨m,by omega,ht,
          (three_exceptional_window (e := g) hB hq hqD hx).mp ⟨d,hd,hr⟩⟩
    · exact Or.inl ⟨m,d,by omega,hr,Or.inl ht⟩
  · rintro ⟨g,hg,hr⟩
    rcases hr with ⟨n,f,_,hfit,hflag⟩ | ⟨m,_,ht,i,_,hfit⟩
    · rcases hflag with ht | ⟨hn,hf,hu⟩
      · exact ⟨n,f,g,ht,hfit⟩
      have hold := hpow.trans_le (Nat.pow_le_pow_right (by omega : 0 < B) hf)
      obtain ⟨m,d,hm,_,_,_,hnew⟩ := three_middle_pump hB hq hP hp
        hK (bound g hg) hn hu (hKD.trans hf) (hqD.trans hf) hold hfit T
      exact ⟨m,d,g,hm.le,hnew⟩
    · exact ⟨m,_,g,ht,hfit⟩

end
end FixedQuery.Astra
