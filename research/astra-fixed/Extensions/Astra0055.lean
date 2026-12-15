import Extensions.Astra0054

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem three_rise_bound {s r : ℤ} {N : ℕ}
    (h : 0 < s → 0 ≤ s * (N : ℤ) + r) :
    threeRise s r ≤ N := by
  by_cases hs : 0 < s
  · exact (three_rise_spec s r N (h hs)).1
  · simp [threeRise,hs]

theorem three_affine_floor_bound {s r : ℤ} {N : ℕ}
    (hp : 0 < s → 0 < s * (N : ℤ) + r)
    (hn : s < 0 → s * (N : ℤ) + r < 0) (z : Three.Sign) :
    threeAffineFloor s r z ≤ N := by
  cases z with
  | negative =>
    rw [threeAffineFloor]
    apply three_rise_bound
    intro h
    rw [neg_mul]
    omega
  | zero =>
    rw [threeAffineFloor]
    apply max_le
    · exact three_rise_bound (fun h => (hp h).le)
    · apply three_rise_bound
      intro h
      rw [neg_mul]
      omega
  | positive =>
    rw [threeAffineFloor]
    apply three_rise_bound
    intro h
    omega

theorem three_gap_floor_bound {B m e U : ℕ} {l : List ThreeTest}
    (hu : (threeLoad l).1 * e ≤ U) :
    threeGapFloor B m e l ≤ U+1 := by
  suffices h : ∀ k : List ThreeTest, (∀ t ∈ k, t ∈ l) →
      threeGapFloor B m e k ≤ U+1 from h l (fun _ ht => ht)
  intro k
  induction k with
  | nil => intro _; exact Nat.zero_le _
  | cons t k ih =>
    intro hk
    have ht := ih (fun v hv => hk v (List.mem_cons.mpr (Or.inr hv)))
    cases t with
    | residue a b c r => exact ht
    | sign a b c s =>
      rw [threeGapFloor]
      refine max_le ?_ ht
      have hb := ((three_load_spec l).2 a b c s
        (hk _ (List.mem_cons.mpr (Or.inl rfl)))).1
      have hbe : (b * (e : ℤ)).natAbs ≤ U := by
        rw [Int.natAbs_mul,Int.natAbs_natCast]
        exact (Nat.mul_le_mul_right e hb).trans hu
      let z := threeGapSlope B e a b
      let x : ℤ := ((m+e : ℕ) : ℤ) + ((U+1 : ℕ) : ℤ)
      have hx : 0 ≤ x := by unfold x; omega
      have hxu : (U : ℤ) < x := by unfold x; omega
      have htie : -1 ≤ threeTie c m ∧ threeTie c m ≤ 1 := by
        unfold threeTie
        split_ifs <;> decide
      have he : 2*z * ((U+1 : ℕ) : ℤ) + threeGapBias B m e a b c =
          2 * (z*x - b * (e : ℤ)) + threeTie c m := by
        simp only [z,x,threeGapBias,threeGapBracket,Int.natCast_add]
        ring
      apply three_affine_floor_bound
      · intro hp
        have hz := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ z by
          unfold z; omega) hx
        rw [one_mul] at hz
        rw [he]
        omega
      · intro hn
        have hz := mul_le_mul_of_nonneg_right (show z ≤ (-1 : ℤ) by
          unfold z; omega) hx
        rw [neg_one_mul] at hz
        rw [he]
        omega

theorem three_short_witness {B q K W T : ℕ} (hB : 2 ≤ B) (hq : 0 < q)
    (l : List ThreeTest) (hK : (threeLoad l).1 < 2^K) (hT : T < 2^W) :
    let C := (threeLoad l).1
    let E := K+q+q*q
    let U := C*E
    let D := K+K+E+W
    let F := D+q*q*(q*q)+U+1
    let L := T+q+U+U*(C*(U+1))+C*(F+E)
    (∃ m d e : ℕ, T ≤ m ∧ threeFits B q l m d e) ↔
      ∃ n d e : ℕ, T ≤ n ∧ d ≤ F ∧ e ≤ E ∧
        ThreeShortMin C U (B^d) L (q*q) n ∧ threeFits B q l n d e := by
  intro C E U D F L
  constructor
  · rintro ⟨m,d,e,ht,h⟩
    obtain ⟨P,hP,hpq,hp⟩ := three_read_period B hq
    obtain ⟨g,hg,_,hr⟩ := three_upper_log_window hB hq hP hp hK h
    have hge : g ≤ E := by unfold E; omega
    have hu : (threeLoad l).1 * g ≤ U := Nat.mul_le_mul_left C hge
    have hqq := Nat.le_mul_of_pos_left q hq
    have hqq' := Nat.le_mul_of_pos_left (q*q) (show 0 < q*q by omega)
    have hqd : q ≤ D := by unfold D E; omega
    have hkd : K+P ≤ D := by unfold D E; omega
    obtain ⟨hs₀,hw₀⟩ := three_compact_power hB hK
      (show q+q*q ≤ E by unfold E; omega)
    have hs : (C+1)*(U+q+T+q*q) < B^D := by
      have htB : T+1 ≤ B^W := hT.trans_le (Nat.pow_le_pow_left hB W)
      have ha : U+q+T+q*q ≤ (U+q+q*q)*B^W := by
        refine le_trans ?_ (Nat.mul_le_mul_left _ htB)
        rw [Nat.mul_succ]
        have := Nat.le_mul_of_pos_left T (show 0 < U+q+q*q by omega)
        omega
      refine (Nat.mul_le_mul_left (C+1) ha).trans_lt ?_
      rw [← Nat.mul_assoc,show D = K+K+E+W by rfl,pow_add]
      exact Nat.mul_lt_mul_of_pos_right hs₀ (Nat.pow_pos (by omega))
    have hw := (Nat.mul_le_mul_left (C*C) hpq).trans_lt
      (hw₀.trans_le (Nat.pow_le_pow_right (by omega : 0 < B)
        (show K+K+E ≤ D by unfold D; omega)))
    have box : ∃ k f : ℕ, T ≤ k ∧ f ≤ F ∧ threeFits B q l k f g := by
      by_cases hd : D ≤ d
      · by_cases hm : q ≤ m
        · by_cases hmid : U < m+d
          · have hold := (Nat.mul_le_mul (Nat.le_succ C)
              (show U+1 ≤ U+q+T+q*q by omega)).trans_lt
                (hs.trans_le (Nat.pow_le_pow_right (by omega : 0 < B) hd))
            have hs' := (Nat.mul_le_mul_left (C+1)
              (show U+q+T+P ≤ U+q+T+q*q by omega)).trans_lt hs
            obtain ⟨k,f,_,hf,hk,_,_,_,hfit⟩ :=
              three_farey_move hB hq hP hp hK hu hm hmid
                (hkd.trans hd) (hqd.trans hd) hold hkd hqd
                (show U+q ≤ U+q+T by omega) hs' hw hr
            have := Nat.mul_le_mul hpq hpq
            exact ⟨k,f,by omega,by unfold F; omega,hfit⟩
          · exact ⟨m,d,ht,by unfold F; omega,hr⟩
        · have hx := (Nat.mul_le_mul (Nat.le_succ C)
            (show m+1 ≤ U+q+T+q*q by omega)).trans_lt hs
          obtain ⟨i,hi,hfit⟩ :=
            (three_exceptional_window (e := g) hB hq hqd hx).mp ⟨d,hd,hr⟩
          have hf := three_gap_floor_bound (B := B) (m := m) hu
          exact ⟨m,_,ht,by unfold F; omega,hfit⟩
      · exact ⟨m,d,ht,by unfold F; omega,hr⟩
    obtain ⟨k,f,hk,hf,hfit⟩ := box
    obtain ⟨n,hn,_,_,hshort,hnew⟩ := three_short_minimum hB hq hP hp hu hk hfit
    refine ⟨n,f,g,hn,hf,hge,?_,hnew⟩
    rcases hshort with hl | ⟨u,hu',v,hv,hc,r,hr',he⟩
    · have hmul := Nat.mul_le_mul_left C (Nat.add_le_add hf hge)
      exact Or.inl (hl.trans_le (Nat.add_le_add
        (Nat.add_le_add (le_refl (T+q+U+U*(C*(U+1)))) hmul) hpq))
    · exact Or.inr ⟨u,hu',v,hv,hc,r,hr'.trans (Nat.mul_le_mul_left v hpq),he⟩
  · rintro ⟨n,d,e,hn,_,_,_,h⟩
    exact ⟨n,d,e,hn,h⟩

end
end FixedQuery.Astra
