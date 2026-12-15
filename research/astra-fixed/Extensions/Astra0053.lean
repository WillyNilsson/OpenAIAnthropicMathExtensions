import Extensions.Astra0052

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def threeModReading (B q i : ℕ) : ℤ :=
  (i : ℤ) * ((threePowTrace B q i).1 : ℤ)

theorem three_mod_reading_dvd (B q i : ℕ) (a : ℤ) :
    (q : ℤ) ∣ a * Three.A B i - a * threeModReading B q i := by
  rw [show a * Three.A B i - a * threeModReading B q i =
    (a * (i : ℤ)) * ((B : ℤ)^i - ((threePowTrace B q i).1 : ℤ)) by
      simp only [Three.A,threeModReading]
      ring]
  exact dvd_mul_of_dvd_right (three_pow_divides B q i) _

theorem three_mod_row (B q x y z : ℕ) (a b c r : ℤ) :
    (q : ℤ) ∣ a * threeModReading B q x + b * threeModReading B q y +
      c * threeModReading B q z - r ↔
    (q : ℤ) ∣ Three.row B a b c x y z - r := by
  let v := a * threeModReading B q x + b * threeModReading B q y +
    c * threeModReading B q z - r
  have hd : (q : ℤ) ∣ (Three.row B a b c x y z - r) - v := by
    rw [show (Three.row B a b c x y z - r) - v =
      (a * Three.A B x - a * threeModReading B q x) +
      (b * Three.A B y - b * threeModReading B q y) +
      (c * Three.A B z - c * threeModReading B q z) by
        unfold Three.row v
        ring]
    exact dvd_add (dvd_add (three_mod_reading_dvd B q x a)
      (three_mod_reading_dvd B q y b)) (three_mod_reading_dvd B q z c)
  change (q : ℤ) ∣ v ↔ _
  constructor
  · intro h
    simpa only [sub_add_cancel] using dvd_add hd h
  · intro h
    simpa only [sub_sub_cancel] using dvd_sub h hd

def threeEdgeSign (B K m d e : ℕ) (a b c : ℤ) : ℤ :=
  if K < e then
    if a = 0 then threeLexValue (b * ((m+d : ℕ) : ℤ)) c m else a
  else threeLexValue (threeGapBracket B e a b (m+d+e)) c m

theorem three_edge_sign {B K m d e : ℕ} {a b c : ℤ}
    (hB : 2 ≤ B) (hb : b.natAbs < 2^K) (hc : c.natAbs < 2^K)
    (hd : c.natAbs * (m+1) < B^d) (s : Three.Sign) :
    s.matchesValue (threeEdgeSign B K m d e a b c) ↔
      s.matchesValue (Three.row B a b c (m+d+e) (m+d) m) := by
  unfold threeEdgeSign
  by_cases he : K < e
  · rw [if_pos he]
    by_cases ha : a = 0
    · subst a
      rw [if_pos rfl]
      have hz : threeGapBracket B e 0 b (m+d+e) =
          b * ((m+d : ℕ) : ℤ) := by
        simp only [threeGapBracket,threeGapSlope,Int.natCast_add]
        ring
      rw [← hz]
      exact (three_row_lex hB hd (Or.inl le_rfl) s).symm
    rw [if_neg ha]
    have hx : 2^(K+1) ≤ B^e :=
      (Nat.pow_le_pow_left hB (K+1)).trans
        (Nat.pow_le_pow_right (by omega : 0 < B) he)
    rw [pow_succ] at hx
    have hpow : b.natAbs + c.natAbs < B^e := by omega
    have hp := three_top_sign (m := m) (d := d) (e := e)
      hB ha (by omega) hpow
    have hn := three_top_sign (m := m) (d := d) (e := e)
      (a := -a) (b := -b) (c := -c) hB (by omega) (by omega)
      (by simpa only [Int.natAbs_neg] using hpow)
    rw [show Three.row B (-a) (-b) (-c) (m+d+e) (m+d) m =
      -Three.row B a b c (m+d+e) (m+d) m by unfold Three.row; ring] at hn
    cases s <;> simp only [Three.Sign.matchesValue] <;> omega
  · rw [if_neg he]
    exact (three_row_lex hB hd (Or.inl le_rfl) s).symm

def threeEdgeAtom (B q K m d e : ℕ) : ThreeTest → Bool
  | .sign a b c s => threeSignBool (threeEdgeSign B K m d e a b c) s
  | .residue a b c r =>
      decide ((q : ℤ) ∣ a * threeModReading B q (m+d+e) +
        b * threeModReading B q (m+d) + c * threeModReading B q m - r)

def threeEdgeCheck (B q K : ℕ) (l : List ThreeTest) (m d e : ℕ) : Bool :=
  l.all (threeEdgeAtom B q K m d e)

theorem three_edge_check {B q K m d e : ℕ} {l : List ThreeTest}
    (hB : 2 ≤ B) (hK : (threeLoad l).1 < 2^K)
    (hd : (threeLoad l).1 * (m+1) < B^d) :
    threeEdgeCheck B q K l m d e = true ↔ threeFits B q l m d e := by
  have atom (t : ThreeTest) (ht : t ∈ l) :
      threeEdgeAtom B q K m d e t = true ↔ t.holds B q m d e := by
    cases t with
    | sign a b c s =>
      obtain ⟨hb,hc,_⟩ := (three_load_spec l).2 a b c s ht
      rw [threeEdgeAtom,three_sign_bool,ThreeTest.holds]
      exact three_edge_sign hB (hb.trans_lt hK) (hc.trans_lt hK)
        ((Nat.mul_le_mul_right _ hc).trans_lt hd) s
    | residue a b c r =>
      rw [threeEdgeAtom,decide_eq_true_iff,ThreeTest.holds]
      exact three_mod_row B q _ _ _ a b c r
  rw [threeEdgeCheck,List.all_eq_true]
  exact ⟨fun h t ht => (atom t ht).mp (h t ht),
    fun h t ht => (atom t ht).mpr (h t ht)⟩

def threeCompactQuery (B q K : ℕ) (l : List ThreeTest) (T : ℕ) : Bool :=
  let C := (threeLoad l).1
  let E := K+q+q*q
  let D := K+K+E
  let F := D+q*q*(q*q)
  let M := threeRay B C F E q
  let S := threeSamples B q M F E l ++ threeEdgeSamples B q D E l
  S.any fun p =>
    (if p.2.1 ≤ F then threeCheck B q l p.1 p.2.1 p.2.2
     else threeEdgeCheck B q K l p.1 p.2.1 p.2.2) &&
    decide (T ≤ p.1 ∨ M < p.1 ∨
      (q ≤ p.1 ∧ D ≤ p.2.1 ∧ C*E < p.1+p.2.1))

theorem three_compact_query {B q K : ℕ} (hB : 2 ≤ B) (hq : 0 < q)
    (l : List ThreeTest) (hK : (threeLoad l).1 < 2^K) (T : ℕ) :
    threeCompactQuery B q K l T = true ↔
      ∃ m d e : ℕ, T ≤ m ∧ threeFits B q l m d e := by
  let C := (threeLoad l).1
  let E := K+q+q*q
  let D := K+K+E
  let F := D+q*q*(q*q)
  let M := threeRay B C F E q
  let S := threeSamples B q M F E l ++ threeEdgeSamples B q D E l
  have hp := (three_compact_power hB hK
    (by unfold E; omega : q+q*q ≤ E)).1
  have spec (m d e : ℕ) (hs : (m,d,e) ∈ S) :
      (if d ≤ F then threeCheck B q l m d e
       else threeEdgeCheck B q K l m d e) = true ↔ threeFits B q l m d e := by
    split
    · exact three_check_spec hB q l m d e
    · rename_i hd
      unfold S at hs
      rcases List.mem_append.mp hs with hr | he
      · exact False.elim (hd ((three_samples_mem _ _ _ _ _ _ _ _ _).mp hr).2.1)
      obtain ⟨_,hm,_⟩ := (three_edge_samples_mem _ _ _ _ _ _ _ _).mp he
      have hDd : K+K+E ≤ d := by unfold F D at hd; omega
      apply three_edge_check hB hK
      exact (Nat.mul_le_mul (Nat.le_succ C)
        (show m+1 ≤ C*E+q+q*q by omega)).trans_lt
          (hp.trans_le (Nat.pow_le_pow_right (by omega : 0 < B) hDd))
  rw [(three_compact_scan hB hq l hK T).2]
  simp only [threeCompactQuery,List.any_eq_true,Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨⟨m,d,e⟩,hs,hv,hf⟩
    exact ⟨m,d,e,hs,(spec m d e hs).mp hv,hf⟩
  · rintro ⟨m,d,e,hs,hv,hf⟩
    exact ⟨(m,d,e),hs,(spec m d e hs).mpr hv,hf⟩

end
end FixedQuery.Astra
