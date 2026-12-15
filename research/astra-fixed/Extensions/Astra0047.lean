import Extensions.Astra0046

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def ThreeFloor (L : ℕ) (I : ℕ → Prop) : Prop :=
  ∀ d, I d → L ≤ d ∧ ∀ f, L ≤ f → f ≤ d → I f

theorem ThreeFloor.inter {L K : ℕ} {I J : ℕ → Prop}
    (hi : ThreeFloor L I) (hj : ThreeFloor K J) :
    ThreeFloor (max L K) (fun d => I d ∧ J d) := by
  rintro d ⟨h₁,h₂⟩
  obtain ⟨hl,hl'⟩ := hi d h₁
  obtain ⟨hk,hk'⟩ := hj d h₂
  exact ⟨max_le hl hk,fun f hf hd =>
    ⟨hl' f ((le_max_left _ _).trans hf) hd,
     hk' f ((le_max_right _ _).trans hf) hd⟩⟩

theorem ThreeFloor.of_iff {L : ℕ} {I J : ℕ → Prop}
    (hi : ThreeFloor L I) (h : ∀ d, I d ↔ J d) :
    ThreeFloor L J := by
  rw [show J = I from funext fun d => propext (h d).symm]
  exact hi

def threeRise (s r : ℤ) : ℕ :=
  if 0 < s ∧ r < 0 then (-r-1).toNat / s.natAbs + 1 else 0

theorem three_rise_spec (s r : ℤ) :
    ThreeFloor (threeRise s r) (fun d => 0 ≤ s * (d : ℤ) + r) := by
  unfold threeRise
  split
  · rename_i h
    have hp : 0 < s.natAbs := by omega
    have he (x : ℕ) :
        0 ≤ s * (x : ℤ) + r ↔ (-r-1).toNat / s.natAbs + 1 ≤ x := by
      rw [Nat.succ_le_iff,← not_le,Nat.le_div_iff_mul_le hp,
        ← Int.ofNat_le,Int.natCast_mul,
        show (s.natAbs : ℤ) = s by omega,mul_comm (x : ℤ) s]
      omega
    exact fun d hd => ⟨(he d).mp hd,fun f hf _ => (he f).mpr hf⟩
  · rename_i h
    refine fun d hd => ⟨Nat.zero_le _,fun f _ hf => ?_⟩
    by_cases hs : 0 < s
    · have hv := mul_nonneg hs.le (show (0 : ℤ) ≤ f by omega)
      omega
    · have hv := mul_le_mul_of_nonpos_left
        (show (f : ℤ) ≤ d by omega) (show s ≤ 0 by omega)
      omega

def threeAffineFloor (s r : ℤ) : Three.Sign → ℕ
  | .negative => threeRise (-s) (-r-1)
  | .zero => max (threeRise s r) (threeRise (-s) (-r))
  | .positive => threeRise s (r-1)

theorem three_affine_floor_spec (s r : ℤ) (z : Three.Sign) :
    ThreeFloor (threeAffineFloor s r z)
      (fun d => z.matchesValue (s * (d : ℤ) + r)) := by
  cases z with
  | negative =>
    apply (three_rise_spec (-s) (-r-1)).of_iff
    intro d
    simp only [Three.Sign.matchesValue,neg_mul]
    omega
  | zero =>
    apply ((three_rise_spec s r).inter (three_rise_spec (-s) (-r))).of_iff
    intro d
    simp only [Three.Sign.matchesValue,neg_mul]
    omega
  | positive =>
    apply (three_rise_spec s (r-1)).of_iff
    intro d
    simp only [Three.Sign.matchesValue]
    omega

def threeTie (c : ℤ) (m : ℕ) : ℤ :=
  if m = 0 then 0 else if c < 0 then -1 else if c = 0 then 0 else 1

theorem three_lex_tie (x c : ℤ) (m : ℕ) (s : Three.Sign) :
    s.matchesValue (2*x + threeTie c m) ↔
      s.matchesValue (threeLexValue x c m) := by
  by_cases hx : x = 0
  · subst x
    by_cases hm : m = 0
    · simp [threeTie,threeLexValue,hm]
    rw [threeLexValue,if_pos rfl,if_neg hm,threeTie,if_neg hm,
      mul_zero,zero_add]
    split_ifs <;> cases s <;> norm_num [Three.Sign.matchesValue] <;> omega
  have ht : -1 ≤ threeTie c m ∧ threeTie c m ≤ 1 := by
    unfold threeTie
    split_ifs <;> decide
  rw [threeLexValue,if_neg hx]
  cases s <;> simp only [Three.Sign.matchesValue] <;> omega

def threeGapBias (B m e : ℕ) (a b c : ℤ) : ℤ :=
  2 * threeGapBracket B e a b (m+e) + threeTie c m

def threeGapFloor (B m e : ℕ) : List ThreeTest → ℕ
  | [] => 0
  | .residue _ _ _ _ :: l => threeGapFloor B m e l
  | .sign a b c s :: l =>
      max (threeAffineFloor (2 * threeGapSlope B e a b)
        (threeGapBias B m e a b c) s) (threeGapFloor B m e l)

def threeLexFits (B m e : ℕ) (l : List ThreeTest) (d : ℕ) : Prop :=
  ∀ a b c s, ThreeTest.sign a b c s ∈ l →
    s.matchesValue (threeLexValue (threeGapBracket B e a b (m+d+e)) c m)

theorem three_gap_floor_spec (B m e : ℕ) (l : List ThreeTest) :
    ThreeFloor (threeGapFloor B m e l) (threeLexFits B m e l) := by
  induction l with
  | nil =>
    refine fun d _ => ⟨Nat.zero_le _,fun _ _ _ => ?_⟩
    simp [threeLexFits]
  | cons t l ih =>
    cases t with
    | residue a b c r =>
      rw [threeGapFloor]
      apply ih.of_iff
      intro d
      simp [threeLexFits]
    | sign a b c s =>
      rw [threeGapFloor]
      apply ((three_affine_floor_spec (2 * threeGapSlope B e a b)
        (threeGapBias B m e a b c) s).inter ih).of_iff
      intro d
      have he : 2 * threeGapSlope B e a b * (d : ℤ) +
          threeGapBias B m e a b c =
          2 * threeGapBracket B e a b (m+d+e) + threeTie c m := by
        simp only [threeGapBias,threeGapBracket,Int.natCast_add]
        ring
      rw [he,three_lex_tie]
      constructor
      · rintro ⟨h,hl⟩ u v w z ht
        rcases List.mem_cons.mp ht with he' | he'
        · cases he'
          exact h
        · exact hl u v w z he'
      · intro h
        exact ⟨h a b c s (by simp),fun u v w z ht =>
          h u v w z (List.mem_cons.mpr (Or.inr ht))⟩

theorem three_exceptional_window {B q D m e : ℕ} {l : List ThreeTest}
    (hB : 2 ≤ B) (hq : 0 < q) (hD : q ≤ D)
    (hpow : (threeLoad l).1 * (m+1) < B^D) :
    let K := max D (threeGapFloor B m e l)
    (∃ d, D ≤ d ∧ threeFits B q l m d e) ↔
      ∃ i < q*q, threeFits B q l m (K+i) e := by
  intro K
  have lex (j : ℕ) (hj : D ≤ j) (a b c : ℤ) (s : Three.Sign)
      (ht : ThreeTest.sign a b c s ∈ l) :
      (ThreeTest.sign a b c s).holds B q m j e ↔
        s.matchesValue (threeLexValue (threeGapBracket B e a b (m+j+e)) c m) := by
    have hc := ((three_load_spec l).2 a b c s ht).2.1
    have hb := (Nat.mul_le_mul_right (m+1) hc).trans_lt
      (hpow.trans_le (Nat.pow_le_pow_right (by omega : 0 < B) hj))
    exact three_row_lex hB hb (Or.inl le_rfl) s
  constructor
  · rintro ⟨d,hd,h⟩
    have hl : threeLexFits B m e l d :=
      fun a b c s ht => (lex d hd a b c s ht).mp (h (.sign a b c s) ht)
    obtain ⟨hlo,hi⟩ := three_gap_floor_spec B m e l d hl
    have hk : K ≤ d := max_le hd hlo
    obtain ⟨P,hp,hb,hper⟩ := three_read_period B hq
    let i := (d-K) % P
    have hit : i < P := Nat.mod_lt _ hp
    have he : d = K+i + P*((d-K)/P) := by
      have hr := Nat.mod_add_div (d-K) P
      unfold i
      omega
    have hf : D ≤ K+i := by unfold K; omega
    have phase : ThreePhase q P d (K+i) := by
      refine Or.inr ⟨by omega,by omega,?_⟩
      rw [he,Nat.add_mul_mod_self_left]
    have hn := hi (K+i) (by unfold K; omega) (by omega)
    refine ⟨i,hit.trans_le hb,fun t ht => ?_⟩
    cases t with
    | sign a b c s => exact (lex _ hf a b c s ht).mpr (hn a b c s ht)
    | residue a b c r =>
      exact three_residue_move hper (Or.inl rfl) phase (Or.inl rfl)
        a b c r (h (.residue a b c r) ht)
  · rintro ⟨i,_,h⟩
    exact ⟨K+i,by unfold K; omega,h⟩

end
end FixedQuery.Astra
