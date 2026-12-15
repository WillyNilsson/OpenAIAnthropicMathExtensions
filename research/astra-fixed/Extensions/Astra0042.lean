import Extensions.Astra0041

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def threeWindow (q U : ℕ) : List ℕ :=
  List.range (min q (U+1)) ++
    (List.range (min (q*q) (U+1-q))).map (fun i => U-i)

theorem three_window_length (q U : ℕ) :
    (threeWindow q U).length ≤ q + q*q := by
  simp only [threeWindow,List.length_append,List.length_map,List.length_range]
  exact Nat.add_le_add (min_le_left _ _) (min_le_left _ _)

theorem three_window_mem (q U n : ℕ) :
    n ∈ threeWindow q U ↔ n ≤ U ∧ (n < q ∨ U < n + q*q) := by
  simp only [threeWindow,List.mem_append,List.mem_map,List.mem_range]
  constructor
  · rintro (h | ⟨i,hi,he⟩)
    · omega
    · omega
  · rintro ⟨hn,h⟩
    by_cases hs : n < q
    · exact Or.inl (by omega)
    · exact Or.inr ⟨U-n,by omega,by omega⟩

theorem three_window_raise {q P U m : ℕ}
    (hp : 0 < P) (hb : P ≤ q*q) (hm : m ≤ U) :
    ∃ n ∈ threeWindow q U, m ≤ n ∧ ThreePhase q P m n := by
  by_cases hs : m < q
  · exact ⟨m,(three_window_mem _ _ _).mpr ⟨hm,Or.inl hs⟩,
      le_rfl,Or.inl rfl⟩
  let n := m + P * ((U-m) / P)
  have he := Nat.mod_add_div (U-m) P
  have hr := Nat.mod_lt (U-m) hp
  have hmn : m ≤ n := by unfold n; omega
  have hn : n ≤ U := by unfold n; omega
  have ht : U < n + q*q := by unfold n; omega
  refine ⟨n,(three_window_mem _ _ _).mpr ⟨hn,Or.inr ht⟩,hmn,
    Or.inr ⟨by omega,by omega,?_⟩⟩
  unfold n
  rw [Nat.add_mul_mod_self_left]

def ThreeCap (M U : ℕ) (I : ℕ → Prop) : Prop :=
  U ≤ M ∧ ∀ m ≤ M, I m → m ≤ U ∧ ∀ n, m ≤ n → n ≤ U → I n

theorem ThreeCap.inter {M U V : ℕ} {I J : ℕ → Prop}
    (hi : ThreeCap M U I) (hj : ThreeCap M V J) :
    ThreeCap M (min U V) (fun n => I n ∧ J n) := by
  refine ⟨(min_le_left _ _).trans hi.1,?_⟩
  rintro m hm ⟨h₁,h₂⟩
  obtain ⟨hu,hu'⟩ := hi.2 m hm h₁
  obtain ⟨hv,hv'⟩ := hj.2 m hm h₂
  exact ⟨le_min hu hv,fun n hn h =>
    ⟨hu' n hn (h.trans (min_le_left _ _)),
     hv' n hn (h.trans (min_le_right _ _))⟩⟩

theorem ThreeCap.of_iff {M U : ℕ} {I J : ℕ → Prop}
    (hi : ThreeCap M U I) (h : ∀ n, I n ↔ J n) :
    ThreeCap M U J := by
  rw [show J = I from funext fun n => propext (h n).symm]
  exact hi

def threeClip (M : ℕ) (s r : ℤ) : ℕ :=
  if s < 0 then min M (r.toNat / s.natAbs) else M

theorem three_clip_spec (M : ℕ) (s r : ℤ) :
    ThreeCap M (threeClip M s r) (fun n => 0 ≤ s * (n : ℤ) + r) := by
  unfold threeClip
  split
  · rename_i hs
    have hp : 0 < s.natAbs := by omega
    have hl (x : ℕ) :
        0 ≤ s * (x : ℤ) + r ↔ x ≤ r.toNat / s.natAbs ∧ 0 ≤ r := by
      have hx : s * (x : ℤ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hs.le (by omega)
      rw [Nat.le_div_iff_mul_le hp,← Int.ofNat_le,Int.natCast_mul,
        show (s.natAbs : ℤ) = -s by omega,mul_neg,mul_comm (x : ℤ) s]
      omega
    refine ⟨min_le_left _ _,fun m hm h => ?_⟩
    obtain ⟨h₁,h₂⟩ := (hl m).mp h
    exact ⟨le_min hm h₁,fun n _ hn =>
      (hl n).mpr ⟨hn.trans (min_le_right _ _),h₂⟩⟩
  · rename_i hs
    refine ⟨le_rfl,fun m hm h => ⟨hm,fun n hn _ => ?_⟩⟩
    have hv := mul_le_mul_of_nonneg_left (show (m : ℤ) ≤ n by omega)
      (show 0 ≤ s by omega)
    omega

def threeAffineCap (M : ℕ) (s r : ℤ) : Three.Sign → ℕ
  | .negative => threeClip M (-s) (-r-1)
  | .zero => min (threeClip M s r) (threeClip M (-s) (-r))
  | .positive => threeClip M s (r-1)

theorem three_affine_cap_spec (M : ℕ) (s r : ℤ) (z : Three.Sign) :
    ThreeCap M (threeAffineCap M s r z)
      (fun n => z.matchesValue (s * (n : ℤ) + r)) := by
  cases z with
  | negative =>
    apply (three_clip_spec M (-s) (-r-1)).of_iff
    intro n
    simp only [Three.Sign.matchesValue,neg_mul]
    omega
  | zero =>
    apply ((three_clip_spec M s r).inter (three_clip_spec M (-s) (-r))).of_iff
    intro n
    simp only [Three.Sign.matchesValue,neg_mul]
    omega
  | positive =>
    apply (three_clip_spec M s (r-1)).of_iff
    intro n
    simp only [Three.Sign.matchesValue]
    omega

def threeSignFits (B : ℕ) (l : List ThreeTest) (d e m : ℕ) : Prop :=
  ∀ a b c s, ThreeTest.sign a b c s ∈ l →
    s.matchesValue (Three.row B a b c (m+d+e) (m+d) m)

theorem three_fits_window {B q M U m d e : ℕ} {l : List ThreeTest}
    (hq : 0 < q) (hc : ThreeCap M U (threeSignFits B l d e))
    (hm : m ≤ M) (h : threeFits B q l m d e) :
    ∃ n ∈ threeWindow q U, m ≤ n ∧ n ≤ M ∧ threeFits B q l n d e := by
  have hs : threeSignFits B l d e m :=
    fun a b c s ht => h (.sign a b c s) ht
  obtain ⟨hu,hi⟩ := hc.2 m hm hs
  obtain ⟨P,hp,hb,hper⟩ := three_read_period B hq
  obtain ⟨n,hn,hmn,hphase⟩ := three_window_raise hp hb hu
  have hnu := ((three_window_mem q U n).mp hn).1
  refine ⟨n,hn,hmn,hnu.trans hc.1,?_⟩
  intro t ht
  cases t with
  | sign a b c s => exact hi n hmn hnu a b c s ht
  | residue a b c r =>
    exact three_residue_move hper hphase (Or.inl rfl) (Or.inl rfl)
      a b c r (h (.residue a b c r) ht)

end
end FixedQuery.Astra
