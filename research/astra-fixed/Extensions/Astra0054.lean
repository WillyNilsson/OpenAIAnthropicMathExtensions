import Extensions.Astra0053

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def ThreeShortMin (C H X L P n : ℕ) : Prop :=
  n < L+P ∨
    ∃ u ≤ H, ∃ v : ℕ, 0 < v ∧ v ≤ C ∧
      ∃ r ≤ v*P, v*n = u*X+r

theorem three_farey_short {P L m : ℕ} (hp : 0 < P) (hm : L ≤ m)
    (C H X : ℕ) :
    ∃ n : ℕ, L ≤ n ∧ n ≤ m ∧ n % P = m % P ∧
      ThreeFarey C H X X m n ∧ ThreeShortMin C H X L P n := by
  let R (n : ℕ) := L ≤ n ∧ n % P = m % P ∧ ThreeFarey C H X X m n
  have hself : R m :=
    ⟨hm,rfl,fun _ _ _ _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  have hex : ∃ n, R n := ⟨m,hself⟩
  let n := Nat.find hex
  obtain ⟨hl,hr,hg⟩ : R n := Nat.find_spec hex
  have hnm : n ≤ m := Nat.find_min' hex hself
  refine ⟨n,hl,hnm,hr,hg,?_⟩
  by_contra hs
  have hlarge : L+P ≤ n :=
    le_of_not_gt (fun h => hs (Or.inl h))
  have hd : n-P < Nat.find hex := by
    change n-P < n
    omega
  apply Nat.find_min hex hd
  refine ⟨by omega,?_,?_⟩
  · calc
      (n-P) % P = (n-P+P) % P := by rw [Nat.add_mod_right]
      _ = n % P := by rw [Nat.sub_add_cancel (by omega : P ≤ n)]
      _ = m % P := hr
  · intro a ha b hb hbc
    obtain ⟨h₁,h₂⟩ := hg a ha b hb hbc
    have hle := Nat.mul_le_mul_left b (Nat.sub_le n P)
    by_cases hu : b*n < a*X
    · omega
    have hstrict : a*X < b*(n-P) := by
      by_contra hx
      have he : b*n = b*(n-P) + b*P := by
        rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : P ≤ n)]
      exact hs (Or.inr ⟨a,ha,b,hb,hbc,b*n-a*X,by omega,by omega⟩)
    omega

theorem three_short_offset {C H X L P n : ℕ}
    (h : ThreeShortMin C H X L P n) :
    n < L+P ∨ ∃ u ≤ H, ∃ v : ℕ, 0 < v ∧ v ≤ C ∧
      ∃ j ≤ P, n = u*X/v+j := by
  rcases h with hs | ⟨u,hu,v,hv,hc,r,hr,he⟩
  · exact Or.inl hs
  let k := u*X/v
  have hdiv : u*X%v + v*k = u*X := Nat.mod_add_div _ _
  have hrem := Nat.mod_lt (u*X) hv
  have hl : k ≤ n := by
    by_contra hx
    have := Nat.mul_lt_mul_of_pos_left (show n < k by omega) hv
    omega
  have hh : n ≤ k+P := by
    by_contra hx
    have hle := Nat.mul_le_mul_left v (show k+P+1 ≤ n by omega)
    rw [Nat.mul_succ,Nat.mul_add] at hle
    omega
  exact Or.inr ⟨u,hu,v,hv,hc,n-k,by omega,
    show n = k+(n-k) by omega⟩

theorem three_centered_sign {B C U m d e : ℕ} {a b c : ℤ}
    (hB : 2 ≤ B) (hb : b.natAbs * e ≤ U) (hc : c.natAbs ≤ C)
    (hm : U*B^d + C*(d+e) < m) (s : Three.Sign) :
    s.matchesValue (Three.row B a b c (m+d+e) (m+d) m) ↔
      s.matchesValue (if threeSlope B d e a b c = 0 then
        threeIntercept B d e a b else threeSlope B d e a b c) := by
  rw [← three_affine_sign hB]
  by_cases hs : threeSlope B d e a b c = 0
  · rw [if_pos hs,hs,zero_mul,zero_add]
  rw [if_neg hs]
  let z := b * (e : ℤ) * ((B^d : ℕ) : ℤ) + c * ((d+e : ℕ) : ℤ)
  have hsmall : z.natAbs < m := by
    have h₁ : (b * (e : ℤ) * ((B^d : ℕ) : ℤ)).natAbs ≤ U*B^d := by
      rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ hb
    have h₂ : (c * ((d+e : ℕ) : ℤ)).natAbs ≤ C*(d+e) := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ hc
    unfold z
    omega
  have hbig : z.natAbs <
      (threeSlope B d e a b c * ((m+d+e : ℕ) : ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact lt_of_lt_of_le (show z.natAbs < m+d+e by omega)
      (Nat.le_mul_of_pos_left _ (by omega : 0 < (threeSlope B d e a b c).natAbs))
  rw [show threeSlope B d e a b c * (m : ℤ) + threeIntercept B d e a b =
      threeSlope B d e a b c * ((m+d+e : ℕ) : ℤ) - z by
        simp only [z,threeSlope,threeIntercept,Int.natCast_add,Int.natCast_pow,pow_add]
        ring]
  have keep : s.matchesValue (threeSlope B d e a b c * ((m+d+e : ℕ) : ℤ) - z) ↔
      s.matchesValue (threeSlope B d e a b c * ((m+d+e : ℕ) : ℤ)) := by
    cases s <;> simp only [Three.Sign.matchesValue] <;> omega
  exact keep.trans (three_sign_scale_pos (by omega) s)

theorem three_short_minimum {B q P U T m d e : ℕ} {l : List ThreeTest}
    (hB : 2 ≤ B) (hq : 0 < q) (hP : 0 < P)
    (hp : ThreeReadPeriod B q P) (he : (threeLoad l).1 * e ≤ U)
    (ht : T ≤ m) (h : threeFits B q l m d e) :
    let C := (threeLoad l).1
    let L := T+q+U+U*(C*(U+1))+C*(d+e)
    ∃ n : ℕ, T ≤ n ∧ n ≤ m ∧ ThreePhase q P m n ∧
      ThreeShortMin C U (B^d) L P n ∧ threeFits B q l n d e := by
  intro C L
  by_cases hm : m < L
  · exact ⟨m,ht,le_rfl,Or.inl rfl,Or.inl (by omega),h⟩
  obtain ⟨n,hn,hnm,hr,hg,hshort⟩ :=
    three_farey_short hP (Nat.le_of_not_gt hm) C U (B^d)
  have hbase : T+q+U+U*(C*(U+1))+C*(d+e) ≤ n := hn
  have hmn : ThreePhase q P m n := Or.inr ⟨by omega,by omega,hr.symm⟩
  refine ⟨n,by omega,hnm,hmn,hshort,fun t ht' => ?_⟩
  cases t with
  | residue a b c r =>
    exact three_residue_move hp hmn (Or.inl rfl) (Or.inl rfl)
      a b c r (h (.residue a b c r) ht')
  | sign a b c s =>
    obtain ⟨hb,hc,_⟩ := (three_load_spec l).2 a b c s ht'
    have hbe := (Nat.mul_le_mul_right e hb).trans he
    have hcc : c.natAbs ≤ C := hc
    have hv := h (.sign a b c s) ht'
    by_cases hd : C*(U+1) < B^d
    · by_cases hs : threeGapSlope B e a b = 0
      · exact (three_farey_zero_slope hB (by omega) (by omega) hs hbe hcc hg s).mp hv
      have hcd := (Nat.mul_le_mul_right (U+1) hcc).trans_lt hd
      exact (three_middle_slope_sign hB hs hbe (by omega : U < n+d) hcd s).mpr
        ((three_middle_slope_sign hB hs hbe (by omega : U < m+d) hcd s).mp hv)
    · have hpow := Nat.mul_le_mul_left U (Nat.le_of_not_gt hd)
      have hs : U*B^d + C*(d+e) < n := by omega
      exact (three_centered_sign hB hbe hcc hs s).mpr
        ((three_centered_sign hB hbe hcc (hs.trans_le hnm) s).mp hv)

end
end FixedQuery.Astra
