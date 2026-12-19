import Extensions.Astra0044

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def threePowTrace (B q n : ℕ) : ℕ × ℕ :=
  if n = 0 then (1 % q,0) else
    let p := threePowTrace B q (n / 2)
    let s := p.1 * p.1 % q
    ((if n % 2 = 0 then s else s * (B % q) % q),p.2+1)
  termination_by n
  decreasing_by omega

theorem three_pow_trace (B q n : ℕ) :
    (threePowTrace B q n).1 = B^n % q ∧
    ∀ k : ℕ, n < 2^k → (threePowTrace B q n).2 ≤ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [threePowTrace,if_pos rfl]
      simp
    obtain ⟨hv,hk⟩ := ih (n / 2) (by omega)
    let p := threePowTrace B q (n / 2)
    let s := p.1 * p.1 % q
    have hs : s = B^(n/2+n/2) % q := by
      unfold s p
      rw [hv,← Nat.mul_mod,pow_add]
    rw [threePowTrace,if_neg hn]
    constructor
    · change (if n % 2 = 0 then s else s * (B % q) % q) = B^n % q
      rw [hs]
      split
      · exact congrArg (fun j : ℕ => B^j % q) (by omega : n/2+n/2 = n)
      · rw [← Nat.mul_mod,← pow_succ]
        exact congrArg (fun j : ℕ => B^j % q) (by omega : n/2+n/2+1 = n)
    · intro k h
      cases k with
      | zero =>
        rw [pow_zero] at h
        omega
      | succ k =>
        rw [pow_succ] at h
        exact Nat.succ_le_succ (hk k (by omega))

theorem three_pow_divides (B q m : ℕ) :
    (q : ℤ) ∣ (B : ℤ)^m - ((threePowTrace B q m).1 : ℤ) := by
  rw [(three_pow_trace B q m).1]
  refine ⟨((B^m / q : ℕ) : ℤ),?_⟩
  have h := congrArg (fun x : ℕ => (x : ℤ)) (Nat.mod_add_div (B^m) q)
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at h
  omega

theorem three_reduced_residue (B q m : ℕ) (v r : ℤ) :
    (q : ℤ) ∣ v * ((threePowTrace B q m).1 : ℤ) - r ↔
    (q : ℤ) ∣ v * (B : ℤ)^m - r := by
  have hd := dvd_mul_of_dvd_right (three_pow_divides B q m) v
  have he : v * (B : ℤ)^m - r =
      (v * ((threePowTrace B q m).1 : ℤ) - r) +
        v * ((B : ℤ)^m - ((threePowTrace B q m).1 : ℤ)) := by ring
  rw [he]
  constructor
  · exact fun h => dvd_add h hd
  · intro h
    simpa only [add_sub_cancel_right] using dvd_sub h hd

def threeSignBool (v : ℤ) : Three.Sign → Bool
  | .negative => decide (v < 0)
  | .zero => decide (v = 0)
  | .positive => decide (0 < v)

theorem three_sign_bool (v : ℤ) (s : Three.Sign) :
    threeSignBool v s = true ↔ s.matchesValue v := by
  cases s <;> simp [threeSignBool,Three.Sign.matchesValue]

def threeNormAtom (B q m d e w : ℕ) : ThreeTest → Bool
  | .sign a b c s =>
      threeSignBool (threeSlope B d e a b c * (m : ℤ) +
        threeIntercept B d e a b) s
  | .residue a b c r =>
      decide ((q : ℤ) ∣ (threeSlope B d e a b c * (m : ℤ) +
        threeIntercept B d e a b) * (w : ℤ) - r)

theorem three_norm_atom {B : ℕ} (hB : 2 ≤ B)
    (q m d e : ℕ) (t : ThreeTest) :
    threeNormAtom B q m d e (threePowTrace B q m).1 t = true ↔
      t.holds B q m d e := by
  cases t with
  | sign a b c s =>
    rw [threeNormAtom,three_sign_bool,ThreeTest.holds]
    exact three_affine_sign hB m d e a b c s
  | residue a b c r =>
    rw [threeNormAtom,decide_eq_true_iff,ThreeTest.holds,three_affine_factor]
    exact three_reduced_residue B q m _ r

def threeCheck (B q : ℕ) (l : List ThreeTest) (m d e : ℕ) : Bool :=
  let w := (threePowTrace B q m).1
  l.all (threeNormAtom B q m d e w)

theorem three_check_spec {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    (l : List ThreeTest) (m d e : ℕ) :
    threeCheck B q l m d e = true ↔ threeFits B q l m d e := by
  simp only [threeCheck,List.all_eq_true,three_norm_atom hB,threeFits]

def threeEntry (B q : ℕ) (l : List ThreeTest) : ℕ × ℕ :=
  let C := (threeLoad l).1
  let L := (threeLoad l).2
  let E := 2*C + q + q*q
  let D := (C+1)*(E+1) + L*(q+q*q)
  let F := D + q*q*(L*(q*q))
  let M := threeRay B C F E q
  (M,threePeak q M D (threeCheck B q l) (threeSamples B q M F E l))

theorem three_entry_exact {B q : ℕ} (hB : 2 ≤ B) (hq : 0 < q)
    (l : List ThreeTest) :
    ThreeExact (fun m => ∃ d e, threeFits B q l m d e)
      (threeEntry B q l).1 (threeEntry B q l).2 :=
  three_window_peak hB hq l (threeCheck B q l) (three_check_spec hB q l)

theorem three_exact_query {R : ℕ → Prop} {M v : ℕ}
    (h : ThreeExact R M v) (T : ℕ) :
    min T (M+1) < v ↔ ∃ n, T ≤ n ∧ R n := by
  by_cases hu : M+1 < v
  · exact iff_of_true (by omega) (h.2.1.mp hu T)
  by_cases hz : v = 0
  · exact iff_of_false (by omega) (fun ⟨n,_,hn⟩ => h.1.mp hz ⟨n,hn⟩)
  obtain ⟨hr,hmax⟩ := (h.2.2 (v-1)).mp ⟨by omega,by omega⟩
  constructor
  · intro ht
    exact ⟨v-1,by omega,hr⟩
  · rintro ⟨n,hn,hrn⟩
    have := hmax n hrn
    omega

def threeThreshold (B q : ℕ) (l : List ThreeTest) (T : ℕ) : Bool :=
  let r := threeEntry B q l
  decide (min T (r.1+1) < r.2)

theorem three_threshold_correct {B q : ℕ} (hB : 2 ≤ B) (hq : 0 < q)
    (l : List ThreeTest) (T : ℕ) :
    threeThreshold B q l T = true ↔
      ∃ m, T ≤ m ∧ ∃ d e, threeFits B q l m d e := by
  unfold threeThreshold
  exact decide_eq_true_iff.trans (three_exact_query (three_entry_exact hB hq l) T)

end
end FixedQuery.Astra
