import Extensions.Astra0040

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

inductive ThreeTest where
  | sign (a b c : ℤ) (s : Three.Sign)
  | residue (a b c r : ℤ)

def ThreeTest.holds (B q m d e : ℕ) : ThreeTest → Prop
  | .sign a b c s =>
      s.matchesValue (Three.row B a b c (m+d+e) (m+d) m)
  | .residue a b c r =>
      (q : ℤ) ∣ Three.row B a b c (m+d+e) (m+d) m - r

def threeFits (B q : ℕ) (l : List ThreeTest) (m d e : ℕ) : Prop :=
  ∀ t ∈ l, t.holds B q m d e

def threeLoad : List ThreeTest → ℕ × ℕ
  | [] => (0,1)
  | .residue _ _ _ _ :: l => threeLoad l
  | .sign _ b c _ :: l =>
      (max (max b.natAbs c.natAbs) (threeLoad l).1,
       (if c = 0 then 1 else c.natAbs) * (threeLoad l).2)

theorem three_load_spec (l : List ThreeTest) :
    0 < (threeLoad l).2 ∧
    ∀ a b c s, ThreeTest.sign a b c s ∈ l →
      b.natAbs ≤ (threeLoad l).1 ∧ c.natAbs ≤ (threeLoad l).1 ∧
      (c ≠ 0 → c.natAbs ∣ (threeLoad l).2) := by
  induction l with
  | nil => simp [threeLoad]
  | cons t l ih =>
    cases t with
    | residue a b c r =>
      refine ⟨ih.1,fun u v w s h => ih.2 u v w s ?_⟩
      rcases List.mem_cons.mp h with he | hl
      · cases he
      · exact hl
    | sign a b c s =>
      have hp : 0 < (if c = 0 then 1 else c.natAbs) := by
        split <;> omega
      refine ⟨Nat.mul_pos hp ih.1,?_⟩
      intro u v w z h
      rcases List.mem_cons.mp h with he | hl
      · cases he
        simp only [threeLoad]
        refine ⟨by omega,by omega,fun hn => ?_⟩
        rw [if_neg hn]
        exact dvd_mul_right _ _
      · obtain ⟨hv,hw,hd⟩ := ih.2 u v w z hl
        simp only [threeLoad]
        exact ⟨by omega,by omega,fun hn => dvd_mul_of_dvd_right (hd hn) _⟩

theorem three_sign_move {B C L m d e n f g : ℕ} {a b c : ℤ}
    (hs : ThreeSigns B C L m d e n f g)
    (hb : b.natAbs ≤ C) (hc : c.natAbs ≤ C)
    (hd : c ≠ 0 → c.natAbs ∣ L) (s : Three.Sign) :
    s.matchesValue (Three.row B a b c (m+d+e) (m+d) m) ↔
    s.matchesValue (Three.row B a b c (n+f+g) (n+f) n) := by
  have hp := hs a b c hb hc hd
  have hn := hs (-a) (-b) (-c)
    (by simpa only [Int.natAbs_neg] using hb)
    (by simpa only [Int.natAbs_neg] using hc)
    (by simpa only [Int.natAbs_neg,neg_ne_zero] using hd)
  have opp (x y z : ℕ) :
      Three.row B (-a) (-b) (-c) x y z = -Three.row B a b c x y z := by
    unfold Three.row
    ring
  rw [opp,opp] at hn
  cases s <;> simp only [Three.Sign.matchesValue] <;> omega

theorem three_residue_move {B q P m d e n f g : ℕ}
    (hp : ThreeReadPeriod B q P)
    (hm : ThreePhase q P m n) (hd : ThreePhase q P d f)
    (he : ThreePhase q P e g) (a b c r : ℤ)
    (h : (q : ℤ) ∣ Three.row B a b c (m+d+e) (m+d) m - r) :
    (q : ℤ) ∣ Three.row B a b c (n+f+g) (n+f) n - r := by
  obtain ⟨hx,hy,hz⟩ := three_phase_readings hp hm hd he
  have hv : (q : ℤ) ∣
      (Three.row B a b c (m+d+e) (m+d) m - r) -
      (Three.row B a b c (n+f+g) (n+f) n - r) := by
    rw [show (Three.row B a b c (m+d+e) (m+d) m - r) -
        (Three.row B a b c (n+f+g) (n+f) n - r) =
        a * (Three.A B (m+d+e) - Three.A B (n+f+g)) +
        b * (Three.A B (m+d) - Three.A B (n+f)) +
        c * (Three.A B m - Three.A B n) by unfold Three.row; ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hx _)
      (dvd_mul_of_dvd_right hy _)) (dvd_mul_of_dvd_right hz _)
  simpa only [sub_sub_cancel] using dvd_sub h hv

theorem three_fits_stable {B q P : ℕ} (l : List ThreeTest)
    (hp : ThreeReadPeriod B q P) :
    ThreeStable B (threeLoad l).1 (threeLoad l).2 q P (threeFits B q l) := by
  intro m d e n f g h hm hd he hs t ht
  have hv := h t ht
  cases t with
  | sign a b c s =>
    obtain ⟨hb,hc,hdiv⟩ := (three_load_spec l).2 a b c s ht
    exact (three_sign_move hs hb hc hdiv s).mp hv
  | residue a b c r =>
    exact three_residue_move hp hm hd he a b c r hv

theorem three_fixed_scan {B C E D F M L q : ℕ}
    {R : ℕ → ℕ → ℕ → Prop}
    (hB : 2 ≤ B) (hL : 0 < L) (hq : 0 < q)
    (hE : 2*C + q + q*q ≤ E)
    (hD : (C+1)*(E+1) + L*(q+q*q) ≤ D)
    (hF : D + q*q*(L*(q*q)) ≤ F) (hM : threeRay B C F E q ≤ M)
    (hR : ∀ P, ThreeReadPeriod B q P → ThreeStable B C L q P R)
    (T : ℕ) :
    (∃ m d e : ℕ, T < m ∧ R m d e) ↔
    ∃ n ≤ M+q*q, ∃ f ≤ F, ∃ g ≤ E, R n f g ∧
      (T < n ∨ M < n ∨ (D < f ∧ q < n)) := by
  obtain ⟨P,hP,hbound,hper⟩ := three_read_period B hq
  have hr : ThreeStable B C L q P R := by
    intro m d e n f g h hm hd he hs
    exact hR P hper h hm hd he hs
  have hd := Nat.mul_le_mul_left L (Nat.add_le_add_left hbound q)
  have hf := Nat.mul_le_mul hbound (Nat.mul_le_mul_left L hbound)
  have scan := three_threshold_scan hB hL hq hP
    (by omega : 2*C+q+P ≤ E)
    (by omega : (C+1)*(E+1)+L*(q+P) ≤ D)
    (by omega : D+P*(L*P) ≤ F) hM hr T
  constructor
  · intro h
    obtain ⟨n,hn,w⟩ := scan.mp h
    exact ⟨n,by omega,w⟩
  · rintro ⟨n,_,f,hf',g,hg,h,ht⟩
    by_cases hn : n ≤ M+P
    · exact scan.mpr ⟨n,hn,f,hf',g,hg,h,ht⟩
    obtain ⟨k,hk,_,hkr⟩ := three_ray_move hB hP hr hf' hg h
      (by omega : threeRay B C F E q < n)
      (by omega : threeRay B C F E q ≤ M+T)
    exact ⟨k,f,g,by omega,hkr⟩

theorem three_test_scan {B q : ℕ} (hB : 2 ≤ B) (hq : 0 < q)
    (l : List ThreeTest) (T : ℕ) :
    let C := (threeLoad l).1
    let L := (threeLoad l).2
    let E := 2*C + q + q*q
    let D := (C+1)*(E+1) + L*(q+q*q)
    let F := D + q*q*(L*(q*q))
    let M := threeRay B C F E q
    (∃ m d e : ℕ, T < m ∧ threeFits B q l m d e) ↔
    ∃ n ≤ M+q*q, ∃ f ≤ F, ∃ g ≤ E, threeFits B q l n f g ∧
      (T < n ∨ M < n ∨ (D < f ∧ q < n)) := by
  intro C L E D F M
  exact three_fixed_scan (C := C) (L := L) (E := E) (D := D)
    (F := F) (M := M) hB (three_load_spec l).1 hq
    (le_refl _) (le_refl _) (le_refl _) (le_refl _)
    (fun _ hp => three_fits_stable l hp) T

end
end FixedQuery.Astra
