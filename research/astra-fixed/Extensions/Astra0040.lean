import Extensions.Astra0039

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def threeRay (B C F E q : ℕ) : ℕ :=
  q + C * E * B^F + C * (F+E)

theorem three_ray_signs {B C F E L q m n d e : ℕ}
    (hB : 2 ≤ B) (hd : d ≤ F) (he : e ≤ E)
    (hm : threeRay B C F E q < m) (hn : threeRay B C F E q < n) :
    ThreeSigns B C L m d e n d e := by
  intro a b c hb hc _
  let s := a * (B : ℤ) ^ (d+e) + b * (B : ℤ) ^ d + c
  let r := b * (e : ℤ) * (B : ℤ) ^ d + c * ((d : ℤ) + e)
  have hr : r.natAbs ≤ C * E * B^F + C * (F+E) := by
    unfold r
    refine (Int.natAbs_add_le _ _).trans ?_
    simp only [Int.natAbs_mul,Int.natAbs_pow,← Int.natCast_add,Int.natAbs_natCast]
    exact Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul hb he)
        (Nat.pow_le_pow_right (by omega : 0 < B) hd))
      (Nat.mul_le_mul hc (Nat.add_le_add hd he))
  have factor (x : ℕ) :
      0 ≤ Three.row B a b c (x+d+e) (x+d) x ↔
      0 ≤ s * ((x : ℤ) + d + e) + -r := by
    have eq : Three.row B a b c (x+d+e) (x+d) x =
        (s * ((x : ℤ) + d + e) + -r) * (B : ℤ)^x := by
      simp only [Three.row,Three.A,s,r,Int.natCast_add,pow_add]
      ring
    rw [eq,three_pos_factor (pow_pos (by omega : (0 : ℤ) < B) x)]
  rw [factor,factor]
  by_cases hs : s = 0
  · simp [hs]
  have tail (x : ℕ) (hx : threeRay B C F E q < x) :
      0 ≤ s * ((x : ℤ) + d + e) + -r ↔ 0 ≤ s := by
    unfold threeRay at hx
    have hstrict : (-r).natAbs < (s * ((x : ℤ) + d + e)).natAbs := by
      rw [Int.natAbs_neg,Int.natAbs_mul,← Int.natCast_add,
        ← Int.natCast_add,Int.natAbs_natCast]
      exact lt_of_lt_of_le (by omega : r.natAbs < x+d+e)
        (Nat.le_mul_of_pos_left _ (by omega))
    have absorb {u v : ℤ} (h : v.natAbs < u.natAbs) :
        0 ≤ u + v ↔ 0 ≤ u := by omega
    rw [absorb hstrict,three_pos_factor (by omega : (0 : ℤ) < x+d+e)]
  exact (tail m hm).trans (tail n hn).symm

def ThreeStable (B C L q P : ℕ) (R : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ {m d e n f g : ℕ}, R m d e →
    ThreePhase q P m n → ThreePhase q P d f → ThreePhase q P e g →
    ThreeSigns B C L m d e n f g → R n f g

theorem three_ray_move {B C F E L q P m d e T : ℕ}
    {R : ℕ → ℕ → ℕ → Prop}
    (hB : 2 ≤ B) (hP : 0 < P) (hR : ThreeStable B C L q P R)
    (hd : d ≤ F) (he : e ≤ E) (h : R m d e)
    (hm : threeRay B C F E q < m) (ht : threeRay B C F E q ≤ T) :
    ∃ n : ℕ, T < n ∧ n ≤ T+P ∧ R n d e := by
  obtain ⟨n,hr,_,hp,hl⟩ := three_shift_residue hP T m
  have hq : q ≤ threeRay B C F E q := by unfold threeRay; omega
  have hn := hp (by omega)
  exact ⟨n,hn,hl,hR h (Or.inr ⟨by omega,by omega,hr.symm⟩)
    (Or.inl rfl) (Or.inl rfl) (three_ray_signs hB hd he hm (by omega))⟩

theorem three_wide_pump {B C E D L q P m d e : ℕ}
    {R : ℕ → ℕ → ℕ → Prop}
    (hB : 2 ≤ B) (hL : 0 < L) (hP : 0 < P)
    (hD : (C+1)*(E+1) + L*(q+P) ≤ D)
    (hR : ThreeStable B C L q P R)
    (h : R m d e) (hm : q < m) (hd : D < d) (he : e ≤ E)
    (T : ℕ) : ∃ n f : ℕ, T < n ∧ R n f e := by
  have hqD : q ≤ D := by
    have hl := Nat.le_mul_of_pos_left (q+P) hL
    omega
  have hpD : L*P ≤ D := by
    have hl := Nat.mul_le_mul_left L (show P ≤ q+P by omega)
    omega
  obtain ⟨f,hf,_,hr,hpow⟩ := three_gap_representative B
    (T := D + L*(T+q+P)) (Nat.mul_pos hL hP) hP
    (by omega) (by omega : L*P ≤ d)
  have hx : L*(T+q+P) < B^f :=
    (show L*(T+q+P) ≤ f by omega).trans_lt (Nat.lt_pow_self hB)
  obtain ⟨n,hn,_,hnr,hs⟩ := three_joint_gap_transport
    (C := C) (E := E) (T := T+q) (f := f) hB hL hP (by omega : 0 < m)
    (by omega : (C+1)*(E+1) ≤ d) (by omega) hx hpow
  exact ⟨n,f,by omega,hR h (Or.inr ⟨hm.le,by omega,hnr.symm⟩)
    (Or.inr ⟨by omega,by omega,hr⟩) (Or.inl rfl)
    (fun a b c hb hc hv => hs a b c e hb hc hv he)⟩

theorem three_threshold_scan {B C E D F M L q P : ℕ}
    {R : ℕ → ℕ → ℕ → Prop}
    (hB : 2 ≤ B) (hL : 0 < L) (hq : 0 < q) (hP : 0 < P)
    (hE : 2*C + q + P ≤ E)
    (hD : (C+1)*(E+1) + L*(q+P) ≤ D)
    (hF : D + P*(L*P) ≤ F) (hM : threeRay B C F E q ≤ M)
    (hR : ThreeStable B C L q P R) (T : ℕ) :
    (∃ m d e : ℕ, T < m ∧ R m d e) ↔
    ∃ n ≤ M+P, ∃ f ≤ F, ∃ g ≤ E, R n f g ∧
      (T < n ∨ M < n ∨ (D < f ∧ q < n)) := by
  constructor
  · rintro ⟨m,d,e,ht,h⟩
    obtain ⟨n,f,g,hg,hf,hmn,hdf,heg,hn,_,hs⟩ :=
      three_compress_gaps hB hL hq hP hE hD m d e
    have hr := hR h hmn hdf heg hs
    have hf' := hf.trans hF
    by_cases hl : n ≤ M
    · refine ⟨n,by omega,f,hf',g,hg,hr,?_⟩
      rcases hn with hn | hn
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr hn)
    obtain ⟨k,hk,hkl,hkr⟩ := three_ray_move hB hP hR hf' hg hr
      (by omega : threeRay B C F E q < n) hM
    exact ⟨k,hkl,f,hf',g,hg,hkr,Or.inr (Or.inl hk)⟩
  · rintro ⟨n,_,f,hf,g,hg,hr,ht | hm | ⟨hd,hn⟩⟩
    · exact ⟨n,f,g,ht,hr⟩
    · obtain ⟨k,hk,_,hkr⟩ := three_ray_move hB hP hR hf hg hr
        (hM.trans_lt hm) (by omega : threeRay B C F E q ≤ M+T)
      exact ⟨k,f,g,by omega,hkr⟩
    · obtain ⟨k,u,hk,hkr⟩ := three_wide_pump hB hL hP hD hR hr hn hd hg T
      exact ⟨k,u,g,hk,hkr⟩

end
end FixedQuery.Astra
