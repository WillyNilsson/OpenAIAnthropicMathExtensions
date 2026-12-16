import Extensions.Astra0036

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem three_pos_factor {v w : ℤ} (hw : 0 < w) :
    0 ≤ v * w ↔ 0 ≤ v := by
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos (by omega) hw)
  · intro h
    exact mul_nonneg h hw.le

theorem three_grid_signed {L H X Y m n : ℕ} {h c : ℤ}
    (hL : 0 < L) (hX : 0 < X) (hY : 0 < Y)
    (hm : 0 < m) (hn : 0 < n)
    (hg : ThreeGrid L H X Y m n)
    (hh : h.natAbs ≤ H) (hdiv : c ≠ 0 → c.natAbs ∣ L) :
    0 ≤ h * (X : ℤ) + c * m ↔ 0 ≤ h * (Y : ℤ) + c * n := by
  have hx : (0 : ℤ) < X := by omega
  have hy : (0 : ℤ) < Y := by omega
  by_cases hc : c = 0
  · subst c
    simp only [zero_mul,add_zero,three_pos_factor hx,three_pos_factor hy]
  obtain ⟨k,hk⟩ := hdiv hc
  have hkpos : 0 < k := by
    by_contra ht
    rw [show k = 0 by omega,Nat.mul_zero] at hk
    omega
  have hkl : k ≤ L := by
    rw [hk]
    exact Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨h₁,h₂⟩ := hg (k * h.natAbs) (Nat.mul_le_mul hkl hh)
  have cancel (u v : ℕ) : k * u ≤ k * v ↔ u ≤ v := by
    refine ⟨fun h => ?_,Nat.mul_le_mul_left k⟩
    by_contra ht
    exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_left (by omega) hkpos)
  have hfac : L = k * c.natAbs := hk.trans (Nat.mul_comm _ _)
  simp only [hfac,Nat.mul_assoc,cancel] at h₁ h₂
  have formula (u v : ℤ) : 0 ≤ u + v ↔
      (0 ≤ u ∧ v.natAbs ≤ u.natAbs) ∨
      (0 ≤ v ∧ u.natAbs ≤ v.natAbs) := by omega
  have habs (u : ℤ) (v : ℕ) :
      (u * (v : ℤ)).natAbs = u.natAbs * v := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
  have hm' : (0 : ℤ) < m := by omega
  have hn' : (0 : ℤ) < n := by omega
  simp only [formula,habs,h₁,h₂,three_pos_factor hx,three_pos_factor hy,
    three_pos_factor hm',three_pos_factor hn']

theorem three_large_slope {B m d t : ℕ} {a h c : ℤ}
    (hB : 2 ≤ B) (ha : a ≠ 0)
    (hh : h.natAbs ≤ a.natAbs * t) (hd : t < d)
    (hc : c.natAbs ≤ d) :
    0 ≤ Three.lowerValue B a h c m d ↔ 0 ≤ a := by
  have hp : 0 < a.natAbs := by omega
  have hgap : m + h.natAbs < (a * (m + (d : ℤ))).natAbs := by
    rw [Int.natAbs_mul,← Int.natCast_add,Int.natAbs_natCast,Nat.mul_add]
    have h₁ := Nat.le_mul_of_pos_left m hp
    have h₂ := Nat.mul_lt_mul_of_pos_left hd hp
    omega
  have habs : m < (a * (m + (d : ℤ)) + h).natAbs := by omega
  have hpow : c.natAbs < B ^ d := hc.trans_lt (Nat.lt_pow_self hB)
  have hstrict : (c * (m : ℤ)).natAbs <
      ((a * (m + (d : ℤ)) + h) * (B : ℤ) ^ d).natAbs := by
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow]
    rw [Nat.mul_comm c.natAbs]
    exact Nat.mul_lt_mul_of_lt_of_lt habs hpow
  have absorb {u v : ℤ} (hv : v.natAbs < u.natAbs) :
      0 ≤ u + v ↔ 0 ≤ u := by omega
  rw [Three.lowerValue,absorb hstrict,
    three_pos_factor (pow_pos (by omega : (0 : ℤ) < B) d),
    absorb (show h.natAbs < (a * (m + (d : ℤ))).natAbs by omega),
    three_pos_factor (by omega : (0 : ℤ) < m + (d : ℤ))]

theorem three_sorted_grid {B C E L m n d f e : ℕ} {a b c : ℤ}
    (hB : 2 ≤ B) (hL : 0 < L) (hm : 0 < m) (hn : 0 < n)
    (hb : b.natAbs ≤ C) (hc : c.natAbs ≤ C)
    (hdiv : c ≠ 0 → c.natAbs ∣ L) (he : e ≤ E)
    (hd : (C+1) * (E+1) ≤ d) (hf : (C+1) * (E+1) ≤ f)
    (hg : ThreeGrid L (C * E) (B ^ d) (B ^ f) m n) :
    0 ≤ Three.row B a b c (m+d+e) (m+d) m ↔
    0 ≤ Three.row B a b c (n+f+e) (n+f) n := by
  let s := a * (B : ℤ) ^ e + b
  let h := (s - b) * (e : ℤ)
  have factor (x y : ℕ) :
      0 ≤ Three.row B a b c (x+y+e) (x+y) x ↔
      0 ≤ Three.lowerValue B s h c x y := by
    have eq : Three.row B a b c (x+y+e) (x+y) x =
        Three.lowerValue B s h c x y * (B : ℤ) ^ x := by
      simp only [Three.row,Three.A,Three.lowerValue,h,s,Int.natCast_add,pow_add]
      ring
    rw [eq,three_pos_factor (pow_pos (by omega : (0 : ℤ) < B) x)]
  rw [factor,factor]
  by_cases hs : s = 0
  · have hsmall : h.natAbs ≤ C * E := by
      simp only [h,hs,zero_sub,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
      exact Nat.mul_le_mul hb he
    have ht := three_grid_signed hL
      (Nat.pow_pos (by omega : 0 < B) (n := d))
      (Nat.pow_pos (by omega : 0 < B) (n := f))
      hm hn hg hsmall hdiv
    simpa only [Three.lowerValue,hs,zero_mul,zero_add,Int.natCast_pow] using ht
  have hbound : h.natAbs ≤ s.natAbs * ((C+1) * E) := by
    unfold h
    rw [Int.natAbs_mul,Int.natAbs_natCast,← Nat.mul_assoc]
    refine Nat.mul_le_mul ?_ he
    have hu := Int.natAbs_add_le s (-b)
    rw [Int.natAbs_neg,← sub_eq_add_neg] at hu
    rw [Nat.mul_succ]
    have hmul := Nat.le_mul_of_pos_left C (show 0 < s.natAbs by omega)
    omega
  rw [Nat.mul_succ] at hd hf
  exact (three_large_slope hB hs hbound (by omega : (C+1)*E < d)
    (by omega : c.natAbs ≤ d)).trans
    (three_large_slope hB hs hbound (by omega : (C+1)*E < f)
      (by omega : c.natAbs ≤ f)).symm

theorem three_joint_gap_transport {B C E L P T m d f : ℕ}
    (hB : 2 ≤ B) (hL : 0 < L) (hP : 0 < P) (hm : 0 < m)
    (hd : (C+1) * (E+1) ≤ d) (hf : (C+1) * (E+1) ≤ f)
    (hsize : L * (T + P) < B ^ f)
    (hmod : B ^ d % (L * P) = B ^ f % (L * P)) :
    ∃ n : ℕ, T < n ∧ n < (C * E + 1) * B ^ f ∧ n % P = m % P ∧
      ∀ (a b c : ℤ) (e : ℕ), b.natAbs ≤ C → c.natAbs ≤ C →
        (c ≠ 0 → c.natAbs ∣ L) → e ≤ E →
        (0 ≤ Three.row B a b c (m+d+e) (m+d) m ↔
         0 ≤ Three.row B a b c (n+f+e) (n+f) n) := by
  obtain ⟨n,ht,hbound,hr,hg⟩ := three_grid_transport (H := C * E)
    hL hP (Nat.pow_pos (by omega : 0 < B)) hm hsize hmod
  exact ⟨n,ht,hbound,hr,fun _ _ _ _ hb hc hv he =>
    three_sorted_grid hB hL hm (by omega) hb hc hv he hd hf hg⟩

end
end FixedQuery.Astra
