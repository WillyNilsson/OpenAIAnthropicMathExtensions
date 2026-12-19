import Extensions.Astra0038

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem three_top_sign {B m d e : ℕ} {a b c : ℤ}
    (hB : 2 ≤ B) (ha : a ≠ 0) (ht : 0 < m+d+e)
    (he : b.natAbs + c.natAbs < B^e) :
    0 ≤ Three.row B a b c (m+d+e) (m+d) m ↔ 0 ≤ a := by
  have hp : 0 < B := by omega
  have habs (i : ℕ) : (Three.A B i).natAbs = i * B^i := by
    simp only [Three.A,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow]
  have hmid : m * B^m ≤ (m+d) * B^(m+d) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp (by omega))
  have hl : (b * Three.A B (m+d) + c * Three.A B m).natAbs ≤
      (b.natAbs + c.natAbs) * ((m+d) * B^(m+d)) := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,habs,habs,Nat.add_mul b.natAbs]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hmid) _
  have hy : 0 < (m+d+e) * B^(m+d) := Nat.mul_pos ht (Nat.pow_pos hp)
  have hstrict : (b * Three.A B (m+d) + c * Three.A B m).natAbs <
      (a * Three.A B (m+d+e)).natAbs := by
    rw [Int.natAbs_mul,habs]
    calc
      _ ≤ _ := hl
      _ ≤ (b.natAbs + c.natAbs) * ((m+d+e) * B^(m+d)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ < B^e * ((m+d+e) * B^(m+d)) := Nat.mul_lt_mul_of_pos_right he hy
      _ = (m+d+e) * B^(m+d+e) := by rw [Nat.pow_add B (m+d)]; ring
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hval : 0 < Three.A B (m+d+e) := by
    exact mul_pos (by omega) (pow_pos (by omega) _)
  have absorb {u v : ℤ} (h : v.natAbs < u.natAbs) :
      0 ≤ u + v ↔ 0 ≤ u := by omega
  rw [Three.row,add_assoc,absorb hstrict,three_pos_factor hval]

theorem three_upper_stable {B m d e g : ℕ} {a b c : ℤ}
    (hB : 2 ≤ B) (he : b.natAbs + c.natAbs + 1 ≤ e)
    (hg : b.natAbs + c.natAbs + 1 ≤ g) :
    0 ≤ Three.row B a b c (m+d+e) (m+d) m ↔
    0 ≤ Three.row B a b c (m+d+g) (m+d) m := by
  by_cases ha : a = 0
  · simp [Three.row,ha]
  have wins (t : ℕ) (ht : b.natAbs + c.natAbs + 1 ≤ t) :
      0 ≤ Three.row B a b c (m+d+t) (m+d) m ↔ 0 ≤ a :=
    three_top_sign hB ha (by omega)
      (Nat.lt_trans (by omega : b.natAbs + c.natAbs < t) (Nat.lt_pow_self hB))
  exact (wins e he).trans (wins g hg).symm

def ThreeSigns (B C L m d e n f g : ℕ) : Prop :=
  ∀ a b c : ℤ, b.natAbs ≤ C → c.natAbs ≤ C →
    (c ≠ 0 → c.natAbs ∣ L) →
    (0 ≤ Three.row B a b c (m+d+e) (m+d) m ↔
     0 ≤ Three.row B a b c (n+f+g) (n+f) n)

theorem three_tiny_grid {L H X Y m : ℕ}
    (hx : L * m < X) (hy : L * m < Y) :
    ThreeGrid L H X Y m m := by
  intro j _
  by_cases hz : j = 0
  · subst j
    simp
  have hj : 0 < j := by omega
  have hu := Nat.le_mul_of_pos_left X hj
  have hv := Nat.le_mul_of_pos_left Y hj
  omega

theorem three_small_minimum {B C E L q m d f e : ℕ}
    (hB : 2 ≤ B) (hL : 0 < L) (hq : 0 < q)
    (hm : m ≤ q) (he : e ≤ E)
    (hd : (C+1)*(E+1) + L*q < d)
    (hf : (C+1)*(E+1) + L*q < f) :
    ThreeSigns B C L m d e m f e := by
  intro a b c hb hc hv
  have aux (u v w : ℕ) (hu : 0 < u) (hs : u ≤ q)
      (hdv : (C+1)*(E+1) + L*q ≤ v)
      (hfw : (C+1)*(E+1) + L*q ≤ w)
      (r : ℤ) (hr : r.natAbs ≤ C) (ht : r ≠ 0 → r.natAbs ∣ L) :
      0 ≤ Three.row B a b r (u+v+e) (u+v) u ↔
      0 ≤ Three.row B a b r (u+w+e) (u+w) u := by
    have hl := Nat.mul_le_mul_left L hs
    have hx : L*u < B^v :=
      (show L*u ≤ v by omega).trans_lt (Nat.lt_pow_self hB)
    have hy : L*u < B^w :=
      (show L*u ≤ w by omega).trans_lt (Nat.lt_pow_self hB)
    exact three_sorted_grid hB hL hu hu hb hr ht he
      (by omega) (by omega) (three_tiny_grid hx hy)
  by_cases hz : m = 0
  · subst m
    have h := aux 1 (d-1) (f-1) (by omega) hq (by omega) (by omega)
      0 (by simp) (by simp)
    rw [show 1+(d-1) = d by omega,show 1+(f-1) = f by omega] at h
    simpa [Three.row,Three.A] using h
  exact aux m d f (by omega) hm hd.le hf.le c hc hv

theorem three_compress_gaps {B C E D L q P : ℕ}
    (hB : 2 ≤ B) (hL : 0 < L) (hq : 0 < q) (hP : 0 < P)
    (hE : 2*C + q + P ≤ E)
    (hD : (C+1)*(E+1) + L*(q+P) ≤ D)
    (m d e : ℕ) :
    ∃ n f g : ℕ, g ≤ E ∧ f ≤ D + P*(L*P) ∧
      ThreePhase q P m n ∧ ThreePhase q P d f ∧ ThreePhase q P e g ∧
      (n = m ∨ (D < f ∧ q < n)) ∧
      (D < d → D < f ∧ n < (C*E+1)*B^f) ∧
      ThreeSigns B C L m d e n f g := by
  have up : ∃ g : ℕ, g ≤ E ∧ ThreePhase q P e g ∧
      ThreeSigns B C L m d e m d g := by
    by_cases he : e ≤ E
    · exact ⟨e,he,Or.inl rfl,fun _ _ _ _ _ _ => Iff.rfl⟩
    obtain ⟨g,hr,_,hp,hl⟩ := three_shift_residue hP (2*C+q) e
    have hg := hp (by omega)
    refine ⟨g,by omega,Or.inr ⟨by omega,by omega,hr.symm⟩,?_⟩
    intro a b c hb hc _
    exact three_upper_stable hB (by omega) (by omega)
  obtain ⟨g,hg,heg,hu⟩ := up
  by_cases hd : d ≤ D
  · exact ⟨m,d,g,hg,by omega,Or.inl rfl,Or.inl rfl,heg,Or.inl rfl,
      fun h => False.elim (by omega),hu⟩
  have hsize : L*(q+P) ≤ D := by omega
  have hqD : q ≤ D := by
    have hl := Nat.le_mul_of_pos_left (q+P) hL
    omega
  have hpD : L*P ≤ D := by
    rw [Nat.mul_add L q P] at hsize
    omega
  obtain ⟨f,hf,hbound,hr,hpow⟩ := three_gap_representative B
    (Nat.mul_pos hL hP) hP hpD (by omega : L*P ≤ d)
  have hx : L*(q+P) < B^f :=
    (hsize.trans hf.le).trans_lt (Nat.lt_pow_self hB)
  have low : ∃ n : ℕ, ThreePhase q P m n ∧
      (n = m ∨ q < n) ∧ n < (C*E+1)*B^f ∧
      ThreeSigns B C L m d g n f g := by
    by_cases hm : m ≤ q
    · have hl := Nat.le_mul_of_pos_left (q+P) hL
      have hy := Nat.le_mul_of_pos_left (B^f) (show 0 < C*E+1 by omega)
      rw [Nat.mul_add L q P] at hD
      exact ⟨m,Or.inl rfl,Or.inl rfl,by omega,
        three_small_minimum hB hL hq hm hg (by omega) (by omega)⟩
    obtain ⟨n,hn,hnl,hnr,hs⟩ := three_joint_gap_transport
      (C := C) (E := E) (T := q) (f := f) hB hL hP (by omega : 0 < m)
      (by omega : (C+1)*(E+1) ≤ d) (by omega) hx hpow
    exact ⟨n,Or.inr ⟨by omega,hn.le,hnr.symm⟩,Or.inr hn,hnl,
      fun a b c hb hc hv => hs a b c g hb hc hv hg⟩
  obtain ⟨n,hmn,hn,hnl,hs⟩ := low
  refine ⟨n,f,g,hg,hbound,hmn,Or.inr ⟨by omega,by omega,hr⟩,heg,
    hn.imp_right (fun h => ⟨hf,h⟩),fun _ => ⟨hf,hnl⟩,?_⟩
  intro a b c hb hc hv
  exact (hu a b c hb hc hv).trans (hs a b c hb hc hv)

theorem three_phase_readings {B q P m d e n f g : ℕ}
    (hp : ThreeReadPeriod B q P)
    (hm : ThreePhase q P m n) (hd : ThreePhase q P d f)
    (he : ThreePhase q P e g) :
    (q : ℤ) ∣ Three.A B (m+d+e) - Three.A B (n+f+g) ∧
    (q : ℤ) ∣ Three.A B (m+d) - Three.A B (n+f) ∧
    (q : ℤ) ∣ Three.A B m - Three.A B n :=
  ⟨hp _ _ ((hm.add hd).add he),hp _ _ (hm.add hd),hp _ _ hm⟩

end
end FixedQuery.Astra
