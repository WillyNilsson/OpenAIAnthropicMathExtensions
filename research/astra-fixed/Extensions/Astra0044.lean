import Extensions.Astra0043

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def ThreeExact (R : ℕ → Prop) (M v : ℕ) : Prop :=
  (v = 0 ↔ ¬ ∃ n, R n) ∧
  (M+1 < v ↔ ∀ T : ℕ, ∃ n, T ≤ n ∧ R n) ∧
  ∀ n : ℕ, (v = n+1 ∧ n ≤ M) ↔ (R n ∧ ∀ k, R k → k ≤ n)

theorem three_exact_of_queries {R : ℕ → Prop} {M v : ℕ}
    (h : ∀ T : ℕ, (∃ n, T ≤ n ∧ R n) ↔ min T (M+1) < v) :
    ThreeExact R M v := by
  refine ⟨?_,?_,?_⟩
  · constructor
    · rintro hv ⟨n,hn⟩
      have ht := (h 0).mp ⟨n,Nat.zero_le _,hn⟩
      omega
    · intro he
      by_contra hv
      obtain ⟨n,_,hn⟩ := (h 0).mpr (by omega)
      exact he ⟨n,hn⟩
  · constructor
    · intro hv T
      exact (h T).mpr (by omega)
    · intro hu
      have ht := (h (M+1)).mp (hu (M+1))
      omega
  · intro n
    constructor
    · rintro ⟨hv,hn⟩
      have upper (k : ℕ) (hk : R k) : k ≤ n := by
        have ht := (h k).mp ⟨k,le_rfl,hk⟩
        omega
      obtain ⟨k,hk,hr⟩ := (h n).mpr (by omega)
      have he : k = n := Nat.le_antisymm (upper k hr) hk
      exact ⟨he ▸ hr,upper⟩
    · rintro ⟨hr,hu⟩
      have hl := (h n).mp ⟨n,le_rfl,hr⟩
      have hh : ¬ min (n+1) (M+1) < v := by
        intro ht
        obtain ⟨k,hk,hkr⟩ := (h (n+1)).mpr ht
        have := hu k hkr
        omega
      omega

def threeRank (q M D n f : ℕ) : ℕ :=
  if M < n ∨ (D < f ∧ q < n) then M+2 else n+1

theorem three_rank_iff (q M D n f T : ℕ) :
    min T (M+1) < threeRank q M D n f ↔
      T ≤ n ∨ M < n ∨ (D < f ∧ q < n) := by
  unfold threeRank
  split <;> omega

def threePeak (q M D : ℕ) (test : ℕ → ℕ → ℕ → Bool) :
    List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (n,f,g) :: l =>
      max (if test n f g then threeRank q M D n f else 0)
        (threePeak q M D test l)

theorem three_peak_lt (q M D : ℕ) (test : ℕ → ℕ → ℕ → Bool)
    (l : List (ℕ × ℕ × ℕ)) (T : ℕ) :
    T < threePeak q M D test l ↔
      ∃ n f g : ℕ, (n,f,g) ∈ l ∧ test n f g = true ∧
        T < threeRank q M D n f := by
  induction l with
  | nil => simp [threePeak]
  | cons p l ih =>
    obtain ⟨n,f,g⟩ := p
    have ht : T < (if test n f g then threeRank q M D n f else 0) ↔
        test n f g = true ∧ T < threeRank q M D n f := by
      cases test n f g <;> simp
    rw [threePeak,lt_max_iff,ht,ih]
    constructor
    · rintro (⟨ha,hb⟩ | ⟨i,j,k,hm,ha,hb⟩)
      · exact ⟨n,f,g,List.mem_cons_self,ha,hb⟩
      · exact ⟨i,j,k,List.mem_cons.mpr (Or.inr hm),ha,hb⟩
    · rintro ⟨i,j,k,hm,ha,hb⟩
      rcases List.mem_cons.mp hm with he | he
      · cases he
        exact Or.inl ⟨ha,hb⟩
      · exact Or.inr ⟨i,j,k,he,ha,hb⟩

theorem three_zero_sample {B q d e : ℕ} {l : List ThreeTest}
    (hB : 2 ≤ B) (hq : 0 < q) (h : threeFits B q l 0 d e) (M : ℕ) :
    let C := (threeLoad l).1
    let L := (threeLoad l).2
    let E := 2*C + q + q*q
    let D := (C+1)*(E+1) + L*(q+q*q)
    let F := D + q*q*(L*(q*q))
    ∃ f g : ℕ, (0,f,g) ∈ threeSamples B q M F E l ∧
      threeFits B q l 0 f g := by
  intro C L E D F
  obtain ⟨P,hp,hb,hper⟩ := three_read_period B hq
  have hd := Nat.mul_le_mul_left L (Nat.add_le_add_left hb q)
  have hf := Nat.mul_le_mul hb (Nat.mul_le_mul_left L hb)
  obtain ⟨n,f,g,hg,hf',hm,hd',he,_,_,hs⟩ :=
    three_compress_gaps (C := C) (L := L) (E := E) (D := D)
      hB (three_load_spec l).1 hq hp (by omega) (by omega) 0 d e
  have hr := three_fits_stable l hper h hm hd' he hs
  have hn : n = 0 := by
    rcases hm with hm | hm
    · exact hm.symm
    · omega
  subst n
  refine ⟨f,g,(three_samples_mem _ _ _ _ _ _ _ _ _).mpr
    ⟨hg,by omega,?_⟩,hr⟩
  exact (three_window_mem _ _ _).mpr ⟨Nat.zero_le _,Or.inl hq⟩

theorem three_window_peak {B q : ℕ} (hB : 2 ≤ B) (hq : 0 < q)
    (l : List ThreeTest) (test : ℕ → ℕ → ℕ → Bool)
    (htest : ∀ n f g, test n f g = true ↔ threeFits B q l n f g) :
    let C := (threeLoad l).1
    let L := (threeLoad l).2
    let E := 2*C + q + q*q
    let D := (C+1)*(E+1) + L*(q+q*q)
    let F := D + q*q*(L*(q*q))
    let M := threeRay B C F E q
    ThreeExact (fun m => ∃ d e, threeFits B q l m d e) M
      (threePeak q M D test (threeSamples B q M F E l)) := by
  intro C L E D F M
  have scan (T : ℕ) :
      (∃ m d e : ℕ, T < m ∧ threeFits B q l m d e) ↔
      ∃ n f g : ℕ, (n,f,g) ∈ threeSamples B q M F E l ∧
        threeFits B q l n f g ∧
        (T < n ∨ M < n ∨ (D < f ∧ q < n)) :=
    three_window_scan hB hq l T
  apply three_exact_of_queries
  intro T
  rw [three_peak_lt]
  simp only [htest,three_rank_iff]
  cases T with
  | zero =>
    constructor
    · rintro ⟨m,_,d,e,h⟩
      cases m with
      | zero =>
        obtain ⟨f,g,hs,hr⟩ := three_zero_sample hB hq h M
        exact ⟨0,f,g,hs,hr,Or.inl le_rfl⟩
      | succ m =>
        obtain ⟨n,f,g,hs,hr,_⟩ := (scan 0).mp ⟨m+1,d,e,by omega,h⟩
        exact ⟨n,f,g,hs,hr,Or.inl (Nat.zero_le _)⟩
    · rintro ⟨n,f,g,_,hr,_⟩
      exact ⟨n,Nat.zero_le _,f,g,hr⟩
  | succ T =>
    constructor
    · rintro ⟨m,hm,d,e,h⟩
      exact (scan T).mp ⟨m,d,e,hm,h⟩
    · intro h
      obtain ⟨m,d,e,hm,hr⟩ := (scan T).mpr h
      exact ⟨m,hm,d,e,hr⟩

end
end FixedQuery.Astra
