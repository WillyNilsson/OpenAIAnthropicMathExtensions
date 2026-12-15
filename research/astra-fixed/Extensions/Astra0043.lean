import Extensions.Astra0042

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def threeSlope (B d e : ℕ) (a b c : ℤ) : ℤ :=
  a * (B : ℤ)^(d+e) + b * (B : ℤ)^d + c

def threeIntercept (B d e : ℕ) (a b : ℤ) : ℤ :=
  a * ((d : ℤ) + e) * (B : ℤ)^(d+e) + b * (d : ℤ) * (B : ℤ)^d

theorem three_affine_factor (B m d e : ℕ) (a b c : ℤ) :
    Three.row B a b c (m+d+e) (m+d) m =
      (threeSlope B d e a b c * (m : ℤ) + threeIntercept B d e a b) *
        (B : ℤ)^m := by
  simp only [Three.row,Three.A,threeSlope,threeIntercept,Int.natCast_add,pow_add]
  ring

theorem three_affine_sign {B : ℕ} (hB : 2 ≤ B)
    (m d e : ℕ) (a b c : ℤ) (s : Three.Sign) :
    s.matchesValue (threeSlope B d e a b c * (m : ℤ) +
      threeIntercept B d e a b) ↔
    s.matchesValue (Three.row B a b c (m+d+e) (m+d) m) := by
  rw [three_affine_factor]
  let v := threeSlope B d e a b c * (m : ℤ) + threeIntercept B d e a b
  have hp : 0 < (B : ℤ)^m := pow_pos (by omega) _
  have h₁ := three_pos_factor (v := v) hp
  have h₂ := three_pos_factor (v := -v) hp
  rw [neg_mul] at h₂
  change s.matchesValue v ↔ s.matchesValue (v * (B : ℤ)^m)
  cases s <;> simp only [Three.Sign.matchesValue] <;> omega

def threeListCap (B M d e : ℕ) : List ThreeTest → ℕ
  | [] => M
  | .residue _ _ _ _ :: l => threeListCap B M d e l
  | .sign a b c s :: l =>
      min (threeAffineCap M (threeSlope B d e a b c)
        (threeIntercept B d e a b) s) (threeListCap B M d e l)

theorem three_list_cap_spec {B : ℕ} (hB : 2 ≤ B)
    (M d e : ℕ) (l : List ThreeTest) :
    ThreeCap M (threeListCap B M d e l) (threeSignFits B l d e) := by
  induction l with
  | nil =>
    refine ⟨le_rfl,fun m hm _ => ⟨hm,fun _ _ _ => ?_⟩⟩
    simp [threeSignFits]
  | cons t l ih =>
    cases t with
    | residue a b c r =>
      rw [threeListCap]
      apply ih.of_iff
      intro m
      simp [threeSignFits]
    | sign a b c s =>
      rw [threeListCap]
      apply ((three_affine_cap_spec M (threeSlope B d e a b c)
        (threeIntercept B d e a b) s).inter ih).of_iff
      intro m
      rw [three_affine_sign hB]
      constructor
      · rintro ⟨h,hl⟩ u v w z ht
        rcases List.mem_cons.mp ht with he | he
        · cases he
          exact h
        · exact hl u v w z he
      · intro h
        exact ⟨h a b c s (by simp),fun u v w z ht =>
          h u v w z (List.mem_cons.mpr (Or.inr ht))⟩

def threeSamples (B q M F E : ℕ) (l : List ThreeTest) :
    List (ℕ × ℕ × ℕ) :=
  (List.range (E+1)).flatMap fun e =>
    (List.range (F+1)).flatMap fun d =>
      (threeWindow q (threeListCap B (M+q*q) d e l)).map fun m => (m,d,e)

theorem three_samples_mem (B q M F E : ℕ) (l : List ThreeTest)
    (m d e : ℕ) :
    (m,d,e) ∈ threeSamples B q M F E l ↔
      e ≤ E ∧ d ≤ F ∧ m ∈ threeWindow q (threeListCap B (M+q*q) d e l) := by
  simp only [threeSamples,List.mem_flatMap,List.mem_map,List.mem_range,
    Nat.lt_succ_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨g,hg,f,hf,n,hn,rfl,rfl,rfl⟩
    exact ⟨hg,hf,hn⟩
  · rintro ⟨he,hd,hm⟩
    exact ⟨e,he,d,hd,m,hm,rfl,rfl,rfl⟩

theorem three_range_flat_length {α : Type} (n : ℕ) (f : ℕ → List α)
    (k : ℕ) (h : ∀ i, (f i).length ≤ k) :
    ((List.range n).flatMap f).length ≤ n*k := by
  have aux (l : List ℕ) : (l.flatMap f).length ≤ l.length*k := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,
        Nat.add_comm (l.length*k)]
      exact Nat.add_le_add (h i) ih
  simpa only [List.length_range] using aux (List.range n)

theorem three_samples_length (B q M F E : ℕ) (l : List ThreeTest) :
    (threeSamples B q M F E l).length ≤ (E+1)*(F+1)*(q+q*q) := by
  unfold threeSamples
  rw [Nat.mul_assoc (E+1)]
  apply three_range_flat_length
  intro e
  apply three_range_flat_length
  intro d
  rw [List.length_map]
  exact three_window_length _ _

theorem three_window_scan {B q : ℕ} (hB : 2 ≤ B) (hq : 0 < q)
    (l : List ThreeTest) (T : ℕ) :
    let C := (threeLoad l).1
    let L := (threeLoad l).2
    let E := 2*C + q + q*q
    let D := (C+1)*(E+1) + L*(q+q*q)
    let F := D + q*q*(L*(q*q))
    let M := threeRay B C F E q
    (∃ m d e : ℕ, T < m ∧ threeFits B q l m d e) ↔
    ∃ n f g : ℕ, (n,f,g) ∈ threeSamples B q M F E l ∧
      threeFits B q l n f g ∧
      (T < n ∨ M < n ∨ (D < f ∧ q < n)) := by
  intro C L E D F M
  have scan : (∃ m d e : ℕ, T < m ∧ threeFits B q l m d e) ↔
      ∃ n ≤ M+q*q, ∃ f ≤ F, ∃ g ≤ E, threeFits B q l n f g ∧
        (T < n ∨ M < n ∨ (D < f ∧ q < n)) :=
    three_test_scan hB hq l T
  refine scan.trans ?_
  constructor
  · rintro ⟨m,hm,f,hf,g,hg,hfit,hflag⟩
    have hc := three_list_cap_spec hB (M+q*q) f g l
    obtain ⟨n,hn,hmn,_,hnew⟩ := three_fits_window hq hc hm hfit
    refine ⟨n,f,g,(three_samples_mem _ _ _ _ _ _ _ _ _).mpr
      ⟨hg,hf,hn⟩,hnew,?_⟩
    rcases hflag with ht | ht | ⟨hd,ht⟩
    · exact Or.inl (ht.trans_le hmn)
    · exact Or.inr (Or.inl (ht.trans_le hmn))
    · exact Or.inr (Or.inr ⟨hd,ht.trans_le hmn⟩)
  · rintro ⟨n,f,g,hs,hfit,hflag⟩
    obtain ⟨hg,hf,hn⟩ := (three_samples_mem _ _ _ _ _ _ _ _ _).mp hs
    have hc := three_list_cap_spec hB (M+q*q) f g l
    have hl := ((three_window_mem _ _ _).mp hn).1
    exact ⟨n,hl.trans hc.1,f,hf,g,hg,hfit,hflag⟩

end
end FixedQuery.Astra
