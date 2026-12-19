import Extensions.Astra0051

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def threeEdgeSamples (B q D E : ℕ) (l : List ThreeTest) :
    List (ℕ × ℕ × ℕ) :=
  (List.range (E+1)).flatMap fun e =>
    (List.range q).flatMap fun m =>
      (List.range (q*q)).map fun i =>
        (m,max D (threeGapFloor B m e l)+i,e)

theorem three_edge_samples_mem (B q D E : ℕ) (l : List ThreeTest)
    (m d e : ℕ) :
    (m,d,e) ∈ threeEdgeSamples B q D E l ↔
      e ≤ E ∧ m < q ∧ ∃ i < q*q,
        max D (threeGapFloor B m e l)+i = d := by
  simp only [threeEdgeSamples,List.mem_flatMap,List.mem_map,List.mem_range,
    Nat.lt_succ_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨g,hg,n,hn,i,hi,rfl,he,rfl⟩
    exact ⟨hg,hn,i,hi,he⟩
  · rintro ⟨he,hm,i,hi,hd⟩
    exact ⟨e,he,m,hm,i,hi,rfl,hd,rfl⟩

theorem three_edge_samples_length (B q D E : ℕ) (l : List ThreeTest) :
    (threeEdgeSamples B q D E l).length ≤ (E+1)*(q*(q*q)) := by
  unfold threeEdgeSamples
  apply three_range_flat_length
  intro e
  apply three_range_flat_length
  intro m
  rw [List.length_map,List.length_range]

theorem three_compact_power {B C K E q : ℕ}
    (hB : 2 ≤ B) (hK : C < 2^K) (hE : q+q*q ≤ E) :
    (C+1)*(C*E+q+q*q) < B^(K+K+E) ∧
      C*C*(q*q) < B^(K+K+E) := by
  have hk : C+1 ≤ 2^K := hK
  have he : E < 2^E := Nat.lt_pow_self (by omega)
  have hlim : (C+1)*(C+1)*E < B^(K+K+E) := by
    calc
      _ ≤ 2^K * 2^K * E :=
        Nat.mul_le_mul_right E (Nat.mul_le_mul hk hk)
      _ < 2^K * 2^K * 2^E :=
        Nat.mul_lt_mul_of_pos_left he (by positivity)
      _ = 2^(K+K+E) := by rw [pow_add,pow_add]
      _ ≤ _ := Nat.pow_le_pow_left hB _
  constructor
  · refine lt_of_le_of_lt ?_ hlim
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.succ_mul]
    omega
  · exact (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.le_succ C) (Nat.le_succ C))
      (show q*q ≤ E by omega)).trans_lt hlim

theorem three_compact_scan {B q K : ℕ} (hB : 2 ≤ B) (hq : 0 < q)
    (l : List ThreeTest) (hK : (threeLoad l).1 < 2^K) (T : ℕ) :
    let C := (threeLoad l).1
    let E := K+q+q*q
    let U := C*E
    let D := K+K+E
    let F := D+q*q*(q*q)
    let M := threeRay B C F E q
    let S := threeSamples B q M F E l ++ threeEdgeSamples B q D E l
    S.length ≤ (E+1)*(F+1)*(q+q*q) + (E+1)*(q*(q*q)) ∧
    ((∃ m d e : ℕ, T ≤ m ∧ threeFits B q l m d e) ↔
      ∃ n f g : ℕ, (n,f,g) ∈ S ∧ threeFits B q l n f g ∧
        (T ≤ n ∨ M < n ∨ (q ≤ n ∧ D ≤ f ∧ U < n+f))) := by
  intro C E U D F M S
  constructor
  · unfold S
    rw [List.length_append]
    exact Nat.add_le_add (three_samples_length _ _ _ _ _ _)
      (three_edge_samples_length _ _ _ _ _)
  have hE : q+q*q ≤ E := by unfold E; omega
  have hD : K+q*q ≤ D := by unfold D; omega
  obtain ⟨hs,hw⟩ := three_compact_power hB hK hE
  have scan := three_middle_window_or_pump (E := E) (D := D) (U := U)
    hB hq hK (le_refl _) (le_refl _) hD hs hw T
  obtain ⟨P,hP,hpq,hp⟩ := three_read_period B hq
  have hqM : q ≤ M := by unfold M threeRay; omega
  refine scan.trans ?_
  constructor
  · rintro ⟨g,hg,hr⟩
    rcases hr with ⟨m,f,hf,hfit,hflag⟩ | ⟨m,hm,ht,i,hi,hfit⟩
    · have hbox : ∃ k ≤ M+q*q, threeFits B q l k f g ∧
          (m ≤ k ∨ M < k) := by
        by_cases hm : m ≤ M
        · exact ⟨m,by omega,hfit,Or.inl le_rfl⟩
        obtain ⟨k,hk,hkl,hkr⟩ :=
          three_ray_move (F := F) (E := E) (T := M)
            hB hP (@three_fits_stable B q P l hp) hf hg hfit
            (by omega : M < m) (le_refl _)
        exact ⟨k,by omega,hkr,Or.inr hk⟩
      obtain ⟨k,hk,hkr,hmove⟩ := hbox
      obtain ⟨n,hn,hkn,_,hnew⟩ := three_fits_window hq
        (three_list_cap_spec hB (M+q*q) f g l) hk hkr
      refine ⟨n,f,g,List.mem_append.mpr (Or.inl
        ((three_samples_mem _ _ _ _ _ _ _ _ _).mpr ⟨hg,hf,hn⟩)),hnew,?_⟩
      rcases hmove with hmk | hmk
      · rcases hflag with ht | ⟨hm,hd,hu⟩
        · exact Or.inl (ht.trans (hmk.trans hkn))
        · exact Or.inr (Or.inr ⟨hm.trans (hmk.trans hkn),hd,by omega⟩)
      · exact Or.inr (Or.inl (hmk.trans_le hkn))
    · exact ⟨m,_,g,List.mem_append.mpr (Or.inr
        ((three_edge_samples_mem _ _ _ _ _ _ _ _).mpr
          ⟨hg,hm,i,hi,rfl⟩)),hfit,Or.inl ht⟩
  · rintro ⟨n,f,g,hmem,hfit,hflag⟩
    rcases List.mem_append.mp hmem with hreg | hedge
    · obtain ⟨hg,hf,_⟩ := (three_samples_mem _ _ _ _ _ _ _ _ _).mp hreg
      refine ⟨g,hg,Or.inl ?_⟩
      rcases hflag with ht | hm | hu
      · exact ⟨n,f,hf,hfit,Or.inl ht⟩
      · obtain ⟨k,hk,_,hkr⟩ :=
          three_ray_move (F := F) (E := E) (T := M+T)
            hB hP (@three_fits_stable B q P l hp) hf hg hfit hm
            (by omega : M ≤ M+T)
        exact ⟨k,f,hf,hkr,Or.inl (by omega)⟩
      · exact ⟨n,f,hf,hfit,Or.inr hu⟩
    · obtain ⟨hg,hn,i,hi,he⟩ :=
        (three_edge_samples_mem _ _ _ _ _ _ _ _).mp hedge
      have ht : T ≤ n := by omega
      exact ⟨g,hg,Or.inr ⟨n,hn,ht,i,hi,by rw [he]; exact hfit⟩⟩

end
end FixedQuery.Astra
