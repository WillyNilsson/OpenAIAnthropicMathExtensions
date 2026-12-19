import Extensions.Astra0115

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem three_actual_window {B q K E D U T : ℕ} {l : List ThreeTest}
    (hB : 2 ≤ B) (hq : 0 < q)
    (hK : (threeLoad l).1 < 2^K) (hE : K+q+q*q ≤ E)
    (hU : (threeLoad l).1 * E ≤ U) (hD : K+q*q ≤ D)
    (hsmall : ((threeLoad l).1+1)*(U+q+T+q*q) < B^D)
    (hwide : (threeLoad l).1*(threeLoad l).1*(q*q) < B^D)
    (hex : ∃ m d e : ℕ, T ≤ m ∧ threeFits B q l m d e) :
    ∃ g ≤ E,
      (∃ n f : ℕ, f ≤ D+q*q*(q*q) ∧ T ≤ n ∧ threeFits B q l n f g) ∨
      (∃ m < q, T ≤ m ∧ ∃ i < q*q,
        threeFits B q l m (max D (threeGapFloor B m g l)+i) g) := by
  let C := (threeLoad l).1
  have hs := (Nat.mul_le_mul_left (C+1)
    (show U+q+q*q ≤ U+q+T+q*q by omega)).trans_lt hsmall
  obtain ⟨g,hg,hr⟩ :=
    (three_middle_window_or_pump hB hq hK hE hU hD hs hwide T).mp hex
  refine ⟨g,hg,?_⟩
  rcases hr with ⟨n,f,hf,hfit,hflag⟩ | hedge
  · refine Or.inl ?_
    rcases hflag with ht | ⟨hn,hd,hu⟩
    · exact ⟨n,f,hf,ht,hfit⟩
    obtain ⟨P,hP,hpq,hp⟩ := three_read_period B hq
    have hqq := Nat.le_mul_of_pos_left q hq
    have hqd : q ≤ D := by omega
    have hkd : K+P ≤ D := by omega
    have hcg := (Nat.mul_le_mul_right g (le_refl C)).trans
      ((Nat.mul_le_mul_left C hg).trans hU)
    have hold := (Nat.mul_le_mul (Nat.le_succ C)
      (show U+1 ≤ U+q+q*q by omega)).trans_lt
        (hs.trans_le (Nat.pow_le_pow_right (by omega : 0 < B) hd))
    have hs' := (Nat.mul_le_mul_left (C+1)
      (show U+q+T+P ≤ U+q+T+q*q by omega)).trans_lt hsmall
    have hw' := (Nat.mul_le_mul_left (C*C) hpq).trans_lt hwide
    obtain ⟨m,d,_,hmax,hm,_,_,_,hnew⟩ :=
      three_farey_move hB hq hP hp hK hcg hn hu
        (hkd.trans hd) (hqd.trans hd) hold hkd hqd
        (show U+q ≤ U+q+T by omega) hs' hw' hfit
    have hpp := Nat.mul_le_mul hpq hpq
    exact ⟨m,d,by omega,by omega,hnew⟩
  · exact Or.inr hedge

def threeActualHits (B q K W : ℕ) (l : List ThreeTest) (T : ℕ) :
    List (ℕ × ℕ × ℕ) :=
  let C := (threeLoad l).1
  let E := K+q+q*q
  let D := K+K+E+W
  let F := D+q*q*(q*q)
  let N := max (threeRay B C F E q) T
  let R := threeSamples B q N F E l ++ threeEdgeSamples B q D E l
  R.filter fun p =>
    decide (T ≤ p.1) &&
      (if p.2.1 ≤ F then threeCheck B q l p.1 p.2.1 p.2.2
       else threeEdgeCheck B q K l p.1 p.2.1 p.2.2)

theorem three_actual_hits {B q K W T : ℕ} (hB : 2 ≤ B) (hq : 0 < q)
    (l : List ThreeTest) (hK : (threeLoad l).1 < 2^K) (hT : T < 2^W) :
    let E := K+q+q*q
    let D := K+K+E+W
    let F := D+q*q*(q*q)
    let S := threeActualHits B q K W l T
    S.length ≤ (E+1)*(F+1)*(q+q*q) + (E+1)*(q*(q*q)) ∧
      (∀ n f g : ℕ, (n,f,g) ∈ S → T ≤ n ∧ threeFits B q l n f g) ∧
      ((∃ m d e : ℕ, T ≤ m ∧ threeFits B q l m d e) ↔
        ∃ n f g : ℕ, (n,f,g) ∈ S) := by
  intro E D F S
  let C := (threeLoad l).1
  let U := C*E
  let M := threeRay B C F E q
  let N := max M T
  let R := threeSamples B q N F E l ++ threeEdgeSamples B q D E l
  let keep (p : ℕ × ℕ × ℕ) :=
    decide (T ≤ p.1) &&
      (if p.2.1 ≤ F then threeCheck B q l p.1 p.2.1 p.2.2
       else threeEdgeCheck B q K l p.1 p.2.1 p.2.2)
  have hS : S = R.filter keep := rfl
  have hD : K+q*q ≤ D := by unfold D E; omega
  obtain ⟨hs₀,hw₀⟩ := three_compact_power hB hK
    (show q+q*q ≤ E by unfold E; omega)
  have hs : (C+1)*(U+q+T+q*q) < B^D := by
    have htB : T+1 ≤ B^W := hT.trans_le (Nat.pow_le_pow_left hB W)
    have ha : U+q+T+q*q ≤ (U+q+q*q)*B^W := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ htB)
      rw [Nat.mul_succ]
      have := Nat.le_mul_of_pos_left T (show 0 < U+q+q*q by omega)
      omega
    refine (Nat.mul_le_mul_left (C+1) ha).trans_lt ?_
    rw [← Nat.mul_assoc,show D = K+K+E+W by rfl,pow_add]
    exact Nat.mul_lt_mul_of_pos_right hs₀ (Nat.pow_pos (by omega))
  have hw := hw₀.trans_le (Nat.pow_le_pow_right (by omega : 0 < B)
    (show K+K+E ≤ D by unfold D; omega))
  have hit (n f g : ℕ) : (n,f,g) ∈ S ↔
      (n,f,g) ∈ R ∧ T ≤ n ∧ threeFits B q l n f g := by
    rw [hS,List.mem_filter]
    refine and_congr_right fun hr => ?_
    simp only [keep,Bool.and_eq_true,decide_eq_true_iff]
    apply and_congr_right'
    split
    · exact three_check_spec hB q l n f g
    · rename_i hf
      unfold R at hr
      rcases List.mem_append.mp hr with hreg | hedge
      · exact False.elim (hf ((three_samples_mem _ _ _ _ _ _ _ _ _).mp hreg).2.1)
      obtain ⟨_,hn,_⟩ := (three_edge_samples_mem _ _ _ _ _ _ _ _).mp hedge
      have hdf : D ≤ f := by unfold F at hf; omega
      apply three_edge_check hB hK
      exact (Nat.mul_le_mul (Nat.le_succ C)
        (show n+1 ≤ U+q+T+q*q by omega)).trans_lt
          (hs.trans_le (Nat.pow_le_pow_right (by omega : 0 < B) hdf))
  refine ⟨?_,fun n f g h => ((hit n f g).mp h).2,?_,?_⟩
  · have hlen : S.length ≤ R.length := by
      rw [hS]
      apply List.length_filter_le
    refine hlen.trans ?_
    unfold R
    rw [List.length_append]
    exact Nat.add_le_add (three_samples_length _ _ _ _ _ _)
      (three_edge_samples_length _ _ _ _ _)
  · intro hex
    obtain ⟨g,hg,hr⟩ := three_actual_window (E := E) (U := U)
      hB hq hK (le_refl _) (le_refl _) hD hs hw hex
    rcases hr with ⟨m,f,hf,ht,hfit⟩ | ⟨m,hm,ht,i,hi,hfit⟩
    · obtain ⟨P,hP,hpq,hp⟩ := three_read_period B hq
      have box : ∃ k ≤ N+q*q, T ≤ k ∧ threeFits B q l k f g := by
        by_cases hm : m ≤ N
        · exact ⟨m,by omega,ht,hfit⟩
        have hMN : M ≤ N := le_max_left _ _
        have hTN : T ≤ N := le_max_right _ _
        obtain ⟨k,hk,hkl,hkr⟩ :=
          three_ray_move (F := F) (E := E) (T := N)
            hB hP (@three_fits_stable B q P l hp) hf hg hfit
            (by omega : M < m) hMN
        exact ⟨k,by omega,by omega,hkr⟩
      obtain ⟨k,hk,htk,hkr⟩ := box
      obtain ⟨n,hn,hkn,_,hnew⟩ := three_fits_window hq
        (three_list_cap_spec hB (N+q*q) f g l) hk hkr
      exact ⟨n,f,g,(hit n f g).mpr ⟨List.mem_append.mpr (Or.inl
        ((three_samples_mem _ _ _ _ _ _ _ _ _).mpr ⟨hg,hf,hn⟩)),htk.trans hkn,hnew⟩⟩
    · refine ⟨m,_,g,(hit _ _ _).mpr ⟨?_,ht,hfit⟩⟩
      exact List.mem_append.mpr (Or.inr
        ((three_edge_samples_mem _ _ _ _ _ _ _ _).mpr ⟨hg,hm,i,hi,rfl⟩))
  · rintro ⟨n,f,g,h⟩
    exact ⟨n,f,g,((hit n f g).mp h).2⟩

end
end FixedQuery.Astra
