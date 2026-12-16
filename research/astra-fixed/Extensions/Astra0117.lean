import Extensions.Astra0116

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def threeIndexBits (J K F : ℕ) : ℕ := K + F + J*F + 3

theorem three_ray_binary {B C T q E F J K W : ℕ}
    (hB : B ≤ 2^J) (hC : C < 2^K) (hT : T < 2^W)
    (hW : W ≤ F) (hq : q ≤ F) (hqq : q*q ≤ F) (hE : E ≤ F) :
    max (threeRay B C F E q) T + q + q*q + F + E <
      2^(threeIndexBits J K F) := by
  let A := 2^(K+F+J*F)
  have hF : F < 2^F := Nat.lt_pow_self (by omega)
  have hFA : F < A :=
    hF.trans_le (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
  have hTA : T < A :=
    hT.trans_le (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
  have hCF : C*F < 2^(K+F) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hC hF
  have hCA : C*F < A :=
    hCF.trans_le (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
  have hCE : C*E ≤ C*F := Nat.mul_le_mul_left C hE
  have hpow : B^F ≤ 2^(J*F) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hB F
  have hprod : C*E*B^F ≤ A := by
    unfold A
    rw [pow_add (2 : ℕ) (K+F)]
    exact Nat.mul_le_mul (hCE.trans hCF.le) hpow
  have hbits : 2^(threeIndexBits J K F) = A*8 :=
    pow_add (2 : ℕ) (K+F+J*F) 3
  rw [hbits,threeRay,Nat.mul_add C F E]
  omega

def threeRawScan (B q K W : ℕ) (l : List ThreeTest) (T : ℕ) :
    List (ℕ × ℕ × ℕ) :=
  let E := K+q+q*q
  let D := K+K+E+W
  let F := D+q*q*(q*q)
  let N := max (threeRay B (threeLoad l).1 F E q) T
  threeSamples B q N F E l ++ threeEdgeSamples B q D E l

theorem three_raw_scan_length (B q K W : ℕ) (l : List ThreeTest) (T : ℕ) :
    let E := K+q+q*q
    let D := K+K+E+W
    let F := D+q*q*(q*q)
    (threeRawScan B q K W l T).length ≤
      (E+1)*(F+1)*(q+q*q) + (E+1)*(q*(q*q)) := by
  intro E D F
  let N := max (threeRay B (threeLoad l).1 F E q) T
  change (threeSamples B q N F E l ++ threeEdgeSamples B q D E l).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add (three_samples_length _ _ _ _ _ _)
    (three_edge_samples_length _ _ _ _ _)

theorem three_raw_index_budget {B q K W J T m d e : ℕ}
    {l : List ThreeTest} (hB : 2 ≤ B) (hJ : B ≤ 2^J)
    (hK : (threeLoad l).1 < 2^K) (hT : T < 2^W)
    (hs : (m,d,e) ∈ threeRawScan B q K W l T) :
    let E := K+q+q*q
    let D := K+K+E+W
    let F := D+q*q*(q*q)
    let M := threeRay B (threeLoad l).1 F E q
    let H := threeIndexBits J K F
    e ≤ E ∧ m + min d F + e < 2^H ∧
      (m+d+e < 2^H ∨
        (m < q ∧ F < d ∧ M+F < threeGapFloor B m e l)) := by
  intro E D F M H
  let N := max M T
  have hEF : E ≤ F := by unfold F D; omega
  have hWF : W ≤ F := by unfold F D; omega
  have hqF : q ≤ F := by unfold E at hEF; omega
  have hqqF : q*q ≤ F := by unfold E at hEF; omega
  have hDF : D ≤ F := by unfold F; omega
  have hsize : N+q+q*q+F+E < 2^H :=
    three_ray_binary hJ hK hT hWF hqF hqqF hEF
  change (m,d,e) ∈ threeSamples B q N F E l ++ threeEdgeSamples B q D E l at hs
  rcases List.mem_append.mp hs with hr | he
  · obtain ⟨he,hf,hm⟩ := (three_samples_mem _ _ _ _ _ _ _ _ _).mp hr
    have hcap := (three_list_cap_spec hB (N+q*q) d e l).1
    have hmn := ((three_window_mem _ _ _).mp hm).1.trans hcap
    exact ⟨he,by omega,Or.inl (by omega)⟩
  · obtain ⟨hg,hm,i,hi,hd⟩ := (three_edge_samples_mem _ _ _ _ _ _ _ _).mp he
    have hMN : M ≤ N := le_max_left _ _
    refine ⟨hg,by omega,?_⟩
    by_cases h : m+d+e < 2^H
    · exact Or.inl h
    · exact Or.inr ⟨hm,by omega,by omega⟩

theorem three_scan_sum_le {α : Type} (l : List α) (f : α → ℕ)
    (k : ℕ) (h : ∀ x ∈ l, f x ≤ k) :
    (l.map f).sum ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have hl := ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem three_batch_depth (B q H r : ℕ) (s : List (ℕ × ℕ × ℕ))
    (probe : ℕ × ℕ × ℕ → List ℕ)
    (hsize : ∀ p ∈ s, p.1+p.2.1+p.2.2 < 2^H)
    (hcount : ∀ p ∈ s, (probe p).length ≤ r)
    (hindex : ∀ p ∈ s, ∀ i ∈ probe p, i ≤ p.1+p.2.1+p.2.2) :
    (s.map fun p => ((probe p).map fun i => (threePowTrace B q i).2).sum).sum
      ≤ s.length*(r*H) := by
  apply three_scan_sum_le
  intro p hp
  refine le_trans ?_ (Nat.mul_le_mul_right H (hcount p hp))
  apply three_scan_sum_le
  intro i hi
  exact (three_pow_trace B q i).2 H
    ((hindex p hp i hi).trans_lt (hsize p hp))

theorem three_raw_depth_budget {B q K W J T : ℕ} {l : List ThreeTest}
    (hB : 2 ≤ B) (hJ : B ≤ 2^J)
    (hK : (threeLoad l).1 < 2^K) (hT : T < 2^W) :
    let E := K+q+q*q
    let D := K+K+E+W
    let F := D+q*q*(q*q)
    let M := threeRay B (threeLoad l).1 F E q
    let H := threeIndexBits J K F
    let R := threeRawScan B q K W l T
    (∀ m < q, ∀ e ≤ E, threeGapFloor B m e l ≤ M+F) →
    ∀ (r : ℕ) (probe : ℕ × ℕ × ℕ → List ℕ),
      (∀ p ∈ R, (probe p).length ≤ r) →
      (∀ p ∈ R, ∀ i ∈ probe p, i ≤ p.1+p.2.1+p.2.2) →
      (R.map fun p => ((probe p).map fun i => (threePowTrace B q i).2).sum).sum
        ≤ ((E+1)*(F+1)*(q+q*q) + (E+1)*(q*(q*q)))*(r*H) := by
  intro E D F M H R hfloor r probe hc hi
  have hsize : ∀ p ∈ R, p.1+p.2.1+p.2.2 < 2^H := by
    rintro ⟨m,d,e⟩ hp
    obtain ⟨he,_,h⟩ := three_raw_index_budget hB hJ hK hT hp
    rcases h with h | ⟨hm,_,hbad⟩
    · exact h
    · exact False.elim (not_lt_of_ge (hfloor m hm e he) hbad)
  exact (three_batch_depth B q H r R probe hsize hc hi).trans
    (Nat.mul_le_mul_right _ (three_raw_scan_length B q K W l T))

end
end FixedQuery.Astra
