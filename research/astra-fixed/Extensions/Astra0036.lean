import Extensions.Astra0035

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem three_shift_residue {D : ℕ} (hD : 0 < D) (t r : ℕ) :
    ∃ s : ℕ, s % D = r % D ∧ (s = 0 ↔ r = 0) ∧
      (r ≠ 0 → t < s) ∧ s ≤ t + D := by
  by_cases hz : r = 0
  · subst r
    exact ⟨0,rfl,Iff.rfl,fun h => False.elim (h rfl),Nat.zero_le _⟩
  by_cases ht : t < r % D
  · have hr := Nat.mod_lt r hD
    refine ⟨r % D,Nat.mod_mod _ _,?_,fun _ => ht,by omega⟩
    omega
  let q := (t - r % D) / D
  have he : (t - r % D) % D + D * q = t - r % D :=
    Nat.mod_add_div _ _
  have hm := Nat.mod_lt (t - r % D) hD
  have h₁ : t < r % D + D * (q+1) := by
    rw [Nat.mul_succ]
    omega
  have h₂ : r % D + D * (q+1) ≤ t + D := by
    rw [Nat.mul_succ]
    omega
  refine ⟨r % D + D * (q+1),?_,by omega,fun _ => h₁,h₂⟩
  rw [Nat.add_mul_mod_self_left,Nat.mod_mod]

theorem three_grid_lift {L P m w : ℕ} (hL : 0 < L) (hP : 0 < P)
    (he : w % (L * P) = (L * m) % (L * P)) :
    ∃ n : ℕ, L * n = w ∧ n % P = m % P := by
  have hr : (L * m) % (L * P) = L * (m % P) := by
    have h : L * m = L * (m % P) + L * P * (m / P) := by
      rw [Nat.mul_assoc,← Nat.mul_add,Nat.mod_add_div]
    rw [h,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt m hP) hL)
  refine ⟨m % P + P * (w / (L * P)),?_,?_⟩
  · rw [Nat.mul_add,← Nat.mul_assoc,← hr,← he,Nat.mod_add_div]
  · rw [Nat.add_mul_mod_self_left,Nat.mod_mod]

def ThreeGrid (L H X Y m n : ℕ) : Prop :=
  ∀ j ≤ L * H,
    (j * X ≤ L * m ↔ j * Y ≤ L * n) ∧
    (L * m ≤ j * X ↔ L * n ≤ j * Y)

theorem three_grid_transport {L P H T X Y m : ℕ}
    (hL : 0 < L) (hP : 0 < P) (hX : 0 < X) (hm : 0 < m)
    (hY : L * (T + P) < Y)
    (hmod : X % (L * P) = Y % (L * P)) :
    ∃ n : ℕ, T < n ∧ n < (H+1) * Y ∧ n % P = m % P ∧
      ThreeGrid L H X Y m n := by
  let k := min (L * m / X) (L * H)
  let r := L * m - k * X
  have hk : k ≤ L * H := min_le_right _ _
  have hkX : k * X ≤ L * m :=
    (Nat.mul_le_mul_right X (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  have hr : L * m = k * X + r := (Nat.add_sub_of_le hkX).symm
  obtain ⟨s,hsmod,hszero,hspos,hsle⟩ :=
    three_shift_residue (Nat.mul_pos hL hP) (L * T) r
  rw [Nat.mul_add] at hY
  have hsY : s < Y := hsle.trans_lt hY
  have hYpos : 0 < Y := by omega
  have hw : (k * Y + s) % (L * P) = (L * m) % (L * P) := by
    rw [hr,Nat.add_mod,Nat.add_mod (k * X),Nat.mul_mod k Y,
      Nat.mul_mod k X,hmod,hsmod]
  obtain ⟨n,hn,hnmod⟩ := three_grid_lift hL hP hw
  have htn : L * T < L * n := by
    rw [hn]
    by_cases hz : r = 0
    · have hkm : 0 < k := by
        apply Nat.pos_of_ne_zero
        intro hk0
        rw [hk0,Nat.zero_mul,hz,Nat.add_zero] at hr
        exact (Nat.ne_of_gt (Nat.mul_pos hL hm)) hr
      have hyk := Nat.le_mul_of_pos_left Y hkm
      omega
    · have ht := hspos hz
      omega
  have hnext : L * n < (k+1) * Y := by
    rw [hn,Nat.succ_mul]
    omega
  have hbound : L * n < L * ((H+1) * Y) := by
    rw [← Nat.mul_assoc]
    refine hnext.trans_le (Nat.mul_le_mul_right Y ?_)
    rw [Nat.mul_succ]
    omega
  refine ⟨n,?_,?_,hnmod,?_⟩
  · by_contra h
    exact (not_le_of_gt htn) (Nat.mul_le_mul_left L (le_of_not_gt h))
  · by_contra h
    exact (not_le_of_gt hbound) (Nat.mul_le_mul_left L (le_of_not_gt h))
  · intro j hj
    rcases lt_trichotomy j k with h | h | h
    · have hx := Nat.mul_lt_mul_of_pos_right h hX
      have hy := Nat.mul_lt_mul_of_pos_right h hYpos
      omega
    · subst j
      omega
    · have hdiv : L * m / X < j := by
        by_contra hh
        have hle : j ≤ k := le_min (le_of_not_gt hh) hj
        omega
      have hx : L * m < j * X := (Nat.div_lt_iff_lt_mul hX).mp hdiv
      have hy : L * n < j * Y :=
        hnext.trans_le (Nat.mul_le_mul_right Y h)
      omega

end
end FixedQuery.Astra
