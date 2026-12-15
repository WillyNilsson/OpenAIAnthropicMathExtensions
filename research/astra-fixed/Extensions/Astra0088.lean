import Extensions.Astra0087

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def EchoShortFactor (b D : ℕ) (z : ℤ) : Prop :=
  ∃ (i : ℕ) (d : ℤ), d.natAbs ≤ D ∧ z = d*(b^i : ℕ)

theorem EchoSums.relativePeel {b X H k S R : ℕ} {z : ℤ}
    (h : EchoSums k (EchoPower b X H) z)
    (hb : 2 ≤ b) (hr : 0 < R) (size : z.natAbs ≤ S) :
    EchoShortFactor b (4*(H+1)*R) z ∨
    ∃ (l : ℕ) (w : ℤ), l+1 = k ∧ EchoSums l (EchoPower b X H) w ∧
      4*((z-w).natAbs*R) ≤ S := by
  cases k with
  | zero =>
    obtain ⟨l,hl,_,rfl⟩ := h
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact Or.inl ⟨0,0,by simp,by simp⟩
  | succ k =>
    let D := 4*(H+1)*R
    have hd : 0 < D := Nat.mul_pos (by omega) hr
    rcases h.raiseOrPeel (S/D+1) with high | ⟨d,i,w,cap,_,hi,hw,eq⟩
    · obtain ⟨i,d,_,eq,le⟩ := high.factor hb
      refine Or.inl ⟨i,d,?_,eq⟩
      have big : S < (S/D+1)*D :=
        (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
      change d.natAbs ≤ D
      by_contra bad
      have up := Nat.mul_le_mul_right (S/D+1) (by omega : D ≤ d.natAbs)
      rw [Nat.mul_comm D] at up
      omega
    · refine Or.inr ⟨k,w,rfl,hw,?_⟩
      rw [eq,add_sub_cancel_right,Int.natAbs_mul]
      have small : b^i ≤ S/D := by omega
      have term : d.natAbs*((b^i : ℕ) : ℤ).natAbs ≤ (H+1)*(S/D) :=
        Nat.mul_le_mul (by omega) small
      calc
        _ ≤ 4*(((H+1)*(S/D))*R) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ term)
        _ = S/D*D := by unfold D; ac_rfl
        _ ≤ S := Nat.div_mul_le_self S D

theorem echoPeelNear (x y w : ℤ) :
    max x.natAbs y.natAbs ≤ max w.natAbs y.natAbs+(x-w).natAbs ∧
    max w.natAbs y.natAbs ≤ max x.natAbs y.natAbs+(x-w).natAbs ∧
    (w+y).natAbs ≤ (x+y).natAbs+(x-w).natAbs := by
  have h := Int.natAbs_add_le w (x-w)
  rw [show w+(x-w) = x by omega] at h
  have g := Int.natAbs_add_le x (-(x-w))
  rw [show x + -(x-w) = w by omega,Int.natAbs_neg] at g
  have t := Int.natAbs_add_le (x+y) (-(x-w))
  rw [show x+y + -(x-w) = w+y by omega,Int.natAbs_neg] at t
  exact ⟨by omega,by omega,t⟩

theorem echoPeelRecover {L : ℕ → ℕ} {a s m S W U V e : ℕ}
    (hl : EchoLoss L) (ha : 2 ≤ a) (late : s+1 ≤ m)
    (bin : EchoBin a m S)
    (err : 4*(e*a^(L (m+1))) ≤ S)
    (near : S ≤ W+e ∧ W ≤ S+e ∧ V ≤ U+e)
    (prev : ∀ n ≥ s, EchoBin a n W → W ≤ V*a^(L n)) :
    S ≤ U*a^(L (m+1)+1) := by
  have pos : 0 < S := (Nat.pow_pos (by omega : 0 < a)).trans_le bin.1
  have rp : 1 ≤ a^(L (m+1)) := Nat.pow_pos (by omega)
  have ep : e ≤ e*a^(L (m+1)) := by
    simpa using Nat.mul_le_mul_left e rp
  obtain ⟨n,dst⟩ := echoBin_exists ha (show 0 < W by omega)
  have left : m ≤ n+1 := bin.close dst ha (by
    have := Nat.mul_le_mul_right W ha
    omega)
  have right : n ≤ m+1 := dst.close bin ha (by
    have := Nat.mul_le_mul_right S ha
    omega)
  have up : W ≤ (U+e)*a^(L (m+1)) :=
    (prev n (by omega) dst).trans
      (Nat.mul_le_mul near.2.2 (Nat.pow_le_pow_right (by omega) (hl.mono right)))
  rw [Nat.add_mul] at up
  rw [pow_succ,← Nat.mul_assoc]
  have := Nat.mul_le_mul_left (U*a^(L (m+1))) ha
  omega

def EchoSlotLoss (L : ℕ → ℕ) (a b H k s : ℕ) : Prop :=
  ∀ X i j, i+j ≤ k → ∀ u v,
    EchoSums i (EchoPower a X H) u →
    EchoSums j (EchoPower b X H) v →
    ∀ m ≥ s, EchoBin a m (max u.natAbs v.natAbs) →
      max u.natAbs v.natAbs ≤ (u+v).natAbs*a^(L m)

def EchoFactorLoss (D F : ℕ → ℕ) (a b s : ℕ) : Prop :=
  ∀ m ≥ s, ∀ u v, EchoShortFactor a (D m) u →
    EchoShortFactor b (D m) v →
    EchoBin a m (max u.natAbs v.natAbs) →
    max u.natAbs v.natAbs ≤ (u+v).natAbs*a^(F m)

theorem EchoSlotLoss.step {L F : ℕ → ℕ} {a b H k s t : ℕ}
    (old : EchoSlotLoss L a b H k s)
    (hl : EchoLoss L) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (fact : EchoFactorLoss (fun m => 4*(H+1)*a^(L (m+1))) F a b t) :
    EchoSlotLoss (fun m => max (L (m+1)+1) (F m)) a b H (k+1) (max (s+1) t) := by
  intro X i j budget u v hu hv m late bin
  have rp : 0 < a^(L (m+1)) := Nat.pow_pos (by omega)
  have recover (l r : ℕ) (w z : ℤ) (e : ℕ) (small : l+r ≤ k)
      (hw : EchoSums l (EchoPower a X H) w)
      (hz : EchoSums r (EchoPower b X H) z)
      (err : 4*(e*a^(L (m+1))) ≤ max u.natAbs v.natAbs)
      (near : max u.natAbs v.natAbs ≤ max w.natAbs z.natAbs+e ∧
        max w.natAbs z.natAbs ≤ max u.natAbs v.natAbs+e ∧
        (w+z).natAbs ≤ (u+v).natAbs+e) :
      max u.natAbs v.natAbs ≤ (u+v).natAbs*a^(max (L (m+1)+1) (F m)) := by
    apply (echoPeelRecover hl ha (by omega : s+1 ≤ m) bin err near
      (old X l r small w z hw hz)).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  rcases hu.relativePeel ha rp (le_max_left u.natAbs v.natAbs) with
    fu | ⟨l,w,eq,hw,err⟩
  · rcases hv.relativePeel hb rp (le_max_right u.natAbs v.natAbs) with
      fv | ⟨r,z,eq,hz,err⟩
    · apply (fact m (by omega) u v fu fv bin).trans
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    · apply recover i r u z (v-z).natAbs (by omega) hu hz err
      simpa only [max_comm v.natAbs u.natAbs,max_comm z.natAbs u.natAbs,
        add_comm z u,add_comm v u] using echoPeelNear v u z
  · exact recover l j w v (u-w).natAbs (by omega) hw hv err (echoPeelNear u v w)

end
end FixedQuery.Astra
