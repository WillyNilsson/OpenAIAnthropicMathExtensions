import Extensions.Astra0086

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem echoList_without {l : List ℤ} {x : ℤ} (hx : x ∈ l) :
    ∃ s : List ℤ, s.length < l.length ∧
      (∀ y ∈ s, y ∈ l) ∧ l.sum = x+s.sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨l,by simp,fun y hy => List.mem_cons_of_mem _ hy,List.sum_cons⟩
    · obtain ⟨s,hs,sub,eq⟩ := ih hx
      refine ⟨a::s,by simpa using hs,?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · exact List.mem_cons_of_mem _ (sub y hy)
      · rw [List.sum_cons,eq,List.sum_cons,add_left_comm]

variable {b X H k : ℕ} {z : ℤ}

theorem EchoSums.factor (h : EchoSums k (EchoPower b X H) z)
    (hb : 2 ≤ b) :
    ∃ (i : ℕ) (d : ℤ), X ≤ b^i ∧ z = d*(b^i : ℕ) ∧
      d.natAbs*X ≤ z.natAbs := by
  have ex : ∃ j : ℕ, X ≤ b^j :=
    ⟨X,(Nat.le_succ X).trans ((echoTwoPow X).trans (Nat.pow_le_pow_left hb X))⟩
  let i := Nat.find ex
  have hi : X ≤ b^i := Nat.find_spec ex
  have fact (l : List ℤ) (ok : ∀ x ∈ l, EchoPower b X H x) :
      ∃ d : ℤ, l.sum = d*(b^i : ℕ) := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons x l ih =>
      obtain ⟨c,j,_,hj,eq⟩ := ok x (by simp)
      obtain ⟨d,hd⟩ := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
      have le : i ≤ j := Nat.find_min' ex hj
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le le
      refine ⟨c*(b^r : ℕ)+d,?_⟩
      rw [List.sum_cons,eq,hd,hr,pow_add,Nat.cast_mul,add_mul]
      ac_rfl
  obtain ⟨l,_,ok,rfl⟩ := h
  obtain ⟨d,hd⟩ := fact l ok
  refine ⟨i,d,hi,hd,?_⟩
  rw [hd,Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ hi

theorem EchoSums.raiseOrPeel (h : EchoSums (k+1) (EchoPower b X H) z)
    (Y : ℕ) :
    EchoSums (k+1) (EchoPower b Y H) z ∨
    ∃ (d : ℤ) (i : ℕ) (w : ℤ), d.natAbs ≤ H ∧ X ≤ b^i ∧ b^i < Y ∧
      EchoSums k (EchoPower b X H) w ∧ z = d*(b^i : ℕ)+w := by
  obtain ⟨l,hl,ok,rfl⟩ := h
  by_cases bad : ∃ x ∈ l, ¬ EchoPower b Y H x
  · obtain ⟨x,hx,no⟩ := bad
    obtain ⟨d,i,hd,lo,eq⟩ := ok x hx
    have small : b^i < Y := by
      by_contra hn
      exact no ⟨d,i,hd,by omega,eq⟩
    obtain ⟨s,hs,sub,he⟩ := echoList_without hx
    rw [eq] at he
    exact Or.inr ⟨d,i,s.sum,hd,lo,small,
      ⟨s,by omega,fun y hy => ok y (sub y hy),rfl⟩,he⟩
  · refine Or.inl ⟨l,hl,?_,rfl⟩
    intro x hx
    by_contra no
    exact bad ⟨x,hx,no⟩

theorem EchoSums.factorOrPeel (h : EchoSums (k+1) (EchoPower b X H) z)
    (hb : 2 ≤ b) (Y : ℕ) :
    (∃ (i : ℕ) (d : ℤ), Y ≤ b^i ∧ z = d*(b^i : ℕ) ∧
      d.natAbs*Y ≤ z.natAbs) ∨
    ∃ w : ℤ, EchoSums k (EchoPower b X H) w ∧ (z-w).natAbs ≤ H*Y := by
  rcases h.raiseOrPeel Y with high | ⟨d,i,w,hd,_,hi,hw,eq⟩
  · exact Or.inl (high.factor hb)
  · refine Or.inr ⟨w,hw,?_⟩
    rw [eq,add_sub_cancel_right,Int.natAbs_mul]
    exact Nat.mul_le_mul hd hi.le

def EchoPowerWindow (b X H Y : ℕ) (x : ℤ) : Prop :=
  ∃ (d : ℤ) (i : ℕ), d.natAbs ≤ H ∧ X ≤ b^i ∧ b^i ≤ Y ∧ x = d*(b^i : ℕ)

theorem EchoSums.powerCap (h : EchoSums k (EchoPower b X H) z)
    (hb : 2 ≤ b) :
    EchoSums k (EchoPowerWindow b X H ((H+1)^k*z.natAbs)) z := by
  induction k generalizing z with
  | zero =>
    obtain ⟨l,hl,_,rfl⟩ := h
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact ⟨[],by simp,by simp,rfl⟩
  | succ k ih =>
    by_cases zero : z = 0
    · subst z
      exact ⟨[],by simp,by simp,rfl⟩
    rcases h.raiseOrPeel (z.natAbs+1) with high | ⟨d,i,w,hd,lo,hi,hw,eq⟩
    · obtain ⟨j,c,_,he,cap⟩ := high.factor hb
      have cp : 1 ≤ c.natAbs := by
        by_contra bad
        have ce : c = 0 := by omega
        rw [ce,zero_mul] at he
        exact zero he
      have le := Nat.mul_le_mul_right (z.natAbs+1) cp
      rw [Nat.one_mul] at le
      omega
    · have small : b^i ≤ z.natAbs := by omega
      have size : w.natAbs ≤ (H+1)*z.natAbs := by
        have tri := Int.natAbs_add_le z (-(d*(b^i : ℕ)))
        rw [show z + -(d*(b^i : ℕ)) = w by omega,
          Int.natAbs_neg,Int.natAbs_mul] at tri
        have le : d.natAbs*((b^i : ℕ) : ℤ).natAbs ≤ H*z.natAbs :=
          Nat.mul_le_mul hd small
        rw [Nat.succ_mul]
        omega
      have grow : (H+1)^k*w.natAbs ≤ (H+1)^(k+1)*z.natAbs := by
        rw [pow_succ,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ size
      have keep : z.natAbs ≤ (H+1)^(k+1)*z.natAbs := by
        have pos : 1 ≤ (H+1)^(k+1) := Nat.pow_pos (by omega)
        simpa using Nat.mul_le_mul_right z.natAbs pos
      obtain ⟨l,hl,ok,he⟩ := ih hw
      refine ⟨d*(b^i : ℕ)::l,by simpa using hl,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨d,i,hd,lo,small.trans keep,rfl⟩
        · obtain ⟨c,j,hc,hj,cap,ex⟩ := ok x hx
          exact ⟨c,j,hc,hj,cap.trans grow,ex⟩
      · rw [List.sum_cons,he,eq]

end
end FixedQuery.Astra
