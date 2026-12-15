import Extensions.Astra0047

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem three_fraction_clearance {X Y m n P C a b u v : ℕ}
    (hb : 0 < b) (hbc : b ≤ C) (hv : 0 < v) (hvc : v ≤ C)
    (hY : C*C*P < Y)
    (hl : u*X < v*m) (hu : b*m < a*X)
    (hn : v*n ≤ u*Y + v*P) :
    b*n < a*Y := by
  have hcross : b*u < v*a := by
    have ht : b*u*X < v*a*X := by
      calc
        b*u*X = b*(u*X) := by ring
        _ < b*(v*m) := Nat.mul_lt_mul_of_pos_left hl hb
        _ = v*(b*m) := by ring
        _ < v*(a*X) := Nat.mul_lt_mul_of_pos_left hu hv
        _ = v*a*X := by ring
    by_contra h
    have := Nat.mul_le_mul_right X (Nat.le_of_not_gt h)
    omega
  have hgap : b*v*P < Y :=
    (Nat.mul_le_mul_right P (Nat.mul_le_mul hbc hvc)).trans_lt hY
  have ht : v*(b*n) < v*(a*Y) := by
    calc
      v*(b*n) = b*(v*n) := by ring
      _ ≤ b*(u*Y + v*P) := Nat.mul_le_mul_left b hn
      _ = b*u*Y + b*v*P := by ring
      _ < b*u*Y + Y := by omega
      _ = (b*u+1)*Y := by ring
      _ ≤ v*a*Y := Nat.mul_le_mul_right Y hcross
      _ = v*(a*Y) := by ring
  by_contra h
  have := Nat.mul_le_mul_left v (Nat.le_of_not_gt h)
  omega

theorem three_farey_open_move {P C Y T : ℕ}
    (hp : 0 < P) (hsmall : (C+1)*(T+P) < Y) (hwide : C*C*P < Y)
    (m X H : ℕ) :
    ∃ n : ℕ, T ≤ n ∧ n ≤ (H+1)*Y ∧ n % P = m % P ∧
      ∀ a ≤ H, ∀ b : ℕ, 0 < b → b ≤ C →
        (a*X < b*m → a*Y < b*n) ∧
        (b*m < a*X → b*n < a*Y) := by
  let R (n : ℕ) := T ≤ n ∧ n % P = m % P ∧
    ∀ a ≤ H, ∀ b : ℕ, 0 < b → b ≤ C →
      a*X < b*m → a*Y < b*n
  have hex : ∃ n, R n := by
    let t := T+H*Y+1
    have ht : T+H*Y+1 ≤ m+P*t :=
      (Nat.le_mul_of_pos_left t hp).trans (Nat.le_add_left _ _)
    refine ⟨m+P*t,by omega,by rw [Nat.add_mul_mod_self_left],?_⟩
    intro a ha b hb _ _
    have h₁ := Nat.mul_le_mul_right Y ha
    have h₂ := Nat.le_mul_of_pos_left (m+P*t) hb
    omega
  let n := Nat.find hex
  obtain ⟨ht,he,hl⟩ : R n := Nat.find_spec hex
  have hback : n < T+P ∨
      ∃ u v : ℕ, u ≤ H ∧ 0 < v ∧ v ≤ C ∧
        u*X < v*m ∧ v*n ≤ u*Y + v*P := by
    by_cases hs : n < T+P
    · exact Or.inl hs
    right
    by_contra h
    have hd : n-P < Nat.find hex := by
      change n-P < n
      omega
    apply Nat.find_min hex hd
    refine ⟨by omega,?_,?_⟩
    · calc
        (n-P) % P = (n-P+P) % P := by rw [Nat.add_mod_right]
        _ = n % P := by rw [Nat.sub_add_cancel (by omega : P ≤ n)]
        _ = m % P := he
    · intro u hu v hv hvc hx
      by_contra hf
      apply h
      refine ⟨u,v,hu,hv,hvc,hx,?_⟩
      calc
        v*n = v*(n-P) + v*P := by
          rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : P ≤ n)]
        _ ≤ u*Y + v*P := by omega
  have hbase : T+P ≤ Y :=
    (Nat.le_mul_of_pos_left (T+P) (by omega : 0 < C+1)).trans hsmall.le
  refine ⟨n,ht,?_,he,fun a ha b hb hbc => ⟨hl a ha b hb hbc,?_⟩⟩
  · rw [Nat.succ_mul]
    rcases hback with hs | ⟨u,v,hu,hv,hvc,_,hn⟩
    · omega
    have h₁ := Nat.le_mul_of_pos_left n hv
    have h₂ := Nat.mul_le_mul_right Y hu
    have h₃ := Nat.mul_le_mul (show v ≤ C+1 by omega)
      (show P ≤ T+P by omega)
    omega
  · intro hu
    rcases hback with hs | ⟨u,v,_,hv,hvc,hx,hn⟩
    · have ha' : 0 < a := by
        by_contra h
        rw [show a = 0 by omega,zero_mul] at hu
        omega
      have h₁ := Nat.mul_le_mul (show b ≤ C+1 by omega) hs.le
      have h₂ := Nat.le_mul_of_pos_left Y ha'
      omega
    · exact three_fraction_clearance hb hbc hv hvc hwide hx hu hn

end
end FixedQuery.Astra
