import Extensions.Astra0081

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem echoTwoPow (n : ℕ) : n + 1 ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

theorem echoDyadic (h N : ℕ) (large : 2^N ≤ h) :
    ∃ m ≥ N, 2^m ≤ h ∧ h < 2^(m+1) := by
  have ex : ∃ m : ℕ, h < 2^(m+1) := by
    exact ⟨h,by have := echoTwoPow (h+1); omega⟩
  let m := Nat.find ex
  have hi : h < 2^(m+1) := Nat.find_spec ex
  have lo : 2^m ≤ h := by
    cases e : m with
    | zero =>
      rw [pow_zero]
      have := echoTwoPow N
      omega
    | succ k =>
      have hk : k < m := by omega
      exact Nat.le_of_not_gt (Nat.find_min ex hk)
  refine ⟨m,?_,lo,hi⟩
  by_contra hn
  have he : 2^(m+1) ≤ (2 : ℕ)^N :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem echoExpBeats (A F G k B : ℕ) :
    ∃ N, ∀ n ≥ N, A*(F*n+G)^k+B < 2^n := by
  let U := F*(k+1)+G
  let V := A*U^k+B
  refine ⟨(k+1)*V,?_⟩
  intro n hn
  let q := n / (k+1)
  have hq : V ≤ q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mpr
    rw [Nat.mul_comm]
    exact hn
  have mid : n < (k+1)*(q+1) := by
    have he : n % (k+1) + (k+1)*q = n := Nat.mod_add_div n _
    have hr := Nat.mod_lt n (by omega : 0 < k+1)
    rw [Nat.mul_succ]
    omega
  have base : F*n+G ≤ U*2^q := by
    calc
      _ ≤ F*((k+1)*(q+1))+G*(q+1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ mid.le)
          (by rw [Nat.mul_succ]; omega)
      _ = U*(q+1) := by
        unfold U
        rw [Nat.add_mul (F*(k+1)) G (q+1),Nat.mul_assoc F (k+1) (q+1)]
      _ ≤ _ := Nat.mul_le_mul_left _ (echoTwoPow q)
  have hp : 1 ≤ (2 : ℕ)^(q*k) := by
    have := echoTwoPow (q*k)
    omega
  calc
    _ ≤ A*(U*2^q)^k+B :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base k)) le_rfl
    _ = A*U^k*2^(q*k)+B := by
      rw [mul_pow,← pow_mul,Nat.mul_assoc A]
    _ ≤ V*2^(q*k) := by
      unfold V
      rw [Nat.add_mul]
      exact Nat.add_le_add le_rfl (by simpa using Nat.mul_le_mul_left B hp)
    _ < 2^q*2^(q*k) :=
      Nat.mul_lt_mul_of_pos_right (by have := echoTwoPow q; omega) hp
    _ = 2^(q*(k+1)) := by
      rw [← pow_add,Nat.mul_succ,Nat.add_comm q]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self n (k+1))

structure EchoLoss (L : ℕ → ℕ) : Prop where
  mono : Monotone L
  dyadic : ∃ A k : ℕ, ∀ i : ℕ, L (2^i) ≤ A*(i+1)^k

variable {L : ℕ → ℕ}

theorem EchoLoss.exponential (hl : EchoLoss L) (D B F G : ℕ) :
    ∃ N, ∀ n ≥ N, D*L (2^(F*n+G))+B < 2^n := by
  obtain ⟨A,k,bound⟩ := hl.dyadic
  obtain ⟨N,ok⟩ := echoExpBeats (D*A) F (G+1) k B
  refine ⟨N,fun n hn => ?_⟩
  have h := Nat.mul_le_mul_left D (bound (F*n+G))
  rw [← Nat.mul_assoc,Nat.add_assoc (F*n)] at h
  exact (Nat.add_le_add h le_rfl).trans_lt (ok n hn)

theorem EchoLoss.shrink (hl : EchoLoss L) (C : ℕ) :
    ∃ N, ∀ x ≥ N, 2*(L x+C) < x := by
  obtain ⟨N,ok⟩ := hl.exponential 2 (2*C) 1 1
  refine ⟨2^N,fun x hx => ?_⟩
  obtain ⟨m,hm,lo,hi⟩ := echoDyadic x N hx
  have h := ok m hm
  rw [Nat.one_mul] at h
  have le := hl.mono hi.le
  omega

theorem EchoLoss.nested (hl : EchoLoss L) (a D B C : ℕ) :
    ∃ N, ∀ h ≥ N, a^(D*L (L (2*h)+C)+B) < h := by
  obtain ⟨A,k,bound⟩ := hl.dyadic
  obtain ⟨N,ok⟩ := hl.exponential (a*D) (a*B) k (A+C+2*k)
  refine ⟨2^(2^N),fun h hh => ?_⟩
  obtain ⟨m,hm,lo,hi⟩ := echoDyadic h (2^N) hh
  obtain ⟨r,hr,lower,upper⟩ := echoDyadic m N hm
  have scale : 2*h ≤ 2^(m+2) := by
    change 2*h ≤ 2^((m+1)+1)
    rw [pow_succ]
    omega
  have arg : m+2+1 ≤ 2^(r+2) := by
    have hp := echoTwoPow r
    rw [pow_succ] at upper
    change m+2+1 ≤ 2^((r+1)+1)
    rw [pow_succ,pow_succ]
    omega
  have cap : L (2*h)+C ≤ 2^(k*r+(A+C+2*k)) := by
    have hp : 1 ≤ (2 : ℕ)^((r+2)*k) := by
      have := echoTwoPow ((r+2)*k)
      omega
    calc
      _ ≤ A*(m+2+1)^k+C :=
        Nat.add_le_add ((hl.mono scale).trans (bound (m+2))) le_rfl
      _ ≤ A*(2^(r+2))^k+C :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left arg k)) le_rfl
      _ ≤ (A+C)*2^((r+2)*k) := by
        rw [← pow_mul,Nat.add_mul A C (2^((r+2)*k))]
        exact Nat.add_le_add le_rfl (by simpa using Nat.mul_le_mul_left C hp)
      _ ≤ 2^(A+C)*2^((r+2)*k) :=
        Nat.mul_le_mul_right _ (by have := echoTwoPow (A+C); omega)
      _ = _ := by
        rw [← pow_add,Nat.add_mul r 2 k,Nat.mul_comm r k]
        congr 1
        omega
  have e : a*(D*L (L (2*h)+C)+B) < m := by
    rw [Nat.mul_add,← Nat.mul_assoc]
    exact lt_of_lt_of_le
      ((Nat.add_le_add (Nat.mul_le_mul_left _ (hl.mono cap)) le_rfl).trans_lt
        (ok r hr)) lower
  calc
    _ ≤ (2^a)^(D*L (L (2*h)+C)+B) :=
      Nat.pow_le_pow_left (by have := echoTwoPow a; omega) _
    _ = 2^(a*(D*L (L (2*h)+C)+B)) := (pow_mul _ _ _).symm
    _ < 2^m := Nat.pow_lt_pow_right (by decide) e
    _ ≤ h := lo

theorem EchoLoss.window (hl : EchoLoss L) (a D B C : ℕ) (ha : 0 < a) :
    ∃ N, ∀ h ≥ N, ∀ M, M ≤ h+L M+C →
      M ≤ 2*h ∧ ∀ m ≤ L M+C, a^(D*L m+B) < h := by
  obtain ⟨N,small⟩ := hl.shrink C
  obtain ⟨K,nest⟩ := hl.nested a D B C
  refine ⟨N+K,?_⟩
  intro h hh M hM
  have top : M ≤ 2*h := by
    by_contra bad
    have := small M (by omega)
    omega
  refine ⟨top,fun m hm => ?_⟩
  have le := hl.mono (hm.trans (Nat.add_le_add (hl.mono top) le_rfl))
  exact (Nat.pow_le_pow_right ha
    (Nat.add_le_add (Nat.mul_le_mul_left D le) le_rfl)).trans_lt
      (nest h (by omega))

end
end FixedQuery.Astra
