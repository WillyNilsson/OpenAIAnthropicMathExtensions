import Extensions.Astra0037

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def ThreePhase (q P i j : ℕ) : Prop :=
  i = j ∨ (q ≤ i ∧ q ≤ j ∧ i % P = j % P)

theorem ThreePhase.rem {q P i j : ℕ} (h : ThreePhase q P i j) :
    i % P = j % P := by
  rcases h with rfl | h
  · rfl
  · exact h.2.2

theorem ThreePhase.add {q P i j k l : ℕ}
    (h : ThreePhase q P i j) (g : ThreePhase q P k l) :
    ThreePhase q P (i+k) (j+l) := by
  have hr : (i+k) % P = (j+l) % P := by
    rw [Nat.add_mod,Nat.add_mod j l,h.rem,g.rem]
  unfold ThreePhase at *
  rcases h with h | h <;> rcases g with g | g <;> omega

theorem three_rem_factor {i j d p : ℕ}
    (h : i % (d*p) = j % (d*p)) :
    i % d = j % d ∧ i % p = j % p := by
  have aux (a b x : ℕ) : x % (a*b) % a = x % a := by
    calc
      _ = (x % (a*b) + a * (b * (x / (a*b)))) % a :=
        (Nat.add_mul_mod_self_left _ _ _).symm
      _ = x % a := by rw [← Nat.mul_assoc,Nat.mod_add_div]
  constructor
  · rw [← aux d p i,← aux d p j,h]
  · rw [Nat.mul_comm d p] at h
    rw [← aux p d i,← aux p d j,h]

def ThreePowerPeriod (B q p : ℕ) : Prop :=
  ∀ i j : ℕ, q ≤ i → q ≤ j → i % p = j % p →
    B ^ i % q = B ^ j % q

theorem three_power_of_collision {B q a b : ℕ}
    (hab : a < b) (hb : b ≤ q) (he : B ^ a % q = B ^ b % q) :
    ThreePowerPeriod B q (b-a) := by
  let p := b-a
  have step (n : ℕ) (hn : q ≤ n) :
      B ^ (n+p) % q = B ^ n % q := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ n by omega)
    rw [show a+r+p = b+r by unfold p; omega,
      pow_add B b r,pow_add B a r,
      Nat.mul_mod (B ^ b) (B ^ r),Nat.mul_mod (B ^ a) (B ^ r),he]
  have many (n : ℕ) (hn : q ≤ n) (k : ℕ) :
      B ^ (n + p*k) % q = B ^ n % q := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,step _ (by omega),ih]
  intro i j hi hj hr
  change i % p = j % p at hr
  have eq : i + p * (j / p) = j + p * (i / p) := by
    have h₁ := Nat.mod_add_div i p
    have h₂ := Nat.mod_add_div j p
    omega
  exact (many i hi (j/p)).symm.trans
    ((congrArg (fun x => B ^ x % q) eq).trans (many j hj (i/p)))

theorem three_power_period (B : ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ p : ℕ, 0 < p ∧ p ≤ q ∧ ThreePowerPeriod B q p := by
  let f (i : Fin (q+1)) : Fin q := ⟨B ^ i.val % q,Nat.mod_lt _ hq⟩
  have hit : ∃ i j : Fin (q+1), f i = f j ∧ i ≠ j := by
    by_contra hn
    have hi : Function.Injective f := by
      intro i j he
      by_contra h
      exact hn ⟨i,j,he,h⟩
    have hc := Fintype.card_le_of_injective f hi
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨i,j,he,hn⟩ := hit
  have hr : B ^ i.val % q = B ^ j.val % q := congrArg Fin.val he
  have hv : i.val ≠ j.val := fun h => hn (Fin.ext h)
  rcases lt_or_gt_of_ne hv with h | h
  · exact ⟨j.val-i.val,by omega,by omega,
      three_power_of_collision h (by omega) hr⟩
  · exact ⟨i.val-j.val,by omega,by omega,
      three_power_of_collision h (by omega) hr.symm⟩

def ThreeReadPeriod (B q P : ℕ) : Prop :=
  ∀ i j : ℕ, ThreePhase q P i j →
    (q : ℤ) ∣ Three.A B i - Three.A B j

theorem three_read_period (B : ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ P : ℕ, 0 < P ∧ P ≤ q*q ∧ ThreeReadPeriod B q P := by
  obtain ⟨p,hp,hpq,hpow⟩ := three_power_period B hq
  refine ⟨q*p,Nat.mul_pos hq hp,Nat.mul_le_mul_left q hpq,?_⟩
  intro i j h
  rcases h with rfl | ⟨hi,hj,hr⟩
  · simp
  obtain ⟨h₁,h₂⟩ := three_rem_factor hr
  have hm : (i * B ^ i) % q = (j * B ^ j) % q := by
    rw [Nat.mul_mod,Nat.mul_mod j (B ^ j),h₁,hpow i j hi hj h₂]
  have quot (n : ℕ) :
      ((n % q : ℕ) : ℤ) + (q : ℤ) * ((n / q : ℕ) : ℤ) = (n : ℤ) := by
    simpa only [Int.natCast_add,Int.natCast_mul] using
      congrArg (fun x : ℕ => (x : ℤ)) (Nat.mod_add_div n q)
  have hx := quot (i * B ^ i)
  have hy := quot (j * B ^ j)
  rw [hm] at hx
  simp only [Int.natCast_mul,Int.natCast_pow] at hx hy
  refine ⟨((i * B ^ i / q : ℕ) : ℤ) - ((j * B ^ j / q : ℕ) : ℤ),?_⟩
  rw [mul_sub]
  unfold Three.A
  omega

theorem three_gap_representative (B : ℕ) {q P T d : ℕ}
    (hq : 0 < q) (hP : 0 < P) (ht : q ≤ T) (hd : q ≤ d) :
    ∃ f : ℕ, T < f ∧ f ≤ T + P*q ∧
      d % P = f % P ∧ B ^ d % q = B ^ f % q := by
  obtain ⟨p,hp,hpq,hpow⟩ := three_power_period B hq
  obtain ⟨f,hr,_,hpos,hbound⟩ :=
    three_shift_residue (Nat.mul_pos hP hp) T d
  have hf := hpos (by omega)
  obtain ⟨h₁,h₂⟩ := three_rem_factor hr.symm
  exact ⟨f,hf,hbound.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left P hpq) T),h₁,hpow d f hd (by omega) h₂⟩

end
end FixedQuery.Astra
