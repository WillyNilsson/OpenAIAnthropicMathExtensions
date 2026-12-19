import Extensions.Astra0048

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem three_strip_power {B v u d K : ℕ}
    (hv : 0 < v) (hsize : v < 2^K) (h : v ∣ u * B^d) :
    v ∣ u * B^K := by
  induction K generalizing v u d with
  | zero =>
    rw [pow_zero] at hsize
    omega
  | succ K ih =>
    by_cases hc : Nat.Coprime v B
    · have hu : v ∣ u := (hc.pow_right d).dvd_of_dvd_mul_right h
      exact dvd_mul_of_dvd_left hu _
    cases d with
    | zero =>
      rw [pow_zero,mul_one] at h
      exact dvd_mul_of_dvd_left h _
    | succ d =>
      obtain ⟨r,hr⟩ := Nat.gcd_dvd_left v B
      obtain ⟨w,hw⟩ := Nat.gcd_dvd_right v B
      have hg : 2 ≤ v.gcd B := by
        have hn : v.gcd B ≠ 1 := fun he =>
          hc (Nat.coprime_iff_gcd_eq_one.mpr he)
        have hp : v.gcd B ≠ 0 := by
          intro he
          rw [he,zero_mul] at hr
          omega
        omega
      have hp : 0 < r := by
        by_contra he
        rw [show r = 0 by omega,mul_zero] at hr
        omega
      have hs : r < 2^K := by
        have hl := Nat.mul_le_mul_right r hg
        rw [pow_succ] at hsize
        omega
      have factor (i : ℕ) :
          u * B^(i+1) = v.gcd B * (u*w*B^i) := by
        rw [pow_succ,← Nat.mul_assoc u (B^i) B]
        calc
          _ = u * B^i * (v.gcd B * w) :=
            congrArg (fun x => u * B^i * x) hw
          _ = _ := by ring
      obtain ⟨k,hk⟩ := h
      have hd : r ∣ u*w*B^d := by
        refine ⟨k,Nat.eq_of_mul_eq_mul_left (by omega : 0 < v.gcd B) ?_⟩
        rw [← factor,hk,← Nat.mul_assoc,← hr]
      obtain ⟨l,hl⟩ := ih hp hs hd
      exact ⟨l,by rw [factor,hl,← Nat.mul_assoc,← hr]⟩

def ThreeFarey (C H X Y m n : ℕ) : Prop :=
  ∀ a ≤ H, ∀ b : ℕ, 0 < b → b ≤ C →
    (a*X ≤ b*m ↔ a*Y ≤ b*n) ∧
    (b*m ≤ a*X ↔ b*n ≤ a*Y)

theorem three_farey_hit {B K P d f m u v : ℕ}
    (hB : 2 ≤ B) (hv : 0 < v) (hsize : v < 2^K)
    (hd : K ≤ d) (hf : K ≤ f)
    (hr : B^(d-K) % P = B^(f-K) % P)
    (hit : u*B^d = v*m) :
    ∃ n : ℕ, u*B^f = v*n ∧ n % P = m % P ∧
      ∀ C H, ThreeFarey C H (B^d) (B^f) m n := by
  obtain ⟨k,hk⟩ := three_strip_power hv hsize
    (show v ∣ u*B^d from ⟨m,hit⟩)
  have factor (a i : ℕ) (hi : K ≤ i) :
      a*B^i = a*B^K * B^(i-K) := by
    rw [Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hi]
  have fac (i : ℕ) (hi : K ≤ i) :
      u*B^i = v*(k*B^(i-K)) := by
    rw [factor u i hi,hk,Nat.mul_assoc]
  have hm : m = k*B^(d-K) :=
    Nat.eq_of_mul_eq_mul_left hv (hit.symm.trans (fac d hd))
  have cancel (x y i : ℕ) :
      x*B^i ≤ y*B^i ↔ x ≤ y := by
    refine ⟨fun h => ?_,fun h => Nat.mul_le_mul_right _ h⟩
    by_contra hn
    exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right
      (by omega) (Nat.pow_pos (by omega : 0 < B)))
  refine ⟨k*B^(f-K),fac f hf,?_,?_⟩
  · rw [hm,Nat.mul_mod,Nat.mul_mod k (B^(d-K)),hr]
  · intro C H a _ b _ _
    rw [hm,factor a d hd,factor a f hf,
      ← Nat.mul_assoc b k,← Nat.mul_assoc b k]
    simp only [cancel,and_self]

theorem three_farey_transport {B K P C H T d f m : ℕ}
    (hB : 2 ≤ B) (hp : 0 < P) (hm : 0 < m)
    (hK : C < 2^K) (hd : K ≤ d) (hf : K ≤ f)
    (hr : B^(d-K) % P = B^(f-K) % P)
    (hsmall : (C+1)*(T+P) < B^f) (hwide : C*C*P < B^f) :
    ∃ n : ℕ, T ≤ n ∧ n ≤ (H+1)*B^f ∧ n % P = m % P ∧
      ThreeFarey C H (B^d) (B^f) m n := by
  by_cases hit : ∃ u ≤ H, ∃ v : ℕ, 0 < v ∧ v ≤ C ∧ u*B^d = v*m
  · obtain ⟨u,hu,v,hv,hvc,he⟩ := hit
    obtain ⟨n,hn,hnr,hall⟩ :=
      three_farey_hit hB hv (hvc.trans_lt hK) hd hf hr he
    have hpos : 0 < u := by
      have hvm := Nat.mul_pos hv hm
      by_contra hz
      rw [show u = 0 by omega,zero_mul] at he
      omega
    have hl : v*T < v*n := by
      rw [← hn]
      exact ((Nat.mul_le_mul (show v ≤ C+1 by omega)
        (show T ≤ T+P by omega)).trans_lt hsmall).trans_le
          (Nat.le_mul_of_pos_left _ hpos)
    refine ⟨n,?_,?_,hnr,hall C H⟩
    · by_contra h
      exact (not_le_of_gt hl) (Nat.mul_le_mul_left v (by omega))
    · have h₁ := Nat.le_mul_of_pos_left n hv
      have h₂ := Nat.mul_le_mul_right (B^f) (show u ≤ H+1 by omega)
      omega
  · obtain ⟨n,ht,hbound,hnr,hopen⟩ :=
      three_farey_open_move hp hsmall hwide m (B^d) H
    refine ⟨n,ht,hbound,hnr,?_⟩
    intro a ha b hb hbc
    have hne : a*B^d ≠ b*m := fun he => hit ⟨a,ha,b,hb,hbc,he⟩
    obtain ⟨hl,hu⟩ := hopen a ha b hb hbc
    omega

theorem three_farey_representative {B K P C H T D d m : ℕ}
    (hB : 2 ≤ B) (hp : 0 < P) (hm : 0 < m)
    (hK : C < 2^K) (hd : K+P ≤ d) (hD : K+P ≤ D)
    (hsmall : (C+1)*(T+P) < B^D) (hwide : C*C*P < B^D) :
    ∃ f n : ℕ, D < f ∧ f ≤ D+P*P ∧ d % P = f % P ∧
      T ≤ n ∧ n ≤ (H+1)*B^f ∧ n % P = m % P ∧
      ThreeFarey C H (B^d) (B^f) m n := by
  obtain ⟨j,hj,hbound,hrem,hpow⟩ :=
    three_gap_representative B hp hp
      (by omega : P ≤ D-K) (by omega : P ≤ d-K)
  let f := K+j
  have hf : D < f := by unfold f; omega
  have hfk : f-K = j := by unfold f; omega
  have hr : d % P = f % P := by
    calc
      _ = (K+(d-K)) % P := by rw [Nat.add_sub_of_le (by omega : K ≤ d)]
      _ = (K+j) % P := by rw [Nat.add_mod,Nat.add_mod K j,hrem]
      _ = _ := rfl
  have hscale := Nat.pow_le_pow_right (by omega : 0 < B) hf.le
  rw [← hfk] at hpow
  obtain ⟨n,ht,hn,hnr,hfarey⟩ := three_farey_transport (H := H)
    hB hp hm hK (by omega : K ≤ d) (by omega : K ≤ f) hpow
    (hsmall.trans_le hscale) (hwide.trans_le hscale)
  exact ⟨f,n,hf,by unfold f; omega,hr,ht,hn,hnr,hfarey⟩

end
end FixedQuery.Astra
