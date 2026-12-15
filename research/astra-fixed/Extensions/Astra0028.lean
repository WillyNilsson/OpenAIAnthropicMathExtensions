import Extensions.Astra0027

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Eliminate

variable {A I : Type}

def LineStable (B : ℕ) (P : (A → ℤ) → Prop) : Prop :=
  ∃ C : ℕ, ∃ K : Type, Finite K ∧ ∃ key : (A → ℤ) → K,
    ∀ t : ℕ, C ≤ t → ∀ l u v : A → ℤ,
      (∀ i, (l i).natAbs ≤ (t+1) * B ^ t) →
      (∀ i, ((B ^ (2*t) : ℕ) : ℤ) ∣ u i) →
      (∀ i, ((B ^ (2*t) : ℕ) : ℤ) ∣ v i) →
      key u = key v → (P (l + u) ↔ P (l + v))

theorem line_square_le_pow (t : ℕ) (ht : 4 ≤ t) :
    t * t ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : 4 ≤ t
    · have hm := Nat.mul_le_mul_right t h
      have hi := ih h
      rw [pow_succ,Nat.succ_mul,Nat.mul_succ]
      omega
    · have he : t = 3 := by omega
      subst t
      decide

theorem line_low_lt_power {B t c : ℕ} (hB : 2 ≤ B) (ht : 2*c+4 ≤ t) :
    c * ((t+1) * B ^ t) < B ^ (2*t) := by
  have h₁ : c * (t+1) ≤ 2*c*t := by
    calc
      _ ≤ c * (2*t) := Nat.mul_le_mul_left c (by omega)
      _ = _ := by ring
  have h₂ : 2*c*t < t*t :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h₃ : c * (t+1) < B ^ t :=
    (h₁.trans_lt h₂).trans_le
      ((line_square_le_pow t (by omega)).trans (Nat.pow_le_pow_left hB t))
  rw [← Nat.mul_assoc,two_mul,pow_add]
  exact Nat.mul_lt_mul_of_pos_right h₃ (Nat.pow_pos (by omega))

def lineTermReading (p : Term Empty A I) (ρ : A → ℤ) (ν : I → ℕ) :
    {z : ℤ //
      ((Form.pos p : Form Empty Empty A I).sat Empty.elim Empty.elim ρ ν ↔ 0 ≤ z) ∧
      ∀ d : ℕ, ∀ hd : 0 < d,
        ((Form.dvd d hd p : Form Empty Empty A I).sat Empty.elim Empty.elim ρ ν ↔
          (d : ℤ) ∣ z)} :=
  ⟨_,Iff.rfl,fun _ _ => Iff.rfl⟩

def lineTermValue (p : Term Empty A I) (ρ : A → ℤ) (ν : I → ℕ) : ℤ :=
  (lineTermReading p ρ ν).val

theorem line_term_split (p : Term Empty A I) (ν : I → ℕ) :
    ∃ c : ℕ, (∀ M : ℕ, 1 ≤ M → ∀ l : A → ℤ,
      (∀ i, (l i).natAbs ≤ M) → (lineTermValue p l ν).natAbs ≤ c * M) ∧
      ∃ H : (A → ℤ) → ℤ,
        (∀ l u, lineTermValue p (l + u) ν = lineTermValue p l ν + H u) ∧
        ∀ (d : ℤ) (u : A → ℤ), (∀ i, d ∣ u i) → d ∣ H u := by
  induction p with
  | lit z =>
    refine ⟨z.natAbs,fun M hM _ _ => Nat.le_mul_of_pos_right _ hM,
      fun _ => 0,?_,fun _ _ _ => dvd_zero _⟩
    intro l u
    exact (add_zero z).symm
  | var i =>
    refine ⟨1,?_,fun u => u i,fun _ _ => rfl,fun _ _ h => h i⟩
    intro M _ l hl
    change (l i).natAbs ≤ 1 * M
    simpa only [one_mul] using hl i
  | seq s _ => cases s
  | add p q ih jh =>
    obtain ⟨a,ha,F,hF,dF⟩ := ih
    obtain ⟨b,hb,G,hG,dG⟩ := jh
    refine ⟨a+b,?_,fun u => F u + G u,?_,
      fun d u h => dvd_add (dF d u h) (dG d u h)⟩
    · intro M hM l hl
      change (lineTermValue p l ν + lineTermValue q l ν).natAbs ≤ (a+b)*M
      rw [add_mul]
      exact (Int.natAbs_add_le _ _).trans
        (Nat.add_le_add (ha M hM l hl) (hb M hM l hl))
    · intro l u
      change lineTermValue p (l+u) ν + lineTermValue q (l+u) ν =
        lineTermValue p l ν + lineTermValue q l ν + (F u + G u)
      rw [hF,hG]
      ring
  | scale z p ih =>
    obtain ⟨a,ha,F,hF,dF⟩ := ih
    refine ⟨z.natAbs*a,?_,fun u => z * F u,?_,
      fun d u h => dvd_mul_of_dvd_right (dF d u h) z⟩
    · intro M hM l hl
      change (z * lineTermValue p l ν).natAbs ≤ z.natAbs*a*M
      rw [Int.natAbs_mul,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (ha M hM l hl)
    · intro l u
      change z * lineTermValue p (l+u) ν = z * lineTermValue p l ν + z * F u
      rw [hF,mul_add]

theorem line_high_size {m : ℕ} {a : ℤ} (ha : (m : ℤ) ∣ a) :
    a = 0 ∨ m ≤ a.natAbs := by
  by_cases h : a = 0
  · exact Or.inl h
  right
  obtain ⟨k,hk⟩ := ha
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr h)
  exact ⟨k.natAbs,by rw [hk,Int.natAbs_mul,Int.natAbs_natCast]⟩

theorem line_stable_pos {B : ℕ} (hB : 2 ≤ B)
    (p : Term Empty A I) (ν : I → ℕ) :
    LineStable B (fun ρ => 0 ≤ lineTermValue p ρ ν) := by
  obtain ⟨c,hc,H,hH,hdiv⟩ := line_term_split p ν
  let key (u : A → ℤ) := (decide (0 ≤ H u),decide (H u ≤ 0))
  refine ⟨2*c+4,Bool × Bool,inferInstance,key,?_⟩
  intro t ht l u v hl hu hv he
  have hM : 1 ≤ (t+1) * B ^ t :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
  have hs := (hc _ hM l hl).trans_lt (line_low_lt_power hB ht)
  have su := line_high_size (hdiv _ u hu)
  have sv := line_high_size (hdiv _ v hv)
  have hp : 0 ≤ H u ↔ 0 ≤ H v := by
    have e : decide (0 ≤ H u) = decide (0 ≤ H v) := congrArg Prod.fst he
    simpa only [decide_eq_true_iff] using
      (iff_of_eq (congrArg (fun b : Bool => b = true) e))
  have hn : H u ≤ 0 ↔ H v ≤ 0 := by
    have e : decide (H u ≤ 0) = decide (H v ≤ 0) := congrArg Prod.snd he
    simpa only [decide_eq_true_iff] using
      (iff_of_eq (congrArg (fun b : Bool => b = true) e))
  change 0 ≤ lineTermValue p (l + u) ν ↔ 0 ≤ lineTermValue p (l + v) ν
  rw [hH l u,hH l v]
  omega

theorem line_stable_dvd (B d : ℕ) (hd : 0 < d)
    (p : Term Empty A I) (ν : I → ℕ) :
    LineStable B (fun ρ => (d : ℤ) ∣ lineTermValue p ρ ν) := by
  obtain ⟨_,_,H,hH,_⟩ := line_term_split p ν
  have hd' : 0 < (d : ℤ) := by omega
  let key (u : A → ℤ) : Fin d :=
    ⟨(H u % (d : ℤ)).toNat,by
      have := Int.emod_lt_of_pos (H u) hd'
      omega⟩
  refine ⟨0,Fin d,inferInstance,key,?_⟩
  intro _ _ l u v _ _ _ he
  have he' : (H u % (d : ℤ)).toNat = (H v % (d : ℤ)).toNat :=
    congrArg Fin.val he
  have hm : H u % (d : ℤ) = H v % (d : ℤ) := by
    have hu := Int.emod_nonneg (H u) hd'.ne'
    have hv := Int.emod_nonneg (H v) hd'.ne'
    omega
  change (d : ℤ) ∣ lineTermValue p (l + u) ν ↔
    (d : ℤ) ∣ lineTermValue p (l + v) ν
  rw [hH l u,hH l v,Int.dvd_iff_emod_eq_zero,Int.dvd_iff_emod_eq_zero,
    Int.add_emod _ (H u),Int.add_emod _ (H v),hm]

end
end FixedQuery.Astra
