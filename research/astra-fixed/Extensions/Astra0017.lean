import Extensions.Astra0016

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def ageCarryStep (B : ℕ) (d : ℕ → ℤ) (t : ℕ) (q : ℤ) : ℤ :=
  (q + d t) / (B : ℤ)

theorem ageCarry_div (a b k : ℤ) (hb : 0 < b) :
    k ≤ a / b ↔ k * b ≤ a :=
  Int.le_ediv_iff_mul_le hb

theorem ageCarry_threshold {B : ℕ} (hB : 2 ≤ B) (d : ℕ → ℤ)
    (s n : ℕ) (q k : ℤ) :
    k ≤ ageAdvance (ageCarryStep B d) s (s+n) q ↔
      k * (B : ℤ)^n ≤ q +
        ∑ i ∈ Finset.range n, d (s+i) * (B : ℤ)^i := by
  induction n generalizing k with
  | zero => simp [ageAdvance_start]
  | succ n ih =>
    rw [Nat.add_succ,ageAdvance_next _ (Nat.le_add_right s n),
      Function.comp_apply]
    change k ≤ (ageAdvance (ageCarryStep B d) s (s+n) q + d (s+n)) /
      (B : ℤ) ↔ _
    rw [ageCarry_div _ _ _ (by omega),← sub_le_iff_le_add,ih,
      Finset.sum_range_succ,pow_succ,sub_mul,sub_le_iff_le_add,
      add_assoc,mul_assoc k,mul_comm (B : ℤ) ((B : ℤ)^n)]

theorem ageCarry_capacity {B : ℕ} (hB : 2 ≤ B) (d : ℕ → ℤ) :
    AgeCapacity (ageCarryStep B d) 2 := by
  intro s A
  obtain ⟨M,hM⟩ : ∃ M : ℕ, ∀ q ∈ A, -(M : ℤ) ≤ q ∧ q ≤ M := by
    induction A with
    | nil => exact ⟨0,fun _ h => by simp at h⟩
    | cons a A ih =>
      obtain ⟨m,hm⟩ := ih
      refine ⟨m + a.toNat + (-a).toNat,fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl|hq
      · omega
      · have h := hm q hq
        omega
  let n := M + M + 1
  have growth (u : ℕ) : (u : ℤ) + 1 ≤ (B : ℤ)^u := by
    induction u with
    | zero => simp
    | succ u ih =>
      have h := mul_le_mul_of_nonneg_left
        (show (2 : ℤ) ≤ (B : ℤ) by omega)
        (show (0 : ℤ) ≤ (B : ℤ)^u by omega)
      rw [pow_succ]
      omega
  have hn : (M : ℤ) + M < (B : ℤ)^n := by
    have h := growth n
    unfold n at *
    omega
  let r := ageAdvance (ageCarryStep B d) s (s+n) (-(M : ℤ))
  refine ⟨s+n,by unfold n; omega,[r,r+1],by simp,?_⟩
  intro q hq
  obtain ⟨hl,hu⟩ := hM q hq
  have low := (ageCarry_threshold hB d s n (-(M : ℤ)) r).mp
    (le_refl r)
  have high := mt (ageCarry_threshold hB d s n (-(M : ℤ)) (r+1)).mpr
    (show ¬ r+1 ≤ r by omega)
  have h₁ : r ≤ ageAdvance (ageCarryStep B d) s (s+n) q :=
    (ageCarry_threshold hB d s n q r).mpr (by omega)
  have h₂ : ¬ r+2 ≤ ageAdvance (ageCarryStep B d) s (s+n) q := by
    intro h
    have hx := (ageCarry_threshold hB d s n q (r+2)).mp h
    rw [add_mul,one_mul] at high
    rw [add_mul,two_mul] at hx
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem AgeReader.state_advance {Q : Type} (R : AgeReader Q)
    (w : ℕ → List Bool) (n : ℕ) :
    R.state w n = ageAdvance (fun t => R.step t (w t)) 0 n R.init := by
  induction n with
  | zero =>
    change R.init = ageAdvance (fun t => R.step t (w t)) 0 0 R.init
    simp [ageAdvance_start]
  | succ n ih =>
    rw [AgeReader.state_next,ageAdvance_next _ (Nat.zero_le n),
      Function.comp_apply,ih]

def ageSignReader (B : ℕ) (c : ℤ) (f : ℕ → List Bool → ℤ) : AgeReader ℤ where
  init := c
  step t a q := (q + f t a) / (B : ℤ)
  event _ _ _ q := decide (0 ≤ q)
  count := 1
  rule b := b.getD 0 false
  width := 2

theorem ageSignReader_bounded {B : ℕ} (hB : 2 ≤ B) (c : ℤ)
    (f : ℕ → List Bool → ℤ) : (ageSignReader B c f).Bounded := by
  intro w _
  exact ageCarry_capacity hB (fun t => f t (w t))

theorem ageSignReader_state {B : ℕ} (hB : 2 ≤ B) (c : ℤ)
    (f : ℕ → List Bool → ℤ) (w : ℕ → List Bool) (n : ℕ) :
    0 ≤ (ageSignReader B c f).state w n ↔
      0 ≤ c + ∑ i ∈ Finset.range n, f i (w i) * (B : ℤ)^i := by
  rw [AgeReader.state_advance]
  change 0 ≤ ageAdvance (ageCarryStep B (fun i => f i (w i))) 0 n c ↔ _
  simpa only [Nat.zero_add,zero_mul] using
    ageCarry_threshold hB (fun i => f i (w i)) 0 n c 0

theorem ageSignReader_iff {B : ℕ} (hB : 2 ≤ B) (c : ℤ)
    (f : ℕ → List Bool → ℤ) (w : ℕ → List Bool) {N : ℕ} {z : ℤ}
    (h : ∀ n ≥ N, c + (∑ i ∈ Finset.range n,
      f i (w i) * (B : ℤ)^i) = z) :
    (ageSignReader B c f).Accepts w ↔ 0 ≤ z := by
  let R := ageSignReader B c f
  let E (j t : ℕ) := R.event t (w t) j (R.state w t)
  change (eventBits 1 E).getD 0 false = true ↔ 0 ≤ z
  rw [eventBits_get _ _ (by decide : 0 < 1)]
  have he (t : ℕ) (ht : N ≤ t) : E 0 t = true ↔ 0 ≤ z := by
    change decide (0 ≤ (ageSignReader B c f).state w t) = true ↔ _
    rw [decide_eq_true_iff,ageSignReader_state hB,h t ht]
  constructor
  · intro hr
    obtain ⟨t,ht,hx⟩ := hr N
    exact (he t ht).mp hx
  · intro hz n
    exact ⟨max n N,le_max_left _ _,(he _ (le_max_right _ _)).mpr hz⟩

end
end FixedQuery.Astra
