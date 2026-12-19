import Extensions.RepetitionCountLaw

/-!
# Bounded singleton fillers for pair-count parity

A bounded number of singleton outcomes repairs every parity obstruction in
the diagonal-pair component. The construction puts one singleton at each
odd coordinate and places the remaining even number at a fixed letter.
-/

noncomputable section

namespace Extensions.RepetitionCountLaw

open Finset
open scoped Classical

variable {A : Type*} [Fintype A]

def oddCount (d : A → ℕ) : ℕ := ∑ a, d a % 2

def parityFiller (a₀ : A) (d : A → ℕ) (f : ℕ) (a : A) : ℕ :=
  d a % 2 + if a = a₀ then f - oddCount d else 0

theorem oddCount_le_card (d : A → ℕ) : oddCount d ≤ Fintype.card A := by
  unfold oddCount
  calc
    ∑ a, d a % 2 ≤ ∑ _ : A, 1 :=
      Finset.sum_le_sum fun a _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    _ = Fintype.card A := by simp

theorem oddCount_mod (d : A → ℕ) : oddCount d % 2 = (∑ a, d a) % 2 :=
  (Finset.sum_nat_mod univ 2 d).symm

theorem parityFiller_sum (a₀ : A) (d : A → ℕ) (f : ℕ)
    (hf : Fintype.card A ≤ f) : ∑ a, parityFiller a₀ d f a = f := by
  have ho : oddCount d ≤ f := (oddCount_le_card d).trans hf
  simp only [parityFiller, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  exact Nat.add_sub_of_le ho

theorem parityFiller_le (a₀ : A) (d : A → ℕ) (f : ℕ)
    (hf : Fintype.card A ≤ f) (a : A) : parityFiller a₀ d f a ≤ f := by
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans_eq
    (parityFiller_sum a₀ d f hf)

theorem parityFiller_mod (a₀ : A) (d : A → ℕ) (f : ℕ)
    (hf : Fintype.card A ≤ f) (hp : (∑ a, d a) % 2 = f % 2) (a : A) :
    parityFiller a₀ d f a % 2 = d a % 2 := by
  have ho : oddCount d ≤ f := (oddCount_le_card d).trans hf
  have hm : oddCount d % 2 = f % 2 := (oddCount_mod d).trans hp
  have hd : (f - oddCount d) % 2 = 0 := by omega
  simp only [parityFiller]
  split_ifs
  · omega
  · omega

theorem exists_parity_filler (a₀ : A) (d : A → ℕ) (f : ℕ)
    (hf : Fintype.card A ≤ f) (hd : ∀ a, f ≤ d a)
    (hp : (∑ a, d a) % 2 = f % 2) :
    ∃ a l : A → ℕ, (∑ i, a i) = f ∧ (∀ i, a i ≤ f) ∧
      (∀ i, d i = a i + 2 * l i) := by
  refine ⟨parityFiller a₀ d f, fun i => (d i - parityFiller a₀ d f i) / 2,
    parityFiller_sum a₀ d f hf, parityFiller_le a₀ d f hf, ?_⟩
  intro i
  have hle := (parityFiller_le a₀ d f hf i).trans (hd i)
  have hm := parityFiller_mod a₀ d f hf hp i
  dsimp only
  omega

/-- Exact filler and diagonal counts for a residual with the required parity. -/
theorem exists_residual_pair_counts (a₀ : A) (k b : A → ℕ) (f m : ℕ)
    (hf : Fintype.card A ≤ f) (hkb : ∀ i, b i + f ≤ k i)
    (hs : (∑ i, k i) = (∑ i, b i) + f + 2 * m) :
    ∃ a l : A → ℕ, (∑ i, a i) = f ∧ (∑ i, l i) = m ∧
      (∀ i, a i ≤ f) ∧ (∀ i, k i = b i + a i + 2 * l i) := by
  let d : A → ℕ := fun i => k i - b i
  have hb : ∀ i, b i ≤ k i := fun i => (Nat.le_add_right _ _).trans (hkb i)
  have hd : ∀ i, f ≤ d i := fun i => by
    have h := hkb i
    dsimp [d]
    omega
  have hsum : (∑ i, d i) = f + 2 * m := by
    have he : (∑ i, b i) + ∑ i, d i = ∑ i, k i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hb i)
    omega
  have hp : (∑ i, d i) % 2 = f % 2 := by omega
  obtain ⟨a, l, ha, hfa, hdl⟩ := exists_parity_filler a₀ d f hf hd hp
  have hl : ∑ i, l i = m := by
    have he : (∑ i, d i) = (∑ i, a i) + 2 * ∑ i, l i := by
      simp only [hdl, Finset.sum_add_distrib, Finset.mul_sum]
    omega
  refine ⟨a, l, ha, hl, hfa, fun i => ?_⟩
  have h := hdl i
  have hb' := hb i
  dsimp [d] at h
  omega

end Extensions.RepetitionCountLaw
