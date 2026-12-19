import Extensions.Astra0030

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {R J β : Type} {n B : ℕ}

def lineFiber (B : ℕ) (M : R → Fin n → ℤ) (col : J → Fin n)
    (a : R → ℤ) : Set (Fin n → ℕ) :=
  {x | (∀ i, (∑ j, M i j * (x j : ℤ)) = a i) ∧
    ∀ k, ∃ t : ℕ, x (col k) = t * B ^ t}

theorem line_system_readings (M : R → Fin n → ℤ) (col : J → Fin n)
    (a : R → ℤ) (y : Option J → ℕ) (x : Fin n → ℕ) :
    lineSystem M col (lineEnv B a y) (fun j => (x j : ℤ)) ↔
      (∀ i, (∑ j, M i j * (x j : ℤ)) = a i) ∧
      (∀ k, x (col k) = y (some k) * B ^ y (some k)) ∧
      y none * B ^ y none ≤ ∑ j, x j := by
  unfold lineSystem
  refine and_congr Iff.rfl (and_congr (forall_congr' fun k => ?_) ?_)
  · change (x (col k) : ℤ) =
      ((y (some k) * B ^ y (some k) : ℕ) : ℤ) ↔ _
    omega
  · change ((y none * B ^ y none : ℕ) : ℤ) ≤ (∑ j, (x j : ℤ)) ↔ _
    rw [← Nat.cast_sum]
    omega

theorem line_probe_finite [Fintype J] (hB : 2 ≤ B)
    (M : R → Fin n → ℤ) (col : J → Fin n) (a : R → ℤ)
    (hf : (lineFiber B M col a).Finite) :
    {y : Option J → ℕ | ∃ x : Fin n → ℕ,
      lineSystem M col (lineEnv B a y) (fun j => (x j : ℤ))}.Finite := by
  obtain ⟨L,hL⟩ := (hf.image (fun x => ∑ j, x j)).bddAbove
  let forget (z : Option J → Fin (L+1)) (i : Option J) := (z i).val
  refine (Set.finite_range forget).subset ?_
  rintro y ⟨x,hx⟩
  obtain ⟨he,hr,hp⟩ := (line_system_readings M col a y x).mp hx
  have hx' : x ∈ lineFiber B M col a :=
    ⟨he,fun k => ⟨y (some k),hr k⟩⟩
  have hs : (∑ j, x j) ≤ L := hL ⟨x,hx',rfl⟩
  have hy (i : Option J) : y i ≤ L := by
    refine (Nat.le_mul_of_pos_right (y i)
      (Nat.pow_pos (by omega : 0 < B) (n := y i))).trans (le_trans ?_ hs)
    cases i with
    | none => exact hp
    | some k =>
      rw [← hr k]
      exact Finset.single_le_sum (f := x) (fun j _ => Nat.zero_le (x j))
        (Finset.mem_univ (col k))
  exact ⟨fun i => ⟨y i,Nat.lt_succ_of_le (hy i)⟩,rfl⟩

def lineBox (B d C k : ℕ) : ℕ :=
  ((k+C) * 2 ^ d) * B ^ ((k+C) * 2 ^ d)

theorem line_fiber_bound [Fintype R] [Fintype J] (hB : 2 ≤ B)
    (M : R → Fin n → ℤ) (col : J → Fin n)
    (a : β → R → ℤ) (cost : β → ℕ)
    (ha : ∀ b i, (a b i).natAbs ≤ B ^ cost b)
    (hf : ∀ b, (lineFiber B M col (a b)).Finite) :
    ∃ C, ∀ b x, x ∈ lineFiber B M col (a b) →
      (∑ j, x j) < lineBox B (Fintype.card (Option J)) C (cost b) := by
  obtain ⟨C,hC⟩ := line_stable_index_bound hB
    (line_stable_projection hB M col) a cost ha
    (fun b => line_probe_finite hB M col (a b) (hf b))
  refine ⟨C,?_⟩
  intro b x hx
  obtain ⟨he,hr⟩ := hx
  choose z hz using hr
  let N := (cost b + C) * 2 ^ Fintype.card (Option J)
  let y : Option J → ℕ := fun i => Option.elim i N z
  by_contra hn
  have hs : N * B ^ N ≤ ∑ j, x j := le_of_not_gt hn
  have hp : lineSystem M col (lineEnv B (a b) y) (fun j => (x j : ℤ)) :=
    (line_system_readings M col (a b) y x).mpr ⟨he,hz,hs⟩
  exact (Nat.lt_irrefl N) (hC b y ⟨x,hp⟩ none)

theorem line_nat_le_power (hB : 2 ≤ B) (k : ℕ) : k + 1 ≤ B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul ih hB
    omega

theorem affine_fiber_bound [Fintype R] [Fintype J] (hB : 2 ≤ B)
    (M : R → Fin n → ℤ) (col : J → Fin n) (u v : R → ℤ)
    (cost : ℕ → ℕ) (hc : ∀ b, b ≤ B ^ cost b)
    (hf : ∀ b : ℕ, (lineFiber B M col
      (fun i => u i + (b : ℤ) * v i)).Finite) :
    ∃ C, ∀ (b : ℕ) x,
      x ∈ lineFiber B M col (fun i => u i + (b : ℤ) * v i) →
      (∑ j, x j) < lineBox B (Fintype.card (Option J)) C (cost b) := by
  obtain ⟨D,hD⟩ := (Set.finite_range
    (fun i => (u i).natAbs + (v i).natAbs)).bddAbove
  have ha (b : ℕ) (i : R) :
      (u i + (b : ℤ) * v i).natAbs ≤ B ^ (cost b + D) := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
    have hi : (u i).natAbs + (v i).natAbs ≤ D := hD ⟨i,rfl⟩
    calc
      _ ≤ B ^ cost b * (u i).natAbs + B ^ cost b * (v i).natAbs :=
        Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
          (Nat.mul_le_mul_right _ (hc b))
      _ = B ^ cost b * ((u i).natAbs + (v i).natAbs) := (Nat.mul_add _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (hi.trans
        ((Nat.le_succ D).trans (line_nat_le_power hB D)))
  obtain ⟨C,hC⟩ := line_fiber_bound hB M col
    (fun (b : ℕ) i => u i + (b : ℤ) * v i) (fun b => cost b + D) ha hf
  refine ⟨D+C,fun b x hx => ?_⟩
  simpa only [lineBox,Nat.add_assoc] using hC b x hx

end
end FixedQuery.Astra
