import Extensions.Astra0026

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {ι β : Type}

theorem line_empty_band (x : ι → ℕ) (s : Finset ι) (a : ℕ) :
    ∃ t, a ≤ t ∧ t ≤ a * 2 ^ s.card ∧
      ∀ j ∈ s, x j < t ∨ 2 * t ≤ x j := by
  classical
  suffices h : ∀ k : ℕ, ∀ u : Finset ι, u.card ≤ k → ∀ b : ℕ,
      ∃ t, b ≤ t ∧ t ≤ b * 2 ^ k ∧
        ∀ j ∈ u, x j < t ∨ 2 * t ≤ x j from
    h s.card s le_rfl a
  intro k
  induction k with
  | zero =>
    intro u hu b
    have he : u = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨b,le_rfl,by simp,by simp [he]⟩
  | succ k ih =>
    intro u hu b
    by_cases h : ∀ j ∈ u, x j < b ∨ 2 * b ≤ x j
    · exact ⟨b,le_rfl,Nat.le_mul_of_pos_right b (by positivity),h⟩
    push Not at h
    obtain ⟨i,hi,_,hi'⟩ := h
    have hc : (u.erase i).card ≤ k := by
      rw [Finset.card_erase_of_mem hi]
      omega
    obtain ⟨t,ht,hb,hgap⟩ := ih (u.erase i) hc (2*b)
    refine ⟨t,by omega,hb.trans (by rw [pow_succ]; exact le_of_eq (by ring)),?_⟩
    intro j hj
    by_cases he : j = i
    · subst j
      left
      omega
    · exact hgap j (Finset.mem_erase.mpr ⟨he,hj⟩)

theorem line_uniform_cut {K : Type} [Finite K] (p : K → ℕ → Prop)
    (h : ∀ k, ∃ c, ∀ t, p k t → t < c) :
    ∃ c, ∀ k t, p k t → t < c := by
  choose f hf using h
  obtain ⟨M,hM⟩ := (Set.finite_range f).bddAbove
  exact ⟨M,fun k t ht => (hf k t ht).trans_le (hM ⟨k,rfl⟩)⟩

def LineGap (S : Finset ι) (t : ℕ) (x : ι → ℕ) : Prop :=
  (∀ i ∈ S, 2 * t ≤ x i) ∧ ∀ i ∉ S, x i < t

def LineTransport (P : β → (ι → ℕ) → Prop) (cost : β → ℕ) : Prop :=
  ∀ S : Finset ι, S.Nonempty →
    ∃ K : Type, Finite K ∧ ∃ key : (ι → ℕ) → K,
      ∀ b t x y, cost b ≤ t → LineGap S t x → P b x →
        (∀ i ∈ S, 2 * t ≤ y i) → key x = key y →
          P b (fun i => if i ∈ S then y i else x i)

theorem line_transport_cut (P : β → (ι → ℕ) → Prop) (cost : β → ℕ)
    (hf : ∀ b, {x | P b x}.Finite) (ht : LineTransport P cost)
    (S : Finset ι) (hS : S.Nonempty) :
    ∃ C : ℕ, ∀ b t x, cost b ≤ t → LineGap S t x → P b x → t < C := by
  obtain ⟨K,hK,key,hkey⟩ := ht S hS
  obtain ⟨i,hi⟩ := hS
  let active (k : K) (t : ℕ) :=
    ∃ b x, cost b ≤ t ∧ LineGap S t x ∧ P b x ∧ key x = k
  have hc : ∀ k, ∃ c, ∀ t, active k t → t < c := by
    intro k
    by_cases ha : ∃ t, active k t
    · obtain ⟨t₀,b₀,x₀,hb₀,hg₀,hp₀,hk₀⟩ := ha
      obtain ⟨M,hM⟩ := ((hf b₀).image (fun x => x i)).bddAbove
      refine ⟨M + t₀ + 1,?_⟩
      rintro t ⟨b,x,_,hg,_,hk⟩
      by_cases he : t₀ ≤ t
      · have hy : ∀ j ∈ S, 2 * t₀ ≤ x j :=
          fun j hj => (Nat.mul_le_mul_left 2 he).trans (hg.1 j hj)
        have hp := hkey b₀ t₀ x₀ x hb₀ hg₀ hp₀ hy (hk₀.trans hk.symm)
        have hm : x i ≤ M := by
          apply hM
          exact ⟨_,hp,by simp [hi]⟩
        have hlo := hg.1 i hi
        omega
      · omega
    · exact ⟨0,fun t h => (ha ⟨t,h⟩).elim⟩
  obtain ⟨C,hC⟩ := line_uniform_cut active hc
  exact ⟨C,fun b t x hb hg hp => hC (key x) t ⟨b,x,hb,hg,hp,rfl⟩⟩

theorem line_finite_index_bound [Fintype ι]
    (P : β → (ι → ℕ) → Prop) (cost : β → ℕ)
    (hf : ∀ b, {x | P b x}.Finite) (ht : LineTransport P cost) :
    ∃ C : ℕ, ∀ b x, P b x → ∀ i,
      x i < (cost b + C) * 2 ^ Fintype.card ι := by
  classical
  let active (S : Finset ι) (t : ℕ) :=
    S.Nonempty ∧ ∃ b x, cost b ≤ t ∧ LineGap S t x ∧ P b x
  have hc : ∀ S, ∃ c, ∀ t, active S t → t < c := by
    intro S
    by_cases hs : S.Nonempty
    · obtain ⟨c,hc⟩ := line_transport_cut P cost hf ht S hs
      refine ⟨c,?_⟩
      rintro t ⟨_,b,x,hb,hg,hp⟩
      exact hc b t x hb hg hp
    · exact ⟨0,fun _ h => (hs h.1).elim⟩
  obtain ⟨C,hC⟩ := line_uniform_cut active hc
  refine ⟨C,?_⟩
  intro b x hp i
  obtain ⟨t,ht₀,ht₁,hgap⟩ := line_empty_band x Finset.univ (cost b + C)
  rw [Finset.card_univ] at ht₁
  let S := Finset.univ.filter (fun j => 2 * t ≤ x j)
  have hm (j : ι) : j ∈ S ↔ 2 * t ≤ x j := by simp [S]
  have hg : LineGap S t x := by
    refine ⟨fun j hj => (hm j).mp hj,?_⟩
    intro j hj
    exact (hgap j (Finset.mem_univ j)).resolve_right (fun h => hj ((hm j).mpr h))
  have hs : i ∉ S := by
    intro hi
    have hlt := hC S t ⟨⟨i,hi⟩,b,x,by omega,hg,hp⟩
    omega
  exact (hg.2 i hs).trans_le ht₁

end
end FixedQuery.Astra
