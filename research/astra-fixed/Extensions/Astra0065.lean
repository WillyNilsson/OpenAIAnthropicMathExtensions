import Extensions.Astra0064

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def FibreGap {n : ℕ} (grow : ℕ → ℕ) (s : Finset (Fin n))
    (t : ℕ) (x : Fin n → ℕ) : Prop :=
  (∀ j ∈ s, grow t ≤ x j) ∧ (∀ j, j ∉ s → x j ≤ t)

def FibreSplice {X C : Type} {n : ℕ}
    (R : X → (Fin n → ℕ) → Prop) (start : X → ℕ) (grow : ℕ → ℕ)
    (color : Finset (Fin n) → (Fin n → ℕ) → C) : Prop :=
  ∀ b x, R b x → ∀ t, start b ≤ t → ∀ s, FibreGap grow s t x →
    ∀ y, (∀ j ∈ s, grow t ≤ y j) → color s x = color s y →
      R b (fun j => if j ∈ s then y j else x j)

theorem fibreGap_uniform {X C : Type} [Finite C] {n : ℕ}
    {R : X → (Fin n → ℕ) → Prop} {start : X → ℕ} {grow : ℕ → ℕ}
    {color : Finset (Fin n) → (Fin n → ℕ) → C}
    (hg : ∀ t, t ≤ grow t)
    (hf : ∀ b, {x | R b x}.Finite)
    (hs : FibreSplice R start grow color) :
    ∃ K : ℕ, ∀ b x, R b x → ∀ t, start b ≤ t →
      ∀ s, s.Nonempty → FibreGap grow s t x → t ≤ K := by
  have bound (p : Finset (Fin n) × C) :
      ∃ k : ℕ, ∀ b x, R b x → ∀ t, start b ≤ t →
        p.1.Nonempty → FibreGap grow p.1 t x →
        color p.1 x = p.2 → t ≤ k := by
    by_cases hu : ∃ b x t, R b x ∧ start b ≤ t ∧ p.1.Nonempty ∧
        FibreGap grow p.1 t x ∧ color p.1 x = p.2
    · obtain ⟨b,x,t,hx,ht,⟨j,hj⟩,hgap,hc⟩ := hu
      obtain ⟨m,hm⟩ := ((hf b).image (fun v => v j)).bddAbove
      refine ⟨grow t + m,fun _ y _ u _ _ hy hcy => ?_⟩
      by_cases h : u ≤ grow t
      · omega
      have hhigh (i : Fin n) (hi : i ∈ p.1) : grow t ≤ y i :=
        (Nat.le_of_not_ge h).trans ((hg u).trans (hy.1 i hi))
      let v := fun i => if i ∈ p.1 then y i else x i
      have hv : R b v :=
        hs b x hx t ht p.1 hgap y hhigh (hc.trans hcy.symm)
      have hvj : v j ≤ m := hm ⟨v,hv,rfl⟩
      have hyj : y j ≤ m := by simpa [v,hj] using hvj
      exact ((hg u).trans ((hy.1 j hj).trans hyj)).trans (Nat.le_add_left _ _)
    · refine ⟨0,fun b x hx t ht hn hgap hc => ?_⟩
      exact (hu ⟨b,x,t,hx,ht,hn,hgap,hc⟩).elim
  choose f hbound using bound
  obtain ⟨K,hK⟩ := (Set.finite_range f).bddAbove
  refine ⟨K,fun b x hx t ht s hn hgap => ?_⟩
  let p := (s,color s x)
  exact (hbound p b x hx t ht hn hgap rfl).trans (hK ⟨p,rfl⟩)

theorem fibreGap_iterate {n : ℕ} {grow : ℕ → ℕ}
    (hg : ∀ t, t ≤ grow t) (x : Fin n → ℕ) (a : ℕ)
    (h : ∀ t, a ≤ t → ∀ s : Finset (Fin n),
      s.Nonempty → ¬ FibreGap grow s t x) :
    ∀ j, x j ≤ grow^[n] a := by
  let high (t : ℕ) := Finset.univ.filter (fun j => t < x j)
  have mem (t : ℕ) (j : Fin n) : j ∈ high t ↔ t < x j := by
    simp [high]
  have aux (k t : ℕ) (ht : a ≤ t) (hc : (high t).card ≤ k) :
      ∀ j, x j ≤ grow^[k] t := by
    induction k generalizing t with
    | zero =>
      intro j
      change x j ≤ t
      by_contra hn
      have hp : 0 < (high t).card :=
        Finset.card_pos.mpr ⟨j,(mem t j).mpr (Nat.lt_of_not_ge hn)⟩
      omega
    | succ k ih =>
      have sub : high (grow t) ⊆ high t := by
        intro j hj
        exact (mem t j).mpr ((hg t).trans_lt ((mem _ j).mp hj))
      have hc' : (high (grow t)).card ≤ k := by
        by_cases hn : (high t).Nonempty
        · have strict : high (grow t) ⊂ high t := by
            refine ⟨sub,fun rev => ?_⟩
            apply h t ht (high t) hn
            constructor
            · intro j hj
              exact ((mem _ j).mp (rev hj)).le
            · intro j hj
              exact Nat.le_of_not_gt (fun hj' => hj ((mem t j).mpr hj'))
          have hlt := Finset.card_lt_card strict
          omega
        · have he : high (grow t) = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp
              (fun ⟨j,hj⟩ => hn ⟨j,sub hj⟩)
          simp [he]
      rw [Function.iterate_succ_apply]
      exact ih (grow t) (ht.trans (hg t)) hc'
  apply aux n a le_rfl
  simpa using Finset.card_le_univ (high a)

theorem fibreSplice_box {X C : Type} [Finite C] {n : ℕ}
    {R : X → (Fin n → ℕ) → Prop} {start : X → ℕ} {grow : ℕ → ℕ}
    {color : Finset (Fin n) → (Fin n → ℕ) → C}
    (hg : ∀ t, t ≤ grow t)
    (hf : ∀ b, {x | R b x}.Finite)
    (hs : FibreSplice R start grow color) :
    ∃ K : ℕ, ∀ b x, R b x →
      ∀ j, x j ≤ grow^[n] (start b + K + 1) := by
  obtain ⟨K,hK⟩ := fibreGap_uniform hg hf hs
  refine ⟨K,fun b x hx => fibreGap_iterate hg x _ ?_⟩
  intro t ht s hn hgap
  have hb := hK b x hx t (by omega) s hn hgap
  omega

end
end FixedQuery.Astra
