import Extensions.Astra0063

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def ttAlternate (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun _ b => !b) n

theorem ttAlternate_succ (n : ℕ) :
    ttAlternate (n+1) = !(ttAlternate n) := rfl

theorem ttAlternate_computable : Computable ttAlternate := by
  let step (_ : ℕ) (p : ℕ × Bool) := !p.2
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact Primrec.not.to_comp.comp (snd.comp snd)
  exact Computable.nat_rec Computable.id (const true) hs

def ttParity (l : List Bool) : Bool :=
  ttAlternate (l.count false)

theorem ttParity_computable : Computable ttParity :=
  ttAlternate_computable.comp ttCount_computable

theorem ttThreshold_count (m r : ℕ) :
    ((List.range m).map fun i => decide (r ≤ i)).count false = min m r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.count_append,ih]
    by_cases h : r ≤ m <;> simp [h] <;> omega

theorem ttParity_threshold (m r : ℕ) (h : r ≤ m) :
    ttParity ((List.range m).map fun i => decide (r ≤ i)) =
      ttAlternate r := by
  rw [ttParity,ttThreshold_count,min_eq_right h]

def ttShift (n : ℕ) (b : Bool) : ℕ :=
  cond (decide (ttAlternate n = b)) (n+1) n

theorem ttShift_computable : Computable₂ ttShift := by
  apply Computable₂.mk
  exact Computable.cond
    (Primrec.eq.decide.to_comp.comp (ttAlternate_computable.comp fst) snd)
    (Primrec.succ.to_comp.comp fst) fst

theorem ttShift_spec (n : ℕ) (b : Bool) :
    n ≤ ttShift n b ∧ ttShift n b ≤ n+1 ∧
      ttAlternate (ttShift n b) = !b := by
  unfold ttShift
  cases h : ttAlternate n <;> cases b <;> simp [ttAlternate_succ,h]

theorem ttDiagRule_column (k : ℕ → ℕ) {count : ℕ → ℕ}
    (h : TTProfile Tarski.infBit
      (ttDiagRule (fun z => k z+1) ttParity) count) :
    ∃ e : ℕ, ∀ z : ℕ, z.unpair.1 = e → k z < count z := by
  obtain ⟨q,hq,hlen,accept,ha,ok⟩ := h
  let score (p : ℕ × ℕ) :=
    ttShift ((ttGuess p.2).count false) (accept p.1 (ttGuess p.2))
  have hs : Computable score :=
    ttShift_computable.comp
      (ttCount_computable.comp (ttGuess_computable.comp snd))
      (ha.comp fst (ttGuess_computable.comp snd))
  obtain ⟨e,he⟩ := ttDiagRule_rank (fun z => k z+1) ttParity
    hs (ttCheck_computable hq)
  refine ⟨e,fun z hz => ?_⟩
  by_contra hn
  have hk : count z ≤ k z := Nat.le_of_not_gt hn
  let l := (q z).map Tarski.infBit
  let r := ttShift (l.count false) (accept z l)
  have small (u : List Bool) : u.count false ≤ u.length := by
    induction u with
    | nil => simp
    | cons b u ih => cases b <;> simp <;> omega
  have hl : l.length = count z := (List.length_map _).trans (hlen z)
  have hr : r ≤ k z+1 := by
    have hb : r ≤ l.count false+1 := (ttShift_spec _ _).2.1
    have hc := small l
    omega
  have upper (w : ℕ) (hw : ∀ t, ttCheck q (z,w) t = true) :
      score (z,w) ≤ r := by
    have hb : ttBelow (ttGuess w) l :=
      (ttGuess_spec q z (ttGuess w)).mp ⟨w,rfl,hw⟩
    change ttShift ((ttGuess w).count false) (accept z (ttGuess w)) ≤
      ttShift (l.count false) (accept z l)
    rcases hb.strict with hwl | hlt
    · rw [hwl]
    · exact le_trans (ttShift_spec _ _).2.1
        (le_trans (Nat.succ_le_of_lt hlt) (ttShift_spec _ _).1)
  have hit : ∃ w, (∀ t, ttCheck q (z,w) t = true) ∧ score (z,w) = r := by
    obtain ⟨w,hw,ht⟩ := (ttGuess_spec q z l).mpr (ttBelow.refl l)
    refine ⟨w,ht,?_⟩
    simp only [score,hw,r]
  have hd := he z hz r upper hit
  rw [ttParity_threshold _ _ hr] at hd
  have hf : ttAlternate r = !(accept z l) := (ttShift_spec _ _).2.2
  rw [hf] at hd
  have contra : accept z l = true ↔ Bool.not (accept z l) = true :=
    (ok z).symm.trans hd
  cases hbit : accept z l <;> simp [hbit] at contra

theorem tt_query_hierarchy {k : ℕ → ℕ} (hk : Computable k) :
    ∃ P : ℕ → Prop, TTProfile Tarski.infBit P (fun z => k z+1) ∧
      ∀ count : ℕ → ℕ, TTProfile Tarski.infBit P count →
        ∃ e : ℕ, ∀ z : ℕ, z.unpair.1 = e → k z < count z :=
  ⟨ttDiagRule (fun z => k z+1) ttParity,
    ttDiagRule_profile (Primrec.succ.to_comp.comp hk) ttParity_computable,
    fun _ h => ttDiagRule_column k h⟩

theorem tt_sentence_query_unbounded (B : ℕ) (hB : 2 ≤ B)
    {count : ℕ → ℕ}
    (h : TTProfile Tarski.infBit (fun z => Tarski.sat B z 0) count)
    (k : ℕ) : ∃ z, k < count z := by
  obtain ⟨P,hp,hard⟩ := tt_query_hierarchy (k := fun _ => k) (const k)
  obtain ⟨g,hg,he⟩ := Tarski.table_hardness B hB
    ((ttBit_inf_iff P).mp ⟨_,hp⟩)
  obtain ⟨q,hq,hlen,a,ha,ok⟩ := h
  have hr : TTProfile Tarski.infBit P (fun z => count (g z)) := by
    refine ⟨fun z => q (g z),hq.comp hg,fun z => hlen (g z),
      fun z => a (g z),?_,fun z => (he z 0).symm.trans (ok (g z))⟩
    apply Computable₂.mk
    exact ha.comp (hg.comp fst) snd
  obtain ⟨e,hh⟩ := hard _ hr
  exact ⟨g (Nat.pair e 0),hh (Nat.pair e 0) (by simp)⟩

end
end FixedQuery.Astra
