import Extensions.Astra0062

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def ttBelow (u v : List Bool) : Prop :=
  u.length = v.length ∧
    ∀ i : ℕ, u.getD i true = false → v.getD i true = false

theorem ttBelow.refl (u : List Bool) : ttBelow u u :=
  ⟨rfl,fun _ h => h⟩

theorem ttBelow.strict {u v : List Bool} (h : ttBelow u v) :
    u = v ∨ u.count false < v.count false := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Or.inl rfl
    | cons b v => simp [ttBelow] at h
  | cons a u ih =>
    cases v with
    | nil => simp [ttBelow] at h
    | cons b v =>
      have hh : a = false → b = false := by
        simpa [List.getD_eq_getElem?_getD] using h.2 0
      have ht : ttBelow u v := by
        refine ⟨Nat.succ.inj h.1,fun i => ?_⟩
        simpa [List.getD_eq_getElem?_getD] using h.2 (i+1)
      rcases ih ht with rfl | hk
      · cases a <;> cases b <;> simp at hh ⊢
      · right
        cases a <;> cases b <;> simp at hh ⊢ <;> omega

theorem ttCount_computable :
    Computable (fun l : List Bool => l.count false) := by
  let step (l : List Bool) (p : ℕ × ℕ) :=
    cond (l.getD p.1 true) p.2 (p.2+1)
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact Computable.cond
      ((Primrec.list_getD true).to_comp.comp fst (fst.comp snd))
      (snd.comp snd) (Primrec.succ.to_comp.comp (snd.comp snd))
  refine (Computable.nat_rec list_length (const 0) hs).of_eq fun l => ?_
  have loop (n : ℕ) (hn : n ≤ l.length) :
      Nat.rec (motive := fun _ => ℕ) 0 (fun i a => step l (i,a)) n =
        (l.take n).count false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have ht : n < l.length := hn
      change step l (n,Nat.rec (motive := fun _ => ℕ) 0
        (fun i a => step l (i,a)) n) = _
      rw [ih ht.le,List.take_succ_eq_append_getElem ht,List.count_append]
      cases he : l[n] <;>
        simp [step,List.getD_eq_getElem?_getD,ht,he]
  simpa using loop l.length le_rfl

def ttGuess (w : ℕ) : List Bool :=
  (Encodable.decode w.unpair.1).getD []

theorem ttGuess_computable : Computable ttGuess :=
  (Computable.decode.comp (fst.comp unpair)).option_getD (const [])

def ttCheck (q : ℕ → List ℕ) (p : ℕ × ℕ) (t : ℕ) : Bool :=
  decide ((ttGuess p.2).length = (q p.1).length) &&
    cond ((ttGuess p.2).getD t.unpair.1 true) true
      (!(Runs.haltTest
        (Jump.decodeCode ((q p.1).getD t.unpair.1 0),p.2.unpair.2) t.unpair.2))

theorem ttCheck_computable {q : ℕ → List ℕ} (hq : Computable q) :
    Computable₂ (ttCheck q) := by
  apply Computable₂.mk
  have hl : Computable (fun p : (ℕ × ℕ) × ℕ => q p.1.1) :=
    hq.comp (fst.comp fst)
  have hw : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.2) := snd.comp fst
  have hg := ttGuess_computable.comp hw
  have hi : Computable (fun p : (ℕ × ℕ) × ℕ => p.2.unpair.1) :=
    fst.comp (unpair.comp snd)
  have hc := Jump.decodeCode_computable.comp
    ((Primrec.list_getD 0).to_comp.comp hl hi)
  exact Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp (list_length.comp hg) (list_length.comp hl))
    (Computable.cond ((Primrec.list_getD true).to_comp.comp hg hi) (const true)
      (Primrec.not.to_comp.comp (Runs.haltTest_computable.comp
        (hc.pair (snd.comp (unpair.comp hw))) (snd.comp (unpair.comp snd)))))

theorem ttCheck_pair (q : ℕ → List ℕ) (z w i t : ℕ) :
    ttCheck q (z,w) (Nat.pair i t) = true ↔
      (ttGuess w).length = (q z).length ∧
      ((ttGuess w).getD i true = false →
        Runs.haltTest (Jump.decodeCode ((q z).getD i 0),w.unpair.2) t = false) := by
  simp only [ttCheck,Nat.unpair_pair]
  cases (ttGuess w).getD i true <;> simp

theorem ttFinite_bound (l : List ℕ) :
    ∃ b : ℕ, ∀ e ∈ l, Tarski.infBit e = false →
      ∀ n ≥ b, ∀ t, Runs.haltTest (Jump.decodeCode e,n) t = false := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons e l ih =>
    obtain ⟨b,hb⟩ := ih
    by_cases he : Tarski.infBit e = false
    · have hn : ¬ Runs.InfDomain (Jump.decodeCode e) := by
        intro h
        have := (Tarski.infBit_iff e).mpr h
        simp [he] at this
      rw [Runs.inf_iff_piTwo] at hn
      obtain ⟨a,ha⟩ := not_forall.mp hn
      refine ⟨max a b,fun j hj hf n hge t => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [← Bool.not_eq_true]
        intro ht
        apply ha
        refine ⟨t,?_⟩
        simp only [Runs.haltTest,Bool.and_eq_true,decide_eq_true_iff] at ht ⊢
        exact ⟨((le_max_left a b).trans hge).trans ht.1,ht.2⟩
      · exact hb j hj hf n ((le_max_right _ _).trans hge) t
    · refine ⟨b,fun j hj hf => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (he hf).elim
      · exact hb j hj hf

theorem ttGuess_spec (q : ℕ → List ℕ) (z : ℕ) (l : List Bool) :
    (∃ w, ttGuess w = l ∧ ∀ t, ttCheck q (z,w) t = true) ↔
      ttBelow l ((q z).map Tarski.infBit) := by
  constructor
  · rintro ⟨w,rfl,hw⟩
    have h (i t : ℕ) := (ttCheck_pair q z w i t).mp (hw (Nat.pair i t))
    have hl := (h 0 0).1
    refine ⟨by rw [List.length_map,hl],fun i hi => ?_⟩
    have hit : i < (q z).length := by
      by_contra hn
      have hge : (ttGuess w).length ≤ i := by omega
      simp [List.getD_eq_getElem?_getD,hge] at hi
    have hf : Tarski.infBit ((q z).getD i 0) = false := by
      rw [← Bool.not_eq_true,Tarski.infBit_iff,Runs.inf_iff_piTwo]
      intro hinf
      obtain ⟨t,ht⟩ := hinf w.unpair.2
      rw [(h i t).2 hi] at ht
      contradiction
    simpa [List.getD_eq_getElem?_getD,hit] using hf
  · rintro ⟨hl,hsub⟩
    rw [List.length_map] at hl
    obtain ⟨b,hb⟩ := ttFinite_bound (q z)
    let w := Nat.pair (Encodable.encode l) b
    have he : ttGuess w = l := by simp [ttGuess,w,Encodable.encodek]
    refine ⟨w,he,fun t => ?_⟩
    rw [← Nat.pair_unpair t,ttCheck_pair,he]
    refine ⟨hl,fun hi => ?_⟩
    have hit : t.unpair.1 < (q z).length := by
      by_contra hn
      have hge : l.length ≤ t.unpair.1 := by omega
      simp [List.getD_eq_getElem?_getD,hge] at hi
    have hf : Tarski.infBit ((q z)[t.unpair.1]) = false := by
      simpa [List.getD_eq_getElem?_getD,hit] using hsub _ hi
    simpa [w,List.getD_eq_getElem?_getD,hit] using
      hb _ (List.getElem_mem hit) hf b le_rfl t.unpair.2

end
end FixedQuery.Astra
