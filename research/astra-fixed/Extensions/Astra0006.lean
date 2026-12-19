import Extensions.Astra0005

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {X Q : Type} [Primcodable X] [Primcodable Q] [DecidableEq Q]

theorem agePush_computable {L : X → List Q} {b : X → Q}
    (hL : Computable L) (hb : Computable b) :
    Computable (fun x => agePush (L x) (b x)) := by
  let test (x : X) (i : ℕ) := decide ((L x)[i]? = some (b x))
  have ht : Computable₂ test := by
    apply Computable₂.mk
    exact Primrec.eq.decide.to_comp.comp
      (Computable.list_getElem?.comp (hL.comp fst) snd)
      (option_some.comp (hb.comp fst))
  have hm (x : X) :
      (List.range (L x).length).any (test x) = true ↔ b x ∈ L x := by
    simp only [List.any_eq_true, List.mem_range, test, decide_eq_true_iff]
    constructor
    · rintro ⟨i,_,hi⟩
      exact List.mem_of_getElem? hi
    · intro h
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
      exact ⟨i,hi,(List.getElem?_eq_getElem hi).trans (congrArg some he)⟩
  have ha := Primrec.list_append.to_comp.comp hL
    (Primrec.list_cons.to_comp.comp hb (const []))
  refine ((range_any_computable (list_length.comp hL) ht).cond hL ha).of_eq
    fun x => ?_
  by_cases h : b x ∈ L x
  · simp [agePush,h,(hm x).mpr h]
  · have hf : (List.range (L x).length).any (test x) = false := by
      rw [← Bool.not_eq_true, hm]
      exact h
    simp [agePush,h,hf]

theorem ageNext_computable {d : X → Q → Q} {b : X → Q} {L : X → List Q}
    (hd : Computable₂ d) (hb : Computable b) (hL : Computable L) :
    Computable (fun x => ageNext (d x) (b x) (L x)) := by
  let step (x : X) (p : ℕ × List Q) :=
    agePush p.2 (d x ((L x).getD p.1 (b x)))
  have hs : Computable₂ step := by
    apply Computable₂.mk
    have hg : Computable (fun p : X × (ℕ × List Q) =>
        (L p.1).getD p.2.1 (b p.1)) := by
      simp only [List.getD_eq_getElem?_getD]
      exact (Computable.list_getElem?.comp (hL.comp fst)
        (fst.comp snd)).option_getD (hb.comp fst)
    exact agePush_computable (snd.comp snd) (hd.comp fst hg)
  have hc := Computable.nat_rec (list_length.comp hL) (const ([] : List Q)) hs
  refine (agePush_computable hc hb).of_eq fun x => ?_
  have h (n : ℕ) (hn : n ≤ (L x).length) :
      Nat.rec (motive := fun _ => List Q) [] (fun k A => step x (k,A)) n =
        (((L x).take n).map (d x)).foldl agePush [] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have ht : n < (L x).length := hn
      rw [List.take_succ_eq_append_getElem ht]
      simp only [step, ih ht.le, List.map_append, List.map_cons, List.map_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getD_eq_getElem?_getD, ht]
  simpa only [List.take_length, ageNext, List.foldl_append, List.foldl_cons,
    List.foldl_nil] using congrArg (fun A => agePush A (b x)) (h _ (Nat.le_refl _))

def ageLift (d mark : Q → Q) (p : Q × List Q) : Q × List Q :=
  (d p.1, ageNext d (mark p.1) p.2)

theorem ageLift_computable {d mark : X → Q → Q}
    (hd : Computable₂ d) (hm : Computable₂ mark) :
    Computable₂ (fun x => ageLift (d x) (mark x)) := by
  apply Computable₂.mk
  exact (hd.comp fst (fst.comp snd)).pair
    (ageNext_computable (d := fun p : X × (Q × List Q) => d p.1)
      (hd.comp (fst.comp fst) snd) (hm.comp fst (fst.comp snd)) (snd.comp snd))

def ageLists (δ : ℕ → Q → Q) (born : ℕ → Q) : ℕ → List Q :=
  Runs.run (fun t => ageNext (δ t) (born t)) (0,[])

theorem ageLists_computable {D : X × ℕ → Q → Q} {born : X → ℕ → Q}
    (hd : Computable₂ D) (hb : Computable₂ born) :
    Computable₂ (fun x => ageLists (fun t => D (x,t)) (born x)) := by
  let next (p : X × ℕ) := ageNext (D p) (born p.1 p.2)
  have hs : Computable₂ next := by
    apply Computable₂.mk
    exact ageNext_computable (d := fun p : (X × ℕ) × List Q => D p.1)
      (hd.comp (fst.comp fst) snd) (hb.comp (fst.comp fst) (snd.comp fst)) snd
  apply Computable₂.mk
  exact Runs.run_family hs fst (const (0,[])) snd

theorem ttInf_of_ageBirths {D : ℕ × ℕ → Q → Q} {born : ℕ → ℕ → Q}
    {v : ℕ → ℕ → ℕ → Q} {e : (ℕ × ℕ) × ℕ → Q → Bool}
    {w n : ℕ → ℕ} {rule : ℕ → List Bool → Bool}
    (hd : Computable₂ D) (hb : Computable₂ born) (he : Computable₂ e)
    (hw : Computable w) (hn : Computable n) (hr : Computable₂ rule)
    (birth : ∀ z k, v z k (k+1) = born z k)
    (path : ∀ z k t, k < t → v z k (t+1) = D (z,t) (v z k t))
    (width : ∀ z, AgeWidth (v z) (w z)) :
    Tarski.TTInf (fun z => ∃ k,
      rule z (eventBits (n z) (fun j t => e ((z,t),j) (v z k t))) = true) := by
  refine ttInf_of_ageHistory (born := born) hd (ageLists_computable hd hb)
    he hw hn hr (fun z => ?_) width
  exact ⟨rfl,fun t => Runs.run_next
    (fun i => ageNext (D (z,i)) (born z i)) (0,[]) t (Nat.zero_le _),
    birth z,path z⟩

end
end FixedQuery.Astra
