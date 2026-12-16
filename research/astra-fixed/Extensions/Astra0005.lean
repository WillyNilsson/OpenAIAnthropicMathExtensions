import Extensions.Astra0004

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

theorem range_any_computable {n : X → ℕ} {f : X → ℕ → Bool}
    (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun x => (List.range (n x)).any (f x)) := by
  let step (x : X) (p : ℕ × Bool) := p.2 || f x p.1
  have hor : Computable (fun p : Bool × Bool => p.1 || p.2) :=
    (Primrec.dom_finite _).to_comp
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact hor.comp ((snd.comp snd).pair (hf.comp fst (fst.comp snd)))
  apply (Computable.nat_rec hn (const false) hs).of_eq
  intro x
  induction n x with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    exact congrArg (fun b => b || f x i) ih

theorem ageOption_map_computable {o : X → Option Y} {f : X → Y → Z}
    (ho : Computable o) (hf : Computable₂ f) :
    Computable (fun x => (o x).map (f x)) := by
  have hb : Computable (fun x => (o x).bind (fun y => some (f x y))) := by
    apply ho.option_bind
    apply Computable₂.mk
    exact option_some.comp hf
  exact hb.of_eq fun x => by cases o x <;> rfl

theorem ageCount_computable {w n : X → ℕ} (hw : Computable w) (hn : Computable n) :
    Computable (fun x => ageCount (w x) (n x)) := by
  have h := succ.comp (succ.comp (Primrec.nat_add.to_comp.comp hw hn))
  have hm := Primrec.nat_mul.to_comp.comp h h
  exact succ.comp (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hm h) h)

theorem ageRow_computable {n i : X → ℕ} {b : X → List Bool}
    (hn : Computable n) (hi : Computable i) (hb : Computable b) :
    Computable (fun x => ageRow (n x) (i x) (b x)) := by
  unfold ageRow
  apply range_map_computable hn
  apply Computable₂.mk
  exact (Primrec.list_getD false).to_comp.comp (hb.comp fst)
    (Primrec₂.natPair.to_comp.comp (hi.comp fst) (succ.comp (succ.comp snd)))

theorem ageRule_computable {w n : X → ℕ} {rule : X → List Bool → Bool}
    {b : X → List Bool} (hw : Computable w) (hn : Computable n)
    (hr : Computable₂ rule) (hb : Computable b) :
    Computable (fun x => ageRule (w x) (n x) (rule x) (b x)) := by
  have get (j : ℕ) :
      Computable (fun p : X × ℕ => (b p.1).getD (Nat.pair p.2 j) false) :=
    (Primrec.list_getD false).to_comp.comp (hb.comp fst)
      (Primrec₂.natPair.to_comp.comp snd (const j))
  have row : Computable (fun p : X × ℕ => ageRow (n p.1) p.2 (b p.1)) :=
    ageRow_computable (hn.comp fst) snd (hb.comp fst)
  unfold ageRule
  apply range_any_computable hw
  apply Computable₂.mk
  exact Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (get 0) (Primrec.not.to_comp.comp (get 1)))
    (hr.comp fst row)

variable {Q : Type} [Primcodable Q] [DecidableEq Q]

theorem ageChannel_computable {d : X → Q → Q} {L M : X → List Q}
    {e : X × ℕ → Q → Bool} {p : X → ℕ}
    (hd : Computable₂ d) (hL : Computable L) (hM : Computable M)
    (he : Computable₂ e) (hp : Computable p) :
    Computable (fun x => ageChannel (d x) (L x) (M x) (fun j => e (x,j)) (p x)) := by
  have hi := fst.comp (unpair.comp hp)
  have hj := snd.comp (unpair.comp hp)
  have hl := Computable.list_getElem?.comp hL hi
  have hm := Computable.list_getElem?.comp hM hi
  have occ := Primrec.option_isSome.to_comp.comp hl
  have adv := ageOption_map_computable hl hd
  have lost : Computable (fun x => ageLost (d x) (L x) (M x) (p x).unpair.1) := by
    refine (Primrec.and.to_comp.comp occ
      (Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp hm adv))).of_eq
        fun x => ?_
    rw [ageLost, Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  have child : Computable₂ (fun x => e (x,(p x).unpair.2 - 2)) := by
    apply Computable₂.mk
    exact he.comp (fst.pair (Primrec.nat_sub.to_comp.comp (hj.comp fst) (const 2))) snd
  have bit := (ageOption_map_computable hl child).option_getD (const false)
  exact (Primrec.eq.decide.to_comp.comp hj (const 0)).cond occ
    ((Primrec.eq.decide.to_comp.comp hj (const 1)).cond lost bit)

theorem ageQuestions_computable {D : X × ℕ → Q → Q} {L : X → ℕ → List Q}
    {e : (X × ℕ) × ℕ → Q → Bool}
    (hd : Computable₂ D) (hl : Computable₂ L) (he : Computable₂ e) :
    Computable₂ (fun p : X × ℕ =>
      ageQuestions (fun t => D (p.1,t)) (L p.1) (fun t j => e ((p.1,t),j)) p.2) := by
  apply Computable₂.mk
  have h : Computable (fun p : (X × ℕ) × ℕ => (p.1.1,p.2)) :=
    (fst.comp fst).pair snd
  exact ageChannel_computable
    (d := fun p : (X × ℕ) × ℕ => D (p.1.1,p.2))
    (e := fun q => e ((q.1.1.1,q.1.2),q.2))
    (hd.comp (h.comp fst) snd)
    (hl.comp (fst.comp fst) snd)
    (hl.comp (fst.comp fst) (succ.comp snd))
    (he.comp (((h.comp fst).pair snd).comp fst) snd)
    (snd.comp fst)

theorem ttInf_of_ageHistory {D : ℕ × ℕ → Q → Q} {born : ℕ → ℕ → Q}
    {L : ℕ → ℕ → List Q} {v : ℕ → ℕ → ℕ → Q}
    {e : (ℕ × ℕ) × ℕ → Q → Bool} {w n : ℕ → ℕ}
    {rule : ℕ → List Bool → Bool}
    (hd : Computable₂ D) (hl : Computable₂ L) (he : Computable₂ e)
    (hw : Computable w) (hn : Computable n) (hr : Computable₂ rule)
    (hist : ∀ z, AgeHistory (fun t => D (z,t)) (born z) (L z) (v z))
    (width : ∀ z, AgeWidth (v z) (w z)) :
    Tarski.TTInf (fun z => ∃ k,
      rule z (eventBits (n z) (fun j t => e ((z,t),j) (v z k t))) = true) := by
  have ha : Computable₂ (fun z => ageRule (w z) (n z) (rule z)) := by
    apply Computable₂.mk
    exact ageRule_computable (hw.comp fst) (hn.comp fst)
      (rule := fun p : ℕ × List Bool => rule p.1)
      (hr.comp (fst.comp fst) snd) snd
  exact ttInf_of_events (ageCount_computable hw hn)
    (ageQuestions_computable hd hl he) ha
    (fun z => age_muller (hist z) (width z) (fun t j => e ((z,t),j)) (n z) (rule z))

end
end FixedQuery.Astra
