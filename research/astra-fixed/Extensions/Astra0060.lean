import Extensions.Astra0059

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def TTProfile (bit : ℕ → Bool) (P : ℕ → Prop) (count : ℕ → ℕ) : Prop :=
  ∃ q : ℕ → List ℕ, Computable q ∧ (∀ z, (q z).length = count z) ∧
    ∃ accept : ℕ → List Bool → Bool, Computable₂ accept ∧
      ∀ z, P z ↔ accept z ((q z).map bit) = true

def TTBit (bit : ℕ → Bool) (P : ℕ → Prop) : Prop :=
  ∃ count : ℕ → ℕ, TTProfile bit P count

theorem tt_list_map {X Y : Type} [Primcodable X] [Primcodable Y]
    (d : X) {f : X → Y} (hf : Computable f) :
    Computable (fun l : List X => l.map f) := by
  let step (l : List X) (p : ℕ × List Y) :=
    p.2 ++ [f (l.getD p.1 d)]
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact Primrec.list_append.to_comp.comp (snd.comp snd)
      (Primrec.list_cons.to_comp.comp
        (hf.comp ((Primrec.list_getD d).to_comp.comp fst (fst.comp snd)))
        (const []))
  refine (Computable.nat_rec list_length (const []) hs).of_eq fun l => ?_
  have loop (n : ℕ) (hn : n ≤ l.length) :
      Nat.rec (motive := fun _ => List Y) []
        (fun i acc => step l (i,acc)) n = (l.take n).map f := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have ht : n < l.length := hn
      change (Nat.rec (motive := fun _ => List Y) []
        (fun i acc => step l (i,acc)) n) ++ [f (l.getD n d)] = _
      rw [ih ht.le,List.take_succ_eq_append_getElem ht,List.map_append]
      simp [List.getD_eq_getElem?_getD,ht]
  simpa using loop l.length le_rfl

theorem TTProfile.count_computable {bit : ℕ → Bool} {P : ℕ → Prop}
    {count : ℕ → ℕ} (h : TTProfile bit P count) :
    Computable count := by
  obtain ⟨q,hq,hlen,_⟩ := h
  exact (list_length.comp hq).of_eq hlen

theorem TTProfile.complement {A D : ℕ → Bool} {P : ℕ → Prop}
    {count g : ℕ → ℕ} (h : TTProfile A P count)
    (hg : Computable g) (he : ∀ i, A i = !(D (g i))) :
    TTProfile D P count := by
  obtain ⟨q,hq,hlen,accept,ha,ok⟩ := h
  refine ⟨fun z => (q z).map g,(tt_list_map 0 hg).comp hq,
    fun z => (List.length_map _).trans (hlen z),
    fun z w => accept z (w.map Bool.not),?_,?_⟩
  · apply Computable₂.mk
    exact ha.comp fst ((tt_list_map false Primrec.not.to_comp).comp snd)
  · intro z
    have eq : (q z).map A = (((q z).map g).map D).map Bool.not := by
      simp only [List.map_map]
      exact congrArg (fun f : ℕ → Bool => (q z).map f) (funext he)
    rw [ok z,eq]

theorem ttBit_inf_iff (P : ℕ → Prop) :
    TTBit Tarski.infBit P ↔ Tarski.TTInf P := by
  constructor
  · rintro ⟨_,q,hq,_,a,ha,h⟩
    exact ⟨q,hq,a,ha,h⟩
  · rintro ⟨q,hq,a,ha,h⟩
    exact ⟨fun z => (q z).length,q,hq,fun _ => rfl,a,ha,h⟩

theorem tt_inf_classification (B : ℕ) (hB : 2 ≤ B) (P : ℕ → Prop) :
    Tarski.TTInf P ↔
      ∃ g : ℕ → ℕ, Computable g ∧ ∀ z x, Tarski.sat B (g z) x ↔ P z := by
  constructor
  · exact Tarski.table_hardness B hB
  · rintro ⟨g,hg,he⟩
    obtain ⟨q,hq,accept,ha,ok⟩ := tt_upper B hB
    refine ⟨fun z => q (g z),hq.comp hg,fun z => accept (g z),?_,?_⟩
    · apply Computable₂.mk
      exact ha.comp (hg.comp fst) snd
    · intro z
      exact (he z 0).symm.trans (ok (g z))

def InfComplementMaps (J : ℕ → Prop) : Prop :=
  (∃ a : ℕ → ℕ, Computable a ∧
    ∀ e, Runs.InfDomain (Jump.decodeCode e) ↔ ¬ J (a e)) ∧
  (∃ b : ℕ → ℕ, Computable b ∧
    ∀ e, J e ↔ ¬ Runs.InfDomain (Jump.decodeCode (b e)))

theorem tt_jump_profile {J : ℕ → Prop} (hJ : InfComplementMaps J)
    (P : ℕ → Prop) (count : ℕ → ℕ) :
    TTProfile Tarski.infBit P count ↔
      TTProfile (fun e => decide (J e)) P count := by
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := hJ
  constructor
  · intro h
    refine h.complement ha (fun i => ?_)
    rw [Bool.eq_iff_iff,Tarski.infBit_iff,Bool.not_eq_true',
      ← Bool.not_eq_true,decide_eq_true_iff]
    exact ea i
  · intro h
    refine h.complement hb (fun i => ?_)
    rw [Bool.eq_iff_iff,decide_eq_true_iff,Bool.not_eq_true',
      ← Bool.not_eq_true,Tarski.infBit_iff]
    exact eb i

theorem tt_jump_iff_inf {J : ℕ → Prop} (hJ : InfComplementMaps J)
    (P : ℕ → Prop) :
    TTBit (fun e => decide (J e)) P ↔ Tarski.TTInf P := by
  rw [← ttBit_inf_iff]
  exact exists_congr fun count => (tt_jump_profile hJ P count).symm

theorem tt_jump_classification (B : ℕ) (hB : 2 ≤ B)
    {J : ℕ → Prop} (hJ : InfComplementMaps J) :
    TTBit (fun e => decide (J e)) (fun z => Tarski.sat B z 0) ∧
    ∀ P : ℕ → Prop, TTBit (fun e => decide (J e)) P ↔
      ∃ g : ℕ → ℕ, Computable g ∧ ∀ z x, Tarski.sat B (g z) x ↔ P z :=
  ⟨(tt_jump_iff_inf hJ _).mpr (tt_upper B hB),
    fun P => (tt_jump_iff_inf hJ P).trans (tt_inf_classification B hB P)⟩

end
end FixedQuery.Astra
