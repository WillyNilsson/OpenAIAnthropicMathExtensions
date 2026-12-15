import FixedQuery

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Nat.Partrec (Code)

theorem range_map_computable {X Y : Type} [Primcodable X] [Primcodable Y]
    {n : X → ℕ} {f : X → ℕ → Y} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun x => (List.range (n x)).map (f x)) := by
  let step (x : X) (p : ℕ × List Y) := p.2 ++ [f x p.1]
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact Primrec.list_append.to_comp.comp (snd.comp snd)
      (Primrec.list_cons.to_comp.comp (hf.comp fst (fst.comp snd)) (const []))
  apply (Computable.nat_rec hn (const ([] : List Y)) hs).of_eq
  intro x
  induction n x with
  | zero => rfl
  | succ i ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    exact congrArg (fun l : List Y => l ++ [f x i]) ih

def programQueries {X : Type} (count : X → ℕ) (program : X × ℕ → Code)
    (x : X) : List ℕ :=
  (List.range (count x)).map (fun i => Encodable.encode (program (x,i)))

theorem programQueries_computable {X : Type} [Primcodable X]
    {count : X → ℕ} {program : X × ℕ → Code}
    (hc : Computable count) (hp : Computable program) :
    Computable (programQueries count program) :=
  range_map_computable (f := fun x i => Encodable.encode (program (x,i)))
    hc (Computable₂.mk (Computable.encode.comp hp))

theorem programQueries_answers {X : Type} (count : X → ℕ)
    (program : X × ℕ → Code) (x : X) :
    (programQueries count program x).map Tarski.infBit =
      Runs.replies (count x) (fun i => Runs.InfDomain (program (x,i))) := by
  rw [programQueries, List.map_map, Runs.replies]
  apply congrArg (fun f : ℕ → Bool => (List.range (count x)).map f)
  funext i
  rw [Function.comp_apply, Bool.eq_iff_iff, Tarski.infBit_iff,
    Jump.decodeCode_encode, decide_eq_true_iff]

theorem ttInf_of_infTable_comp {X : Type} [Primcodable X] {P : X → Prop}
    (ht : Runs.InfTable P) {f : ℕ → X} (hf : Computable f) :
    Tarski.TTInf (fun z => P (f z)) := by
  obtain ⟨count,program,rule,hc,hp,hr,sem⟩ := ht
  refine ⟨fun z => programQueries count program (f z),
    (programQueries_computable hc hp).comp hf,
    fun z => rule (f z), hr.comp (hf.comp fst) snd, fun z => ?_⟩
  rw [programQueries_answers]
  exact sem (f z)

theorem ttInf_of_infTable {P : ℕ → Prop} (ht : Runs.InfTable P) :
    Tarski.TTInf P :=
  ttInf_of_infTable_comp ht Computable.id

theorem infTable_of_ttInf {P : ℕ → Prop} (ht : Tarski.TTInf P) :
    Runs.InfTable P := by
  obtain ⟨q,hq,rule,hr,sem⟩ := ht
  let program (p : ℕ × ℕ) := Jump.decodeCode ((q p.1).getD p.2 0)
  have hp : Computable program :=
    Jump.decodeCode_computable.comp
      ((Primrec.list_getD 0).to_comp.comp (hq.comp fst) snd)
  refine ⟨fun z => (q z).length,program,rule,list_length.comp hq,hp,hr,fun z => ?_⟩
  have he : Runs.replies (q z).length (fun i => Runs.InfDomain (program (z,i))) =
      (q z).map Tarski.infBit := by
    apply List.ext_getElem (by simp [Runs.replies_length])
    intro i _ hi
    have h : i < (q z).length := by simpa using hi
    simp [Runs.replies, program, Tarski.infBit, List.getD_eq_getElem?_getD, h]
  rw [he]
  exact sem z

theorem ttInf_iff_piTwoTable {P : ℕ → Prop} :
    Tarski.TTInf P ↔ Runs.PiTwoTable P :=
  ⟨fun h => (infTable_of_ttInf h).to_piTwo,
    fun h => ttInf_of_infTable h.to_inf⟩

theorem ttInf_of_recurrent {P : ℕ → Prop} {count : ℕ → ℕ}
    {V : ℕ → ℕ → ℕ} {rule : ℕ → List Bool → Bool}
    (hc : Computable count) (hv : Computable₂ V) (hr : Computable₂ rule)
    (sem : ∀ z, P z ↔
      rule z (Runs.replies (count z) (Runs.recurrent (V z))) = true) :
    Tarski.TTInf P := by
  apply ttInf_iff_piTwoTable.mpr
  refine ⟨count,Runs.visit V,rule,hc,Runs.visit_computable hv,hr,fun z => ?_⟩
  rw [Runs.visit_iff]
  exact sem z

theorem ttInf_of_uniform_state {A : Type} [Primcodable A]
    {P : ℕ → Prop} {count init : ℕ → ℕ} {W : ℕ → ℕ → A}
    {trans : ℕ × A → ℕ → ℕ} {rule : ℕ → List Bool → Bool}
    (hc : Computable count) (hw : Computable₂ W) (hi : Computable init)
    (hd : Computable₂ trans) (hr : Computable₂ rule)
    (sem : ∀ z, P z ↔ rule z (Runs.replies (count z)
      (Runs.recurrent (Runs.state (fun a => trans (z,a)) (init z) (W z)))) = true) :
    Tarski.TTInf P :=
  ttInf_of_recurrent hc (Runs.uniform_state_computable hw hi hd) hr sem

end
end FixedQuery.Astra
