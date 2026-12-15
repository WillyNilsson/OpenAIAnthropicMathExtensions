import Extensions.Astra0061

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Nat.Partrec (Code)

def ttDiagTest (u : (ℕ × ℕ) × ℕ) (t : ℕ) : Bool :=
  (Code.evaln t (Jump.decodeCode u.1.1.unpair.1)
    (Encodable.encode u)).isSome

def ttDiagAll (p : ℕ × ℕ) : Prop :=
  ∀ w : ℕ, ∃ t : ℕ, ttDiagTest (p,w) t = true

theorem ttDiagTest_computable : Computable₂ ttDiagTest := by
  apply Computable₂.mk
  have hc : Computable (fun v : ((ℕ × ℕ) × ℕ) × ℕ =>
      Jump.decodeCode v.1.1.1.unpair.1) :=
    Jump.decodeCode_computable.comp
      (fst.comp (unpair.comp (fst.comp (fst.comp fst))))
  exact Primrec.option_isSome.to_comp.comp
    (Code.primrec_evaln.to_comp.comp
      ((snd.pair hc).pair (Computable.encode.comp fst)))

theorem ttDiagAll_indices :
    ∃ g : ℕ × ℕ → ℕ, Computable g ∧
      ∀ p, Tarski.infBit (g p) = true ↔ ttDiagAll p := by
  obtain ⟨c,hc,he⟩ := Runs.piTwo_to_inf ttDiagTest_computable
  refine ⟨fun p => Encodable.encode (c p),Computable.encode.comp hc,fun p => ?_⟩
  simp only [Tarski.infBit_iff,Jump.decodeCode_encode,← he p,ttDiagAll]

def ttDiagRule (k : ℕ → ℕ) (rule : List Bool → Bool) (z : ℕ) : Prop :=
  rule ((List.range (k z)).map fun i => decide (ttDiagAll (z,i))) = true

theorem ttDiagRule_profile {k : ℕ → ℕ} {rule : List Bool → Bool}
    (hk : Computable k) (hr : Computable rule) :
    TTProfile Tarski.infBit (ttDiagRule k rule) k := by
  obtain ⟨g,hg,he⟩ := ttDiagAll_indices
  let pairs (z : ℕ) := (List.range (k z)).map fun i => (z,i)
  have hp : Computable pairs := by
    have hm : Primrec (fun p : ℕ × List ℕ =>
        p.2.map fun i => (p.1,i)) :=
      Primrec.snd.list_map ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
    exact hm.to_comp.comp
      (Computable.id.pair (Primrec.list_range.to_comp.comp hk))
  refine ⟨fun z => (pairs z).map g,(tt_list_map (0,0) hg).comp hp,
    fun z => by simp [pairs],fun _ => rule,hr.comp snd,fun z => ?_⟩
  have hb (p : ℕ × ℕ) : Tarski.infBit (g p) = decide (ttDiagAll p) := by
    rw [Bool.eq_iff_iff,decide_eq_true_iff,he]
  simp only [ttDiagRule,pairs,List.map_map,Function.comp_def,hb]

def ttRankReject (score : ℕ × ℕ → ℕ) (test : ℕ × ℕ → ℕ → Bool)
    (p : (ℕ × ℕ) × ℕ) (t : ℕ) : Bool :=
  !(decide (p.1.2 < score (p.1.1,p.2)) && test (p.1.1,p.2) t)

theorem ttRankReject_computable {score : ℕ × ℕ → ℕ}
    {test : ℕ × ℕ → ℕ → Bool} (hs : Computable score)
    (ht : Computable₂ test) : Computable₂ (ttRankReject score test) := by
  apply Computable₂.mk
  have hp : Computable (fun v : ((ℕ × ℕ) × ℕ) × ℕ =>
      (v.1.1.1,v.1.2)) :=
    (fst.comp (fst.comp fst)).pair (snd.comp fst)
  exact Primrec.not.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.nat_lt.decide.to_comp.comp (snd.comp (fst.comp fst)) (hs.comp hp))
    (ht.comp hp snd))

theorem ttDiagAll_rank {score : ℕ × ℕ → ℕ}
    {test : ℕ × ℕ → ℕ → Bool} (hs : Computable score)
    (ht : Computable₂ test) :
    ∃ e : ℕ, ∀ z : ℕ, z.unpair.1 = e → ∀ i : ℕ,
      ttDiagAll (z,i) ↔
        ∀ w : ℕ, (∀ t, test (z,w) t = true) → score (z,w) ≤ i := by
  let f (_ : ℕ) (n : ℕ) :=
    Runs.witness (ttRankReject score test) (n.unpair.1.unpair,n.unpair.2)
  have hf : Partrec₂ f :=
    (Runs.witness_partrec (ttRankReject_computable hs ht)).comp
      ((unpair.comp (fst.comp (unpair.comp snd))).pair (snd.comp (unpair.comp snd)))
  obtain ⟨g,_,hg⟩ := Runs.specialize_program hf
  refine ⟨Encodable.encode (g 0),fun z hz i => ?_⟩
  have rows : ttDiagAll (z,i) ↔
      ∀ w : ℕ, ∃ t, ttRankReject score test ((z,i),w) t = true := by
    simp only [ttDiagAll,ttDiagTest,hz,Jump.decodeCode_encode]
    apply forall_congr'
    intro w
    have hrun := hg 0 (Nat.pair (Nat.pair z i) w)
    simp only [f,Nat.unpair_pair] at hrun
    rw [← Runs.witness_dom,← hrun]
    constructor
    · rintro ⟨t,ht'⟩
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ht'
      exact Part.dom_iff_mem.mpr ⟨v,Code.evaln_sound hv⟩
    · intro h
      obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp h
      obtain ⟨t,ht'⟩ := Code.evaln_complete.mp hv
      exact ⟨t,Option.isSome_iff_exists.mpr ⟨v,ht'⟩⟩
  rw [rows]
  apply forall_congr'
  intro w
  constructor
  · rintro ⟨t,ht'⟩ ha
    by_contra h
    simp [ttRankReject,Nat.lt_of_not_ge h,ha t] at ht'
  · intro h
    by_cases hi : score (z,w) ≤ i
    · exact ⟨0,by simp [ttRankReject,Nat.not_lt.mpr hi]⟩
    have hn : ¬ ∀ t, test (z,w) t = true := fun ha => hi (h ha)
    obtain ⟨t,ht'⟩ := not_forall.mp hn
    have hf' : test (z,w) t = false := by
      rw [← Bool.not_eq_true]
      exact ht'
    exact ⟨t,by simp [ttRankReject,hf']⟩

theorem ttDiagRule_rank (k : ℕ → ℕ) (rule : List Bool → Bool)
    {score : ℕ × ℕ → ℕ} {test : ℕ × ℕ → ℕ → Bool}
    (hs : Computable score) (ht : Computable₂ test) :
    ∃ e : ℕ, ∀ z : ℕ, z.unpair.1 = e → ∀ r : ℕ,
      (∀ w, (∀ t, test (z,w) t = true) → score (z,w) ≤ r) →
      (∃ w, (∀ t, test (z,w) t = true) ∧ score (z,w) = r) →
      (ttDiagRule k rule z ↔
        rule ((List.range (k z)).map fun i => decide (r ≤ i)) = true) := by
  obtain ⟨e,he⟩ := ttDiagAll_rank hs ht
  refine ⟨e,fun z hz r upper hit => ?_⟩
  obtain ⟨w,hw,hr⟩ := hit
  have eq (i : ℕ) : decide (ttDiagAll (z,i)) = decide (r ≤ i) := by
    rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff,he z hz i]
    constructor
    · intro h
      exact hr ▸ h w hw
    · intro h v hv
      exact (upper v hv).trans h
  unfold ttDiagRule
  simp only [eq]

end
end FixedQuery.Astra
