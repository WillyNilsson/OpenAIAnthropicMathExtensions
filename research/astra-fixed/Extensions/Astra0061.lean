import Extensions.Astra0060

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def jumpAnswer (A : ℕ → Prop) (x : ℕ) : Part ℕ :=
  Part.some (if A x then 0 else 1)

structure OracleNumbering where
  run : (ℕ → Prop) → ℕ → ℕ →. ℕ
  empty_simulation : Partrec₂ (run (fun _ => False))
  universal : ∀ A : ℕ → Prop, Nat.RecursiveIn {jumpAnswer A}
    (fun p => run A p.unpair.1 p.unpair.2)
  complete : ∀ (A : ℕ → Prop) (f : ℕ →. ℕ),
    Nat.RecursiveIn {jumpAnswer A} f → ∃ e, run A e = f
  curryCode : ∃ s : ℕ → ℕ → ℕ, Computable₂ s ∧
    ∀ (A : ℕ → Prop) (e x y : ℕ), run A (s e x) y = run A e (Nat.pair x y)

def OracleNumbering.diagonal (M : OracleNumbering) (A : ℕ → Prop) (e : ℕ) : Prop :=
  (M.run A e e).Dom

def OracleNumbering.K (M : OracleNumbering) : ℕ → Prop :=
  M.diagonal (fun _ => False)

def OracleNumbering.J (M : OracleNumbering) : ℕ → Prop :=
  M.diagonal M.K

theorem jumpAnswer_reindex {A D : ℕ → Prop} {g : ℕ → ℕ}
    (hg : Computable g) (he : ∀ x, A x ↔ D (g x)) :
    Nat.RecursiveIn {jumpAnswer D} (jumpAnswer A) := by
  have hk : Nat.RecursiveIn {jumpAnswer D} (fun x => Part.some (g x)) :=
    RecursiveIn.iff_nat.mp hg.computableIn
  have ask : Nat.RecursiveIn {jumpAnswer D} (jumpAnswer D) :=
    .oracle _ (Set.mem_singleton _)
  apply (ask.comp hk).of_eq
  intro x
  simp [jumpAnswer,he x]

theorem OracleNumbering.hardwire (M : OracleNumbering) (A : ℕ → Prop)
    {f : ℕ →. ℕ} (hf : Nat.RecursiveIn {jumpAnswer A} f) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ x y, M.run A (g x) y = f x := by
  have hl : Computable (fun p : ℕ => p.unpair.1) := fst.comp unpair
  have hr : Nat.RecursiveIn {jumpAnswer A} (fun p => Part.some p.unpair.1) :=
    RecursiveIn.iff_nat.mp hl.computableIn
  obtain ⟨e,he⟩ := M.complete A _ (hf.comp hr)
  obtain ⟨s,hs,hse⟩ := M.curryCode
  refine ⟨s e,hs.comp (const e) Computable.id,fun x y => ?_⟩
  rw [hse,he]
  simp only [Nat.unpair_pair]
  exact Part.bind_some x f

theorem OracleNumbering.diagonal_relative (M : OracleNumbering) (A : ℕ → Prop) :
    Nat.RecursiveIn {jumpAnswer A} (fun e => M.run A e e) := by
  have hp : Computable (fun e : ℕ => Nat.pair e e) :=
    Primrec₂.natPair.to_comp.comp Computable.id Computable.id
  have hr : Nat.RecursiveIn {jumpAnswer A} (fun e => Part.some (Nat.pair e e)) :=
    RecursiveIn.iff_nat.mp hp.computableIn
  apply ((M.universal A).comp hr).of_eq
  intro e
  simp

theorem OracleNumbering.K_from_halt (M : OracleNumbering) :
    Nat.RecursiveIn {Jump.haltOracle} (jumpAnswer M.K) := by
  obtain ⟨c,hc,he⟩ := Runs.specialize_domain M.empty_simulation
  let g := fun e : ℕ => Nat.pair (Encodable.encode (c e)) e
  have hg : Computable g :=
    Primrec₂.natPair.to_comp.comp (Computable.encode.comp hc) Computable.id
  have hh (e : ℕ) : M.K e ↔ Jump.halts (g e) := by
    change (M.run (fun _ => False) e e).Dom ↔ Jump.halts (g e)
    simp only [g,Jump.halts,Jump.machine,Nat.unpair_pair]
    simpa using (he e e).symm
  exact jumpAnswer_reindex hg hh

theorem OracleNumbering.halt_from_K (M : OracleNumbering) :
    Nat.RecursiveIn {jumpAnswer M.K} Jump.haltOracle := by
  have hm : Computable Jump.machine :=
    (Primrec.ofNat Nat.Partrec.Code).to_comp.comp (fst.comp unpair)
  have hf := Nat.Partrec.Code.eval_part.comp hm (snd.comp unpair)
  obtain ⟨g,hg,he⟩ := M.hardwire (fun _ => False)
    (Partrec.nat_iff.mp hf).recursiveIn
  have hh (x : ℕ) : Jump.halts x ↔ M.K (g x) := by
    change Jump.halts x ↔ (M.run (fun _ => False) (g x) (g x)).Dom
    rw [he]
    exact Iff.rfl
  exact jumpAnswer_reindex hg hh

theorem OracleNumbering.inf_complement_maps (M : OracleNumbering) :
    InfComplementMaps M.J := by
  constructor
  · obtain ⟨f,hf,he⟩ := Jump.finite_relative
    have hr : Nat.RecursiveIn {jumpAnswer M.K} f := by
      apply hf.subst
      intro a ha
      rw [Set.mem_singleton_iff.mp ha]
      exact M.halt_from_K
    obtain ⟨g,hg,hg'⟩ := M.hardwire M.K hr
    refine ⟨g,hg,fun e => ?_⟩
    change Runs.InfDomain (Jump.decodeCode e) ↔ ¬ (M.run M.K (g e) (g e)).Dom
    rw [hg',he,not_not]
  · have hr : Nat.RecursiveIn {Jump.haltOracle} (fun e => M.run M.K e e) := by
      apply (M.diagonal_relative M.K).subst
      intro a ha
      rw [Set.mem_singleton_iff.mp ha]
      exact M.K_from_halt
    exact Jump.finite_manyOne hr

theorem OracleNumbering.sentence_classification (M : OracleNumbering)
    (B : ℕ) (hB : 2 ≤ B) :
    TTBit (fun e => decide (M.J e)) (fun z => Tarski.sat B z 0) ∧
    ∀ P : ℕ → Prop, TTBit (fun e => decide (M.J e)) P ↔
      ∃ g : ℕ → ℕ, Computable g ∧ ∀ z x, Tarski.sat B (g z) x ↔ P z :=
  tt_jump_classification B hB M.inf_complement_maps

end
end FixedQuery.Astra
