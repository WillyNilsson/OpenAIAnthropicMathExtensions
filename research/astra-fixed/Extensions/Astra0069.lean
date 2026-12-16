import Extensions.Astra0068

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Nat.Partrec (Code)
open Encodable (encode)

theorem fibreReject_lower {O : Set (ℕ →. ℕ)} {c : ℕ → Code}
    (ho : Nat.RecursiveIn O Jump.haltOracle)
    (hc : Nat.RecursiveIn O (fun x => Part.some (encode (c x))))
    (ok : ∀ x, ¬ Runs.InfDomain (Jump.decodeCode x) →
      (∃ b s, Code.evaln s (c x) b = some 0) ∧
      ∀ b s, Code.evaln s (c x) b = some 0 → ¬ Jump.tailQuery x b) :
    Nat.RecursiveIn O Jump.infOracle := by
  let E (a : Bool) (x : ℕ) :=
    ∃ w, fibreReject a (x,encode (c x)) w = true
  have obstruction (x : ℕ) :
      Runs.InfDomain (Jump.decodeCode x) ↔ (E true x → E false x) := by
    unfold E
    rw [fibreReject_spec,fibreReject_spec]
    constructor
    · rintro hi ⟨b,hb,_⟩
      exact ⟨b,hb,Or.inr ((fibreTail_inf x).mp hi b)⟩
    · intro h
      by_contra hn
      obtain ⟨⟨b,s,hs⟩,safe⟩ := ok x hn
      obtain ⟨i,⟨t,hi⟩,ha⟩ := h ⟨b,⟨s,hs⟩,Or.inl rfl⟩
      exact safe i t hi (ha.resolve_left (by decide))
  have hseq (g : ℕ → ℕ) (x : Part ℕ) :
      (Part.some g <*> x) = x.map g := by
    change (pure g <*> x) = Functor.map g x
    exact pure_seq g x
  have ask (a : Bool) : Nat.RecursiveIn O (jumpAnswer (E a)) := by
    have hr : Partrec₂ (fun x i => Runs.witness (fibreReject a) (x,i)) :=
      Runs.witness_partrec (fibreReject_computable a)
    obtain ⟨g,hg,he⟩ := Runs.specialize_program hr
    have hi : Nat.RecursiveIn O (fun x => Part.some (encode (g x))) :=
      RecursiveIn.iff_nat.mp (Computable.encode.comp hg).computableIn
    apply (ho.comp (hi.pair hc)).of_eq
    intro x
    simp [hseq,Jump.haltOracle,Jump.halts,Jump.machine,he,
      Runs.witness_dom,jumpAnswer,E]
  let combine (v : ℕ) :=
    (decide (v.unpair.1 = 0) && decide (v.unpair.2 = 1)).toNat
  have hp : Computable combine :=
    (Primrec.dom_finite Bool.toNat).to_comp.comp
      (Primrec.and.to_comp.comp
        (Primrec.eq.decide.to_comp.comp (fst.comp unpair) (const 0))
        (Primrec.eq.decide.to_comp.comp (snd.comp unpair) (const 1)))
  have hr : Nat.RecursiveIn O (fun v => Part.some (combine v)) :=
    RecursiveIn.iff_nat.mp hp.computableIn
  apply (hr.comp ((ask true).pair (ask false))).of_eq
  intro x
  by_cases ha : E true x <;> by_cases hb : E false x <;>
    simp [hseq,jumpAnswer,Jump.infOracle,obstruction x,ha,hb,combine]

theorem fibreThreshold_lower {O : Set (ℕ →. ℕ)} {c : ℕ → Code}
    {P : ℕ → ℕ → Prop}
    (ho : Nat.RecursiveIn O Jump.haltOracle)
    (hc : Nat.RecursiveIn O (fun x => Part.some (encode (c x))))
    (ok : ∀ x, ¬ Runs.InfDomain (Jump.decodeCode x) →
      Compiler.Decides (c x) (P x))
    (cover : ∀ x b, Jump.tailQuery x b → P x b)
    (miss : ∀ x, ¬ Runs.InfDomain (Jump.decodeCode x) → ¬ ∀ b, P x b) :
    Nat.RecursiveIn O Jump.infOracle := by
  apply fibreReject_lower ho hc
  intro x hn
  obtain ⟨b,hb⟩ := not_forall.mp (miss x hn)
  obtain ⟨s,hs⟩ := Code.evaln_complete.mp (((ok x hn).spec b).mpr hb)
  rw [Option.mem_def] at hs
  exact ⟨⟨b,s,hs⟩,
    fun i _ hi ht => ((ok x hn).spec i).mp (Code.evaln_sound hi) (cover x i ht)⟩

def AffineTotal (B : ℕ) (O : Set (ℕ →. ℕ)) : Prop :=
  ∀ (R J : Type) [Fintype R] [Fintype J] (n : ℕ)
    (D : AffineBoxData R J n),
    ∃ p : ℕ →. ℕ, Nat.RecursiveIn O p ∧ D.Valid B p ∧
      ∀ z, (p z).Dom

theorem affine_total_lower {B : ℕ} (hB : 2 ≤ B)
    {O : Set (ℕ →. ℕ)} (all : AffineTotal B O) :
    Nat.RecursiveIn O Jump.infOracle := by
  have ho : Nat.RecursiveIn O Jump.haltOracle := by
    apply (affine_partial_degree hB O).mp
    intro R J _ _ n D
    obtain ⟨p,hp,ok,_⟩ := all R J n D
    exact ⟨p,hp,ok⟩
  obtain ⟨n,m,d,D,_,_,hs⟩ := fibreDomain_lift B hB
  obtain ⟨p,hp,ok,ht⟩ := all _ _ d D
  have values (x : ℕ) : ∃ v : ℕ, v ∈ p x :=
    Part.dom_iff_mem.mp (ht x)
  choose v hv using values
  let c (x : ℕ) := Denumerable.ofNat Code (v x)
  have he (x : ℕ) : p x = Part.some (encode (c x)) := by
    simp [c,Part.eq_some_iff.mpr (hv x)]
  have hc : Nat.RecursiveIn O (fun x => Part.some (encode (c x))) :=
    hp.of_eq he
  apply fibreThreshold_lower (P := fun x b => (D.fiber B x b).Nonempty) ho hc
  · intro x hn
    obtain ⟨k,hk,hdec⟩ := ok x (fun b => ((hs x).2.2.1 b).mpr hn)
    have same : k = c x := by
      rw [he x] at hk
      have eq := Part.mem_some_iff.mp hk
      simpa only [Jump.decodeCode_encode] using congrArg Jump.decodeCode eq
    rw [← same]
    exact hdec
  · exact fun x => (hs x).2.1
  · exact fun x hn => mt (hs x).2.2.2.mpr hn

theorem affine_halting_not_total {B : ℕ} (hB : 2 ≤ B) :
    ¬ AffineTotal B {Jump.haltOracle} :=
  fun h => Jump.beyond_halting (affine_total_lower hB h)

end
end FixedQuery.Astra
