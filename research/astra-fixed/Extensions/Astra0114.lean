import Extensions.Astra0113

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Nat.Partrec (Code)
open Encodable (encode)

variable {R J : Type} {n B : ℕ} {O : Set (ℕ →. ℕ)}

theorem line_halt_of_inf (ho : Nat.RecursiveIn O Jump.infOracle) :
    Nat.RecursiveIn O Jump.haltOracle := by
  have domain {F : Code → ℕ →. ℕ} (hf : Partrec₂ F) :
      Nat.RecursiveIn O (fun x : ℕ => Part.some
        (if (F (Jump.machine x) x.unpair.2).Dom then 0 else 1)) := by
    have hm : Computable Jump.machine :=
      (Primrec.ofNat Code).to_comp.comp (fst.comp unpair)
    have hr : Partrec (fun x : ℕ => F (Jump.machine x) x.unpair.2) :=
      hf.comp hm (snd.comp unpair)
    exact Jump.second_jump.mp ho _ (Partrec.nat_iff.mp hr).recursiveIn
  exact domain Code.eval_part

theorem line_fill_of_domain {p : ℕ →. ℕ} (hp : Nat.RecursiveIn O p)
    (hd : Nat.RecursiveIn O (fun z => Part.some
      (if (p z).Dom then 0 else 1))) (k : ℕ) :
    Nat.RecursiveIn O (fun z => if (p z).Dom then p z else Part.some k) := by
  have hi : Nat.RecursiveIn O (fun z => Part.some z) :=
    RecursiveIn.iff_nat.mp
      (show Computable (fun z : ℕ => z) from Computable.id).computableIn
  have flip : Nat.RecursiveIn O (fun z : ℕ => Part.some (1-z)) :=
    RecursiveIn.iff_nat.mp
      (show Computable (fun z : ℕ => 1-z) from
        Primrec.nat_sub.to_comp.comp (const 1) Computable.id).computableIn
  have hseq (f : ℕ → ℕ) (x : Part ℕ) :
      (Part.some f <*> x) = x.map f := by
    change (pure f <*> x) = Functor.map f x
    exact pure_seq f x
  have idx : Nat.RecursiveIn O (fun z => Part.some
      (Nat.pair z (if (p z).Dom then Nat.succ 0 else 0))) := by
    apply (hi.pair (flip.comp hd)).of_eq
    intro z
    by_cases h : (p z).Dom <;> simp [hseq,h]
  have base : Nat.RecursiveIn O (fun _ => Part.some k) :=
    RecursiveIn.iff_nat.mp (Computable.const k).computableIn
  have hfst : Nat.RecursiveIn O (fun w : ℕ => Part.some w.unpair.1) :=
    RecursiveIn.iff_nat.mp (fst.comp unpair).computableIn
  have hbind (a : ℕ) (f : ℕ → Part ℕ) :
      (Part.some a >>= f) = f a := by simp
  have step : Nat.RecursiveIn O (fun w : ℕ => p w.unpair.1) :=
    (hp.comp hfst).of_eq fun w => hbind w.unpair.1 (fun i => p i)
  apply ((Nat.RecursiveIn.prec base step).comp idx).of_eq
  intro z
  by_cases h : (p z).Dom <;> simp [h]

theorem line_fill_relative (ho : Nat.RecursiveIn O Jump.infOracle)
    {p : ℕ →. ℕ} (hp : Nat.RecursiveIn {Jump.haltOracle} p) (k : ℕ) :
    Nat.RecursiveIn O (fun z => if (p z).Dom then p z else Part.some k) := by
  have hh := line_halt_of_inf ho
  have hp' : Nat.RecursiveIn O p :=
    hp.subst (O' := O) (fun a ha => (Set.mem_singleton_iff.mp ha).symm ▸ hh)
  exact line_fill_of_domain hp' (Jump.second_jump.mp ho p hp) k

theorem line_fill_compiler (ho : Nat.RecursiveIn O Jump.infOracle)
    (P : ℕ → Prop) (good : ℕ → Code → Prop) (d : Code)
    (hc : ∃ p : ℕ →. ℕ, Nat.RecursiveIn {Jump.haltOracle} p ∧
      (∀ z, P z → ∃ c : Code, encode c ∈ p z ∧ good z c) ∧
      ∀ z, (p z).Dom ↔ P z) :
    ∃ g : ℕ → Code, Nat.RecursiveIn O (fun z => Part.some (encode (g z))) ∧
      (∀ z, P z → good z (g z)) ∧ ∀ z, ¬ P z → g z = d := by
  obtain ⟨p,hp,ok,dom⟩ := hc
  have pick (z : ℕ) : ∃ c : Code,
      (P z → encode c ∈ p z ∧ good z c) ∧ (¬ P z → c = d) := by
    by_cases h : P z
    · obtain ⟨c,mem,spec⟩ := ok z h
      exact ⟨c,fun _ => ⟨mem,spec⟩,fun no => (no h).elim⟩
    · exact ⟨d,fun yes => (h yes).elim,fun _ => rfl⟩
  choose g hg using pick
  refine ⟨g,?_,fun z h => ((hg z).1 h).2,fun z => (hg z).2⟩
  apply (line_fill_relative ho hp (encode d)).of_eq
  intro z
  by_cases h : P z
  · rw [if_pos ((dom z).mpr h)]
    exact Part.eq_some_iff.mpr ((hg z).1 h).1
  · rw [if_neg (mt (dom z).mp h),(hg z).2 h]

theorem AffineBoxData.compile_total [Fintype R] [Fintype J]
    (D : AffineBoxData R J n) (hB : 2 ≤ B)
    (ho : Nat.RecursiveIn O Jump.infOracle) (d : Code) :
    ∃ g : ℕ → Code, Nat.RecursiveIn O (fun z => Part.some (encode (g z))) ∧
      (∀ z, (∀ b, (D.fiber B z b).Finite) →
        Compiler.Decides (g z) (fun b => (D.fiber B z b).Nonempty)) ∧
      ∀ z, ¬ (∀ b, (D.fiber B z b).Finite) → g z = d := by
  exact line_fill_compiler ho (fun z => ∀ b, (D.fiber B z b).Finite)
    (fun z c => Compiler.Decides c (fun b => (D.fiber B z b).Nonempty)) d
    (D.compile_exact hB (.oracle Jump.haltOracle (Set.mem_singleton _)))

theorem AffineBoxData.list_total [Fintype R] [Fintype J]
    (D : AffineBoxData R J n) (hB : 2 ≤ B)
    (ho : Nat.RecursiveIn O Jump.infOracle) (d : Code) :
    ∃ g : ℕ → Code, Nat.RecursiveIn O (fun z => Part.some (encode (g z))) ∧
      (∀ z, (∀ b, (D.fiber B z b).Finite) →
        LineLists (g z) (D.fiber B z)) ∧
      ∀ z, ¬ (∀ b, (D.fiber B z b).Finite) → g z = d := by
  exact line_fill_compiler ho (fun z => ∀ b, (D.fiber B z b).Finite)
    (fun z c => LineLists c (D.fiber B z)) d
    (D.list_exact hB (.oracle Jump.haltOracle (Set.mem_singleton _)))

theorem affine_total_promise_degree (hB : 2 ≤ B) (O : Set (ℕ →. ℕ)) :
    (∀ (R J : Type) [Fintype R] [Fintype J] (n : ℕ)
      (D : AffineBoxData R J n),
      ∃ p : ℕ →. ℕ, Nat.RecursiveIn O p ∧ D.TotalValid B p) ↔
    Nat.RecursiveIn O Jump.infOracle := by
  constructor
  · exact affine_total_promise_inf_lower hB
  · intro ho R J _ _ m D
    obtain ⟨g,hg,ok,_⟩ := D.compile_total hB ho .zero
    exact ⟨_,hg,fun z hz => ⟨g z,by simp,ok z hz⟩,fun _ => trivial⟩

end
end FixedQuery.Astra
