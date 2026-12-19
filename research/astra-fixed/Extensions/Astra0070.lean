import Extensions.Astra0069

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Nat.Partrec (Code)
open Encodable (encode)

theorem fibreTotalize {O : Set (ℕ →. ℕ)} {f : ℕ →. ℕ}
    (ho : Nat.RecursiveIn O Jump.infOracle)
    (hf : Nat.RecursiveIn {Jump.haltOracle} f) (k : ℕ) :
    Nat.RecursiveIn O
      (fun x => if (f x).Dom then f x else Part.some k) := by
  have hh : Nat.RecursiveIn O Jump.haltOracle := by
    obtain ⟨c,hc,ok⟩ := Jump.tail_degree.mpr ho
    exact fibreTail_halt ⟨c,hc,fun x _ => ok x⟩
  have hr : Nat.RecursiveIn O f :=
    hf.subst (O' := O) (fun a ha => (Set.mem_singleton_iff.mp ha).symm ▸ hh)
  have hd := Jump.second_jump.mp ho f hf
  have hi : Nat.RecursiveIn O (fun x => Part.some x) :=
    RecursiveIn.iff_nat.mp
      (show Computable (fun x : ℕ => x) from Computable.id).computableIn
  have hk : Nat.RecursiveIn O (fun _ => Part.some k) :=
    RecursiveIn.iff_nat.mp
      (show Computable (fun _ : ℕ => k) from const k).computableIn
  have hl : Nat.RecursiveIn O (fun x => Part.some x.unpair.1) :=
    RecursiveIn.iff_nat.mp (fst.comp unpair).computableIn
  have hs : Nat.RecursiveIn O (fun x => f x.unpair.1) :=
    (hr.comp hl).of_eq fun x => Part.bind_some x.unpair.1 f
  have flip : Computable (fun v : ℕ => 1 - v) :=
    Primrec.nat_sub.to_comp.comp (const 1) Computable.id
  have hv : Nat.RecursiveIn O (fun v => Part.some (1-v)) :=
    RecursiveIn.iff_nat.mp flip.computableIn
  have count : Nat.RecursiveIn O
      (fun x => Part.some (if (f x).Dom then 1 else 0)) := by
    apply (hv.comp hd).of_eq
    intro x
    by_cases hx : (f x).Dom <;> simp [hx]
  apply ((Nat.RecursiveIn.prec hk hs).comp (hi.pair count)).of_eq
  intro x
  by_cases hx : (f x).Dom <;> simp [hx,Seq.seq]

theorem AffineBoxData.compile_masked {R J : Type} [Fintype R] [Fintype J]
    {n B : ℕ} (D : AffineBoxData R J n) (hB : 2 ≤ B)
    {O : Set (ℕ →. ℕ)} (ho : Nat.RecursiveIn O Jump.infOracle) :
    ∃ p : ℕ →. ℕ, Nat.RecursiveIn O p ∧
      ∀ z, ∃ c : Code, encode c ∈ p z ∧
        Compiler.Decides c
          (if ∀ t, (D.fiber B z t).Finite then
            fun b => (D.fiber B z b).Nonempty
          else fun _ => False) := by
  obtain ⟨f,hf,ok,dom⟩ := D.compile_exact (O := {Jump.haltOracle}) hB
    (Nat.RecursiveIn.oracle _ (Set.mem_singleton _))
  have hc : Computable₂ (fun (_ _ : ℕ) => (0 : ℕ)) := by
    apply Computable₂.mk
    exact const 0
  have hzero : Partrec₂ (fun (_ _ : ℕ) => Part.some (0 : ℕ)) :=
    hc.partrec
  obtain ⟨reject,_,he⟩ := Runs.specialize_program hzero
  let p := fun z => if (f z).Dom then f z else Part.some (encode (reject 0))
  refine ⟨p,fibreTotalize ho hf (encode (reject 0)),fun z => ?_⟩
  by_cases hz : ∀ t, (D.fiber B z t).Finite
  · obtain ⟨c,hc',hdec⟩ := ok z hz
    refine ⟨c,?_,?_⟩
    · simpa only [p,if_pos ((dom z).mpr hz)] using hc'
    · rw [if_pos hz]
      exact hdec
  · refine ⟨reject 0,?_,?_⟩
    · simp [p,mt (dom z).mp hz]
    · rw [if_neg hz]
      refine ⟨fun b => ?_,fun b => ?_⟩
      · rw [he]
        exact trivial
      · simp [he]

theorem affine_total_degree {B : ℕ} (hB : 2 ≤ B)
    (O : Set (ℕ →. ℕ)) :
    AffineTotal B O ↔ Nat.RecursiveIn O Jump.infOracle := by
  refine ⟨affine_total_lower hB,?_⟩
  intro ho R J _ _ n D
  obtain ⟨p,hp,ok⟩ := D.compile_masked hB ho
  refine ⟨p,hp,?_,?_⟩
  · intro z hz
    obtain ⟨c,hc,hdec⟩ := ok z
    rw [if_pos hz] at hdec
    exact ⟨c,hc,hdec⟩
  · intro z
    obtain ⟨c,hc,_⟩ := ok z
    exact Part.dom_iff_mem.mpr ⟨encode c,hc⟩

end
end FixedQuery.Astra
