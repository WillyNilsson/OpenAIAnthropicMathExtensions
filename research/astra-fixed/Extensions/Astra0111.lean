import Extensions.Astra0110

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Raw
open Nat.Partrec (Code)

variable {B : ℕ}

theorem line_labeled_template (hB : 2 ≤ B) (P : ℕ → ℕ → Prop)
    (hp : REPred (fun v : Fin 2 → ℕ => P (v 0) (v 1))) :
    ∃ (r d : ℕ) (T : Promise.Template r d) (label : Vec d → ℕ),
      ∀ z b, label '' T.fiber B z b = {i | P z i} ∧
        Set.InjOn label (T.fiber B z b) := by
  let S : Set (Fin 2 → ℕ) := {v | P (v 0) (v 1)}
  obtain ⟨n,m,a,A,s,f,entry,_,hit,unique⟩ :=
    (Direct.labeled_spectrum hB S).mp hp
  obtain ⟨N,M,_,A',s',π,κ,single,sparse,left,_,expand⟩ :=
    entry.sparsify
  obtain ⟨d,T,ι,_,_,_,lift⟩ := Promise.Lift.bijection single sparse
  let project (u : Vec d) : Vec n := (u ∘ ι) ∘ κ
  have retract (x : Vec n) : (x ∘ π) ∘ κ = x := by
    funext j
    exact congrArg x (left j)
  have projected (z b : ℕ) (u : Vec d) (hu : u ∈ T.fiber B z b) :
      Direct.Solves B A s z (project u) ∧ u ∘ ι = project u ∘ π := by
    obtain ⟨x,hx,sol⟩ :=
      (expand B z (u ∘ ι)).mp ((lift B z b).1 u hu)
    have eq : project u = x := by
      unfold project
      rw [hx,retract]
    rw [eq]
    exact ⟨sol,hx⟩
  have sectionHit (z i : ℕ) :
      P z i ↔ ∃ x, Direct.Solves B A s z x ∧ f x = i := by
    let v : Fin 2 → ℕ := fun j => if j = 0 then z else i
    have h : P (v 0) (v 1) ↔
        ∃ x, Direct.Solves B A s (v 0) x ∧ f x = v 1 := hit v
    simpa [v] using h
  refine ⟨M+1,d,T,fun u => f (project u),fun z b => ⟨?_,?_⟩⟩
  · ext i
    change (∃ u ∈ T.fiber B z b, f (project u) = i) ↔ P z i
    rw [sectionHit]
    constructor
    · rintro ⟨u,hu,eq⟩
      exact ⟨project u,(projected z b u hu).1,eq⟩
    · rintro ⟨x,hx,eq⟩
      have sol : Direct.Solves B A' s' z (x ∘ π) :=
        (expand B z _).mpr ⟨x,rfl,hx⟩
      obtain ⟨u,hu,back⟩ := ((lift B z b).2 _ sol).exists
      refine ⟨u,hu,?_⟩
      unfold project
      rw [back,retract,eq]
  · intro u hu v hv eq
    obtain ⟨su,eu⟩ := projected z b u hu
    obtain ⟨sv,ev⟩ := projected z b v hv
    have same : project u = project v := unique z _ _ su sv eq
    have old : v ∘ ι = u ∘ ι := by rw [ev,eu,same]
    exact ((lift B z b).2 _ ((lift B z b).1 u hu)).unique
      ⟨hu,rfl⟩ ⟨hv,old⟩

def lineProgramDomain (z : ℕ) : Set ℕ :=
  {i | Jump.halts (Nat.pair (Encodable.encode (Jump.decodeCode z)) i)}

theorem lineProgramDomain_infinite (z : ℕ) :
    Runs.InfDomain (Jump.decodeCode z) ↔ (lineProgramDomain z).Infinite := by
  rw [Runs.infDomain_iff_infinite]
  simp [lineProgramDomain,Jump.halts,Jump.machine]

theorem line_domain_template (hB : 2 ≤ B) :
    ∃ (r d : ℕ) (T : Promise.Template r d) (label : Vec d → ℕ),
      ∀ z b, label '' T.fiber B z b = lineProgramDomain z ∧
        Set.InjOn label (T.fiber B z b) ∧
        ((T.fiber B z b).Finite ↔ (lineProgramDomain z).Finite) ∧
        (T.answer B z b ↔ (lineProgramDomain z).Nonempty) := by
  have domain {F : Code → ℕ →. ℕ} (hf : Partrec₂ F) :
      REPred (fun v : Fin 2 → ℕ => (F (Jump.decodeCode (v 0)) (v 1)).Dom) :=
    (hf.comp
      (Jump.decodeCode_computable.comp (Wiring.coord_primrec (0 : Fin 2)).to_comp)
      (Wiring.coord_primrec (1 : Fin 2)).to_comp).dom_re
  have hp : REPred (fun v : Fin 2 → ℕ => v 1 ∈ lineProgramDomain (v 0)) := by
    simpa [lineProgramDomain,Jump.halts,Jump.machine] using domain Code.eval_part
  obtain ⟨r,d,T,label,ok⟩ := line_labeled_template hB
    (fun z i => i ∈ lineProgramDomain z) hp
  refine ⟨r,d,T,label,fun z b => ?_⟩
  have image : label '' T.fiber B z b = lineProgramDomain z := (ok z b).1
  have inj := (ok z b).2
  refine ⟨image,inj,?_,?_⟩
  · rw [← image]
    exact (Set.finite_image_iff inj).symm
  · rw [← image]
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨label u,u,hu,rfl⟩
    · rintro ⟨_,u,hu,_⟩
      exact ⟨u,hu⟩

end
end FixedQuery.Astra
