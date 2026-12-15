import Extensions.Astra0067

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Nat.Partrec (Code)

theorem fibreDomain_lift (B : ℕ) (hB : 2 ≤ B) :
    ∃ (n m d : ℕ)
      (D : AffineBoxData (Option (Fin (m+1))) (Fin n) d)
      (label : Raw.Vec d → ℕ),
      Function.Injective D.col ∧
      ∀ z, Set.BijOn label (D.fiber B z 0)
          {t | Jump.halts (Nat.pair z t)} ∧
        (∀ b, Jump.tailQuery z b → (D.fiber B z b).Nonempty) ∧
        (∀ b, (D.fiber B z b).Finite ↔
          ¬ Runs.InfDomain (Jump.decodeCode z)) ∧
        (Runs.InfDomain (Jump.decodeCode z) ↔
          ∀ b, (D.fiber B z b).Nonempty) := by
  let S : Set (Fin 2 → ℕ) := {p | Jump.halts (Nat.pair (p 0) (p 1))}
  have hS : REPred (fun p => p ∈ S) := by
    have hc : Computable (fun p : Fin 2 → ℕ => Denumerable.ofNat Code (p 0)) :=
      (Primrec.ofNat Code).to_comp.comp (fin_app.comp Computable.id (const 0))
    have ht : Computable (fun p : Fin 2 → ℕ => p 1) :=
      fin_app.comp Computable.id (const 1)
    change REPred (fun p : Fin 2 → ℕ => Jump.halts (Nat.pair (p 0) (p 1)))
    simp only [Jump.halts,Jump.machine,Nat.unpair_pair]
    exact (Code.eval_part.comp hc ht).dom_re
  obtain ⟨h,l,hf⟩ := Direct.uniform
  obtain ⟨M⟩ := hf S hS B hB
  obtain ⟨m,A,s,entry,eq⟩ := M.matrix
  obtain ⟨d,D,hcol,proj⟩ := fibreLift_bijection entry
  let a : Fin (Direct.width h l) := Direct.pivotD
  let label (u : Raw.Vec d) := M.label (u ∘ D.col)
  have floor (z x) (hx : Direct.Solves B A s z x) :
      M.label x ≤ x a := by
    obtain ⟨_,_,bounds⟩ := M.bounds z x ((eq z x).mpr hx)
    obtain ⟨k,hk,_,he⟩ := bounds a
    rw [he]
    exact hk.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < B)))
  have hit (z t : ℕ) : Jump.halts (Nat.pair z t) ↔
      ∃ x, Direct.Solves B A s z x ∧ M.label x = t :=
    (M.hit z t).trans (exists_congr fun x => and_congr_left' (eq z x))
  refine ⟨_,m,d,D,label,hcol,fun z => ?_⟩
  have hcode : Jump.decodeCode z = Denumerable.ofNat Code z := by
    have hz : Encodable.encode (Denumerable.ofNat Code z) = z := by simp
    exact (congrArg Jump.decodeCode hz.symm).trans (Jump.decodeCode_encode _)
  have tail_iff (b : ℕ) : Jump.tailQuery z b ↔
      ∃ t ≥ b, Jump.halts (Nat.pair z t) := by
    simp only [Jump.tailQuery,Jump.halts,Jump.machine,Nat.unpair_pair,hcode]
  have project (b : ℕ) (u : Raw.Vec d) (hu : u ∈ D.fiber B z b) :
      Direct.Solves B A s z (u ∘ D.col) ∧ b ≤ (u ∘ D.col) a :=
    (proj B z b).1 hu
  have lift (b : ℕ) (x : Raw.Vec (Direct.width h l))
      (hx : Direct.Solves B A s z x) (hb : b ≤ x a) :
      ∃ u ∈ D.fiber B z b, u ∘ D.col = x :=
    (proj B z b).2.2 (show x ∈ {v | Direct.Solves B A s z v ∧ b ≤ v a}
      from ⟨hx,hb⟩)
  have dom (b : ℕ) (u : Raw.Vec d) (hu : u ∈ D.fiber B z b) :
      Jump.halts (Nat.pair z (label u)) :=
    (hit z _).mpr ⟨_,(project b u hu).1,rfl⟩
  have inj (b : ℕ) : Set.InjOn label (D.fiber B z b) := by
    intro u hu v hv he
    apply (proj B z b).2.1 hu hv
    exact M.single z _ _ ((eq z _).mpr (project b u hu).1)
      ((eq z _).mpr (project b v hv).1) he
  have realize (b t : ℕ) (hb : b ≤ t)
      (ht : Jump.halts (Nat.pair z t)) :
      ∃ u ∈ D.fiber B z b, label u = t := by
    obtain ⟨x,hx,hl⟩ := (hit z t).mp ht
    have hx' := floor z x hx
    rw [hl] at hx'
    obtain ⟨u,hu,he⟩ := lift b x hx (hb.trans hx')
    exact ⟨u,hu,(congrArg M.label he).trans hl⟩
  have tail (b : ℕ) : Jump.tailQuery z b → (D.fiber B z b).Nonempty := by
    intro hq
    obtain ⟨t,hb,ht⟩ := (tail_iff b).mp hq
    obtain ⟨u,hu,_⟩ := realize b t hb ht
    exact ⟨u,hu⟩
  have finite (b : ℕ) : (D.fiber B z b).Finite ↔
      ¬ Runs.InfDomain (Jump.decodeCode z) := by
    constructor
    · intro hf' hi
      obtain ⟨r,hr⟩ := (hf'.image label).bddAbove
      obtain ⟨t,ht,hd⟩ := (tail_iff (r+b+1)).mp
        ((fibreTail_inf z).mp hi (r+b+1))
      obtain ⟨u,hu,he⟩ := realize b t (by omega) hd
      have htr : t ≤ r := hr ⟨u,hu,he⟩
      omega
    · intro hn
      obtain ⟨r,hr⟩ := not_forall.mp (mt (fibreTail_inf z).mpr hn)
      have small (u : Raw.Vec d) (hu : u ∈ D.fiber B z b) :
          label u < r :=
        Nat.lt_of_not_ge (fun hge => hr ((tail_iff r).mpr
          ⟨label u,hge,dom b u hu⟩))
      let pick (i : Fin r) : Raw.Vec d :=
        if e : ∃ v ∈ D.fiber B z b, label v = i.val then e.choose
        else fun _ => 0
      apply (Set.finite_range pick).subset
      intro u hu
      let i : Fin r := ⟨label u,small u hu⟩
      have e : ∃ v ∈ D.fiber B z b, label v = i.val := ⟨u,hu,rfl⟩
      refine ⟨i,?_⟩
      dsimp only [pick]
      rw [dif_pos e]
      exact inj b e.choose_spec.1 hu e.choose_spec.2
  refine ⟨⟨fun u hu => dom 0 u hu,inj 0,?_⟩,tail,finite,?_,?_⟩
  · intro t ht
    exact realize 0 t (Nat.zero_le _) ht
  · intro hi b
    exact tail b ((fibreTail_inf z).mp hi b)
  · intro all
    by_contra hn
    obtain ⟨r,hr⟩ := (((finite 0).mpr hn).image
      (fun u => u (D.col a))).bddAbove
    obtain ⟨u,hu⟩ := all (r+1)
    have hx := project (r+1) u hu
    obtain ⟨v,hv,he⟩ := lift 0 _ hx.1 (Nat.zero_le _)
    have upper : (v ∘ D.col) a ≤ r := hr ⟨v,hv,rfl⟩
    rw [he] at upper
    exact Nat.not_succ_le_self r (hx.2.trans upper)

end
end FixedQuery.Astra
