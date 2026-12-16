import Extensions.Astra0034

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Nat.Partrec (Code)
open Encodable (encode)

variable {R J : Type} {m n B : ℕ} {O : Set (ℕ →. ℕ)}

theorem line_relative_factory {f : ℕ →. ℕ} (hf : Nat.RecursiveIn O f)
    {make : ℕ × ℕ → Code} (hm : Computable make) :
    Nat.RecursiveIn O (fun z => (f z).map (fun C => encode (make (z,C)))) := by
  have hi : Nat.RecursiveIn O (fun z => Part.some z) :=
    RecursiveIn.iff_nat.mp
      (show Computable (fun z : ℕ => z) from Computable.id).computableIn
  have hp : Nat.RecursiveIn O
      (fun w : ℕ => Part.some (encode (make w.unpair))) :=
    RecursiveIn.iff_nat.mp (Computable.encode.comp (hm.comp unpair)).computableIn
  have hseq (g : ℕ → ℕ) (x : Part ℕ) :
      (Part.some g <*> x) = x.map g := by
    change (pure g <*> x) = Functor.map g x
    exact pure_seq g x
  apply (hp.comp (hi.pair hf)).of_eq
  intro z
  by_cases h : (f z).Dom
  · obtain ⟨C,hC⟩ := Part.dom_iff_mem.mp h
    simp [Part.eq_some_iff.mpr hC,hseq]
  · have he : f z = Part.none := by
      apply Part.ext
      intro C
      exact iff_of_false (fun hc => h (Part.dom_iff_mem.mpr ⟨C,hc⟩)) (by simp)
    simp [he,hseq]

def AffineBoxData.Valid (D : AffineBoxData R J n) (B : ℕ)
    (p : ℕ →. ℕ) : Prop :=
  ∀ z, (∀ b, (D.fiber B z b).Finite) →
    ∃ c : Code, encode c ∈ p z ∧
      Compiler.Decides c (fun b => (D.fiber B z b).Nonempty)

theorem AffineBoxData.compile_exact [Fintype R] [Fintype J]
    (D : AffineBoxData R J n) (hB : 2 ≤ B)
    (ho : Nat.RecursiveIn O Jump.haltOracle) :
    ∃ p : ℕ →. ℕ, Nat.RecursiveIn O p ∧ D.Valid B p ∧
      ∀ z, (p z).Dom ↔ ∀ b, (D.fiber B z b).Finite := by
  have hc : Computable (fun b : ℕ => b) := Computable.id
  have hl (b : ℕ) : b ≤ B ^ b :=
    (Nat.le_succ b).trans (line_nat_le_power hB b)
  obtain ⟨f,hf,hs,hd⟩ := D.find_box hB ho hc hl
  obtain ⟨make,hm,he⟩ := D.factory hB
    (line_size_computable B (Fintype.card (Option J)) hc)
  refine ⟨fun z => (f z).map (fun C => encode (make (z,C))),
    line_relative_factory hf hm,?_,fun z => hd z⟩
  intro z hz
  obtain ⟨C,hC⟩ := Part.dom_iff_mem.mp ((hd z).mpr hz)
  refine ⟨make (z,C),?_,he z C ((hs z C).mp hC).1⟩
  simp [Part.eq_some_iff.mpr hC]

def boxOfTemplate (T : Promise.Template m n) :
    AffineBoxData (Fin (m+1)) T.J n where
  matrix := T.A
  col := Subtype.val
  origin := fun _ => T.u
  slope := fun _ i => if i = Fin.last m then 1 else 0
  matrix_comp i j := by
    by_cases h : i ≠ 0 ∨ j ≠ T.a
    · have he : (fun z => T.A z i j) = (fun _ : ℕ => T.A 0 i j) :=
        funext fun z => T.frozen z 0 i j h
      rw [he]
      exact line_int_const _
    · push Not at h
      simp only [h.1,h.2,T.entry]
      exact line_int_nat Computable.id
  origin_comp i := line_int_const _
  slope_comp i := line_int_const _

theorem boxOfTemplate_fiber (T : Promise.Template m n) (B z b : ℕ) :
    (boxOfTemplate T).fiber B z b = T.fiber B z b := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨he,hr⟩
    refine ⟨fun j hj => ?_,fun i => ?_⟩
    · obtain ⟨t,ht⟩ := hr ⟨j,hj⟩
      exact ⟨t,ht⟩
    · rw [T.affine]
      exact he i
  · rintro ⟨hr,he⟩
    refine ⟨fun i => ?_,fun j => ?_⟩
    · have hi := he i
      rw [T.affine] at hi
      exact hi
    · obtain ⟨t,ht⟩ := hr j.val j.property
      exact ⟨t,ht⟩

theorem affine_partial_degree (hB : 2 ≤ B) (O : Set (ℕ →. ℕ)) :
    (∀ (R J : Type) [Fintype R] [Fintype J] (n : ℕ)
      (D : AffineBoxData R J n),
      ∃ p : ℕ →. ℕ, Nat.RecursiveIn O p ∧ D.Valid B p) ↔
    Nat.RecursiveIn O Jump.haltOracle := by
  constructor
  · intro all
    obtain ⟨r,d,T,ht,hdeg⟩ := Promise.halting hB
    obtain ⟨p,hp,ok⟩ := all _ _ d (boxOfTemplate T)
    have hs (z : ℕ) : ∃ c : Code, encode c ∈ p z ∧
        Compiler.Decides c (T.answer B z) := by
      have hf (b : ℕ) : ((boxOfTemplate T).fiber B z b).Finite := by
        rw [boxOfTemplate_fiber]
        exact (ht z b).2.finite
      have ha : T.answer B z = fun b => (T.fiber B z b).Nonempty := by
        funext b
        rfl
      rw [ha]
      simpa only [boxOfTemplate_fiber] using ok z hf
    choose c hc he using hs
    exact (hdeg O).mp ⟨c,hp.of_eq (fun z => Part.eq_some_iff.mpr (hc z)),he⟩
  · intro ho R J _ _ k D
    obtain ⟨p,hp,ok,_⟩ := D.compile_exact hB ho
    exact ⟨p,hp,ok⟩

end
end FixedQuery.Astra
