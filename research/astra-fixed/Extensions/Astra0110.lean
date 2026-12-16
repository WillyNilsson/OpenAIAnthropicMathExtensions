import Extensions.Astra0109

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Raw
open Nat.Partrec (Code)

variable {R J X : Type} {n B : ℕ} {O : Set (ℕ →. ℕ)}

theorem line_row_injective {x y : Vec n}
    (h : List.ofFn x = List.ofFn y) : x = y := by
  induction n with
  | zero => exact funext fun j => Fin.elim0 j
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ] at h
    obtain ⟨h₀,h₁⟩ := List.cons.inj h
    funext j
    cases j using Fin.cases with
    | zero => exact h₀
    | succ j => exact congrFun (ih h₁) j

theorem line_row_computable [Primcodable X] (a : X → Vec n)
    (ha : ∀ j, Computable (fun x => a x j)) :
    Computable (fun x => List.ofFn (a x)) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero]
    exact const []
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact Primrec.list_cons.to_comp.comp (ha 0)
      (ih (fun x j => a x j.succ) (fun j => ha j.succ))

def LineLists (c : Code) (F : ℕ → Set (Vec n)) : Prop :=
  ∀ b, ∃ rows : List (List ℕ),
    (∃ k, Nat.pair rows.length (Encodable.encode rows) ∈ Code.evaln k c b) ∧
    rows.Nodup ∧ ∀ y, y ∈ rows ↔ ∃ a ∈ F b, List.ofFn a = y

theorem AffineBoxData.list_factory [Fintype R] [Fintype J]
    (D : AffineBoxData R J n) (hB : 2 ≤ B)
    {size : ℕ → ℕ → ℕ} (hs : Computable₂ size) :
    ∃ make : ℕ × ℕ → Code, Computable make ∧
      ∀ z C, LineBoxFits (D.fiber B) size z C →
        LineLists (make (z,C)) (D.fiber B z) := by
  obtain ⟨L,hL,ok⟩ := line_vector_list n
    (fun (p : (ℕ × ℕ) × ℕ) a => a ∈ D.fiber B p.1.1 p.2)
    (fun _ a => List.ofFn a)
    (fun _ _ _ _ _ e => line_row_injective e)
    (u := fun p => size p.1.2 p.2) (hs.comp (snd.comp fst) snd) (by
      intro Y _ f a hf ha
      exact ⟨D.member hB (fun y => (f y).1.1) (fun y => (f y).2) a
        (fst.comp (fst.comp hf)) (snd.comp hf) ha,
        line_row_computable a ha⟩)
  let out (p : ℕ × ℕ) (b : ℕ) :=
    Nat.pair (L (p,b)).length (Encodable.encode (L (p,b)))
  have hc : Computable₂ out :=
    Primrec₂.natPair.to_comp.comp (list_length.comp hL) (Computable.encode.comp hL)
  have hp : Partrec₂ (fun p b => Part.some (out p b)) := hc.partrec
  obtain ⟨make,hm,he⟩ := Runs.specialize_program hp
  refine ⟨make,hm,fun z C fit b =>
    ⟨L ((z,C),b),Code.evaln_complete.mp ?_,(ok ((z,C),b)).1,fun y => ?_⟩⟩
  · simp [he,out]
  · rw [(ok ((z,C),b)).2 y]
    constructor
    · rintro ⟨a,_,ha,eq⟩
      exact ⟨a,ha,eq⟩
    · rintro ⟨a,ha,eq⟩
      exact ⟨a,line_lt_of_sum_lt (fit b a ha),ha,eq⟩

def AffineBoxData.ListValid (D : AffineBoxData R J n) (B : ℕ)
    (p : ℕ →. ℕ) : Prop :=
  ∀ z, (∀ b, (D.fiber B z b).Finite) →
    ∃ c : Code, Encodable.encode c ∈ p z ∧ LineLists c (D.fiber B z)

theorem AffineBoxData.list_exact [Fintype R] [Fintype J]
    (D : AffineBoxData R J n) (hB : 2 ≤ B)
    (ho : Nat.RecursiveIn O Jump.haltOracle) :
    ∃ p : ℕ →. ℕ, Nat.RecursiveIn O p ∧ D.ListValid B p ∧
      ∀ z, (p z).Dom ↔ ∀ b, (D.fiber B z b).Finite := by
  have hc : Computable (fun b : ℕ => b) := Computable.id
  have hl (b : ℕ) : b ≤ B ^ b :=
    (Nat.le_succ b).trans (line_nat_le_power hB b)
  obtain ⟨f,hf,hs,hd⟩ := D.find_box hB ho hc hl
  obtain ⟨make,hm,he⟩ := D.list_factory hB
    (line_size_computable B (Fintype.card (Option J)) hc)
  refine ⟨fun z => (f z).map (fun C => Encodable.encode (make (z,C))),
    line_relative_factory hf hm,?_,fun z => hd z⟩
  intro z hz
  obtain ⟨C,hC⟩ := Part.dom_iff_mem.mp ((hd z).mpr hz)
  refine ⟨make (z,C),?_,he z C ((hs z C).mp hC).1⟩
  simp [Part.eq_some_iff.mpr hC]

theorem AffineBoxData.list_to_decision (D : AffineBoxData R J n)
    {p : ℕ →. ℕ} (hp : Nat.RecursiveIn O p) (ok : D.ListValid B p) :
    ∃ q : ℕ →. ℕ, Nat.RecursiveIn O q ∧ D.Valid B q := by
  have firstCoord : Computable (fun v : ℕ => v.unpair.1) := fst.comp unpair
  have countPart {F : Code → ℕ →. ℕ} (h : Partrec₂ F) :
      Partrec₂ (fun (u : ℕ × ℕ) (b : ℕ) =>
        (F (Jump.decodeCode u.2) b).map (fun v => v.unpair.1)) := by
    have read : Partrec (fun x : (ℕ × ℕ) × ℕ =>
        F (Jump.decodeCode x.1.2) x.2) :=
      h.comp (Jump.decodeCode_computable.comp (snd.comp fst)) snd
    exact read.map (firstCoord.comp snd).to₂
  obtain ⟨make,hm,he⟩ := Runs.specialize_program (countPart Code.eval_part)
  refine ⟨_,line_relative_factory hp hm,?_⟩
  intro z hz
  obtain ⟨c,hc,hs⟩ := ok z hz
  let d := make (z,Encodable.encode c)
  have out (b : ℕ) : ∃ rows : List (List ℕ),
      (∃ k, rows.length ∈ Code.evaln k d b) ∧
      ∀ y, y ∈ rows ↔ ∃ a ∈ D.fiber B z b, List.ofFn a = y := by
    obtain ⟨rows,ev,_,spec⟩ := hs b
    refine ⟨rows,Code.evaln_complete.mp ?_,spec⟩
    unfold d
    rw [he]
    simp [Jump.decodeCode_encode,Part.eq_some_iff.mpr (Code.evaln_complete.mpr ev)]
  refine ⟨d,?_,⟨fun b => ?_,fun b => ?_⟩⟩
  · simp [Part.eq_some_iff.mpr hc,d]
  · obtain ⟨_,ev,_⟩ := out b
    exact Part.dom_iff_mem.mpr ⟨_,Code.evaln_complete.mpr ev⟩
  · obtain ⟨rows,ev,spec⟩ := out b
    have empty : rows = [] ↔ ¬ (D.fiber B z b).Nonempty := by
      constructor
      · rintro e ⟨a,ha⟩
        have hit := (spec (List.ofFn a)).mpr ⟨a,ha,rfl⟩
        simp [e] at hit
      · intro miss
        cases rows with
        | nil => rfl
        | cons y ys =>
          obtain ⟨a,ha,_⟩ := (spec y).mp (by simp)
          exact (miss ⟨a,ha⟩).elim
    rw [Part.eq_some_iff.mpr (Code.evaln_complete.mpr ev),Part.mem_some_iff,← empty]
    cases rows <;> simp

theorem affine_listing_degree (hB : 2 ≤ B) (O : Set (ℕ →. ℕ)) :
    (∀ (R J : Type) [Fintype R] [Fintype J] (n : ℕ)
      (D : AffineBoxData R J n),
      ∃ p : ℕ →. ℕ, Nat.RecursiveIn O p ∧ D.ListValid B p) ↔
    Nat.RecursiveIn O Jump.haltOracle := by
  constructor
  · intro all
    apply (affine_partial_degree hB O).mp
    intro R J _ _ k D
    obtain ⟨p,hp,ok⟩ := all R J k D
    exact D.list_to_decision hp ok
  · intro ho R J _ _ k D
    obtain ⟨p,hp,ok,_⟩ := D.list_exact hB ho
    exact ⟨p,hp,ok⟩

end
end FixedQuery.Astra
