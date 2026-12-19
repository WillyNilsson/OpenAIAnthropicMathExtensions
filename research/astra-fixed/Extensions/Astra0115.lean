import Extensions.Astra0114

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Raw
open Nat.Partrec (Code)
open Encodable (encode)

variable {R J : Type} {n B : ℕ} {O : Set (ℕ →. ℕ)}

theorem line_halt_finite_domain :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ z,
      (lineProgramDomain (f z)).Finite ∧
      ((lineProgramDomain (f z)).Nonempty ↔ Jump.halts z) := by
  have hc : Computable₂ (fun (_ : ℕ) (_ : Vec 1) => false) := by
    apply Computable₂.mk
    exact const false
  obtain ⟨p,hp,he⟩ := line_vector_program _ hc
  obtain ⟨d,hd⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hp)
  let pick (z i : ℕ) := cond (decide (i = 0)) (Jump.machine z) d
  have hm : Computable Jump.machine :=
    (Primrec.ofNat Code).to_comp.comp (fst.comp unpair)
  have hpick : Computable₂ pick :=
    Computable.cond (Primrec.eq.decide.to_comp.comp snd (const 0))
      (hm.comp fst) (const d)
  have run {F : Code → ℕ →. ℕ} (h : Partrec₂ F) :
      Partrec₂ (fun z i => F (pick z i) z.unpair.2) := by
    have a : Computable (fun x : ℕ × ℕ => pick x.1 x.2) := hpick
    exact h.comp a (snd.comp (unpair.comp fst))
  obtain ⟨g,hg,eg⟩ := Runs.specialize_program (run Code.eval_part)
  refine ⟨fun z => encode (g z),Computable.encode.comp hg,fun z => ?_⟩
  have spec (i : ℕ) :
      i ∈ lineProgramDomain (encode (g z)) ↔ i = 0 ∧ Jump.halts z := by
    by_cases hi : i = 0
    · simp [lineProgramDomain,Jump.halts,Jump.machine,eg,pick,hi]
    · simp [lineProgramDomain,Jump.halts,Jump.machine,eg,pick,hi,hd,← he]
  refine ⟨(Set.finite_singleton 0).subset (fun i hi => ((spec i).mp hi).1),?_⟩
  constructor
  · rintro ⟨i,hi⟩
    exact ((spec i).mp hi).2
  · exact fun h => ⟨0,(spec 0).mpr ⟨rfl,h⟩⟩

theorem AffineBoxData.halt_pullback (D : AffineBoxData R J n)
    {f : ℕ → ℕ} (hf : Computable f)
    (fin : ∀ z b, (D.fiber B (f z) b).Finite)
    (hit : ∀ z, (D.fiber B (f z) 0).Nonempty ↔ Jump.halts z)
    {p : ℕ →. ℕ} (hp : Nat.RecursiveIn O p) (ok : D.Valid B p) :
    Nat.RecursiveIn O Jump.haltOracle := by
  choose c hc he using fun z => ok (f z) (fin z)
  have idx : Nat.RecursiveIn O (fun z => Part.some (f z)) :=
    RecursiveIn.iff_nat.mp hf.computableIn
  have hbind (a : ℕ) (g : ℕ → Part ℕ) :
      (Part.some a >>= g) = g a := by simp
  have code : Nat.RecursiveIn O (fun z => Part.some (encode (c z))) := by
    apply (hp.comp idx).of_eq
    intro z
    exact (hbind (f z) (fun i => p i)).trans (Part.eq_some_iff.mpr (hc z))
  have cv : Computable (fun y : ℕ => 1-y) :=
    Primrec.nat_sub.to_comp.comp (const 1) Computable.id
  have run {F : Code → ℕ →. ℕ} (h : Partrec₂ F) :
      Partrec (fun v : ℕ =>
        (F (Jump.decodeCode v) 0).map (fun y => 1-y)) :=
    (h.comp Jump.decodeCode_computable (const 0)).map (cv.comp snd).to₂
  apply ((Partrec.nat_iff.mp (run Code.eval_part)).recursiveIn.comp code).of_eq
  intro z
  obtain ⟨r,hr⟩ := Part.dom_iff_mem.mp ((he z).total 0)
  have e := (he z).spec 0
  rw [Part.eq_some_iff.mpr hr,Part.mem_some_iff,hit z] at e
  simp [Jump.decodeCode_encode,Part.eq_some_iff.mpr hr,Jump.haltOracle]
  split <;> rename_i h
  · have hne : 0 ≠ r := fun eq => e.mp eq h
    omega
  · have eq := e.mpr h
    omega

theorem AffineBoxData.tall_total_test [Fintype R] [Fintype J]
    (D : AffineBoxData R J n) (hB : 2 ≤ B)
    (ho : Nat.RecursiveIn O Jump.haltOracle)
    {p : ℕ →. ℕ} (hp : Nat.RecursiveIn O p)
    (ok : D.tall.TotalValid B p) :
    Nat.RecursiveIn O (fun z => Part.some
      (if (D.fiber B z 0).Infinite then 0 else 1)) := by
  choose v hv using fun z => Part.dom_iff_mem.mp (ok.2 z)
  have hv' : Nat.RecursiveIn O (fun z => Part.some (v z)) :=
    hp.of_eq (fun z => Part.eq_some_iff.mpr (hv z))
  obtain ⟨g,hg,eg⟩ := D.tall.rejection_key hB False
  obtain ⟨h,hh,eh⟩ := D.tall.rejection_key hB True
  apply (line_halting_implication ho hv' hg hh).of_eq
  intro z
  let Q (b : ℕ) := (D.tall.fiber B z b).Nonempty
  have univ : (∀ b, Q b) ↔ (D.fiber B z 0).Infinite :=
    D.tall_unbounded B z
  have correct (miss : ¬ ∀ b, Q b) :
      Compiler.Decides (Jump.decodeCode (v z)) Q := by
    have fin := (D.tall_finite B z).mpr (not_not.mp (mt univ.mpr miss))
    obtain ⟨c,hc,spec⟩ := ok.1 z fin
    rw [Part.eq_some_iff.mpr (hv z),Part.mem_some_iff] at hc
    rw [← hc,Jump.decodeCode_encode]
    exact spec
  have test := line_rejection_test Q (Jump.decodeCode (v z)) correct
  rw [← univ,eg,eh]
  simp only [false_implies,true_implies,and_true]
  by_cases hq : ∀ b, Q b
  · rw [if_pos (test.mp hq),if_pos hq]
  · rw [if_neg (mt test.mpr hq),if_neg hq]

theorem line_single_compiler_degrees (hB : 2 ≤ B) :
    ∃ (r d : ℕ) (T : Promise.Template r d), ∀ O : Set (ℕ →. ℕ),
      ((∃ p : ℕ →. ℕ, Nat.RecursiveIn O p ∧
        (boxOfTemplate T).tall.Valid B p) ↔ Nat.RecursiveIn O Jump.haltOracle) ∧
      ((∃ p : ℕ →. ℕ, Nat.RecursiveIn O p ∧
        (boxOfTemplate T).tall.TotalValid B p) ↔ Nat.RecursiveIn O Jump.infOracle) := by
  obtain ⟨r,d,T,_,ok⟩ := line_domain_template hB
  obtain ⟨f,hf,spec⟩ := line_halt_finite_domain
  let D := boxOfTemplate T
  have old (z : ℕ) : (D.fiber B z 0).Finite ↔ (lineProgramDomain z).Finite := by
    unfold D
    rw [boxOfTemplate_fiber]
    exact (ok z 0).2.2.1
  have fin (z : ℕ) : ∀ b, (D.tall.fiber B (f z) b).Finite :=
    (D.tall_finite B (f z)).mpr ((old (f z)).mpr (spec z).1)
  have hit (z : ℕ) : (D.tall.fiber B (f z) 0).Nonempty ↔ Jump.halts z := by
    have eq : (D.fiber B (f z) 0).Nonempty ↔ (lineProgramDomain (f z)).Nonempty := by
      unfold D
      rw [boxOfTemplate_fiber]
      exact (ok (f z) 0).2.2.2
    rw [← (spec z).2,← eq]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,_,_⟩ := (D.tall_expand B (f z) 0 y).mp hy
      exact ⟨x,hx⟩
    · rintro ⟨x,hx⟩
      exact ⟨_,(D.tall_mem B (f z) 0 (∑ j, x j) x).mpr ⟨hx,by simp⟩⟩
  refine ⟨r,d,T,fun O => ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  · rintro ⟨p,hp,valid⟩
    exact D.tall.halt_pullback hf fin hit hp valid
  · intro ho
    obtain ⟨p,hp,valid,_⟩ := D.tall.compile_exact hB ho
    exact ⟨p,hp,valid⟩
  · rintro ⟨p,hp,valid⟩
    have ho := D.tall.halt_pullback hf fin hit hp valid.1
    apply (D.tall_total_test hB ho hp valid).of_eq
    intro z
    have eq : (D.fiber B z 0).Infinite ↔ Runs.InfDomain (Jump.decodeCode z) :=
      (not_congr (old z)).trans (lineProgramDomain_infinite z).symm
    simp only [Jump.infOracle,eq]
  · intro ho
    obtain ⟨g,hg,valid,_⟩ := D.tall.compile_total hB ho .zero
    exact ⟨_,hg,fun z hz => ⟨g z,by simp,valid z hz⟩,fun _ => trivial⟩

end
end FixedQuery.Astra
