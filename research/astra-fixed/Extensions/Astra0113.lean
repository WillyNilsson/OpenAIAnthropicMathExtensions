import Extensions.Astra0112

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Raw
open Nat.Partrec (Code)

variable {R J : Type} {n B : ℕ} {O : Set (ℕ →. ℕ)}

theorem AffineBoxData.rejection_key [Fintype R] [Fintype J]
    (D : AffineBoxData R J n) (hB : 2 ≤ B) (A : Prop) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ z v,
      Jump.halts (g (Nat.pair z v)) ↔
        ∃ b k, 0 ∈ Code.evaln k (Jump.decodeCode v) b ∧
          (A → (D.fiber B z b).Nonempty) := by
  let check (w : ℕ) (y : Vec (n+2)) :=
    decide (Code.evaln (y (0 : Fin (n+1)).succ)
      (Jump.decodeCode w.unpair.2) (y 0) = some 0) &&
    decide (A → (fun j : Fin n => y j.succ.succ) ∈
      D.fiber B w.unpair.1 (y 0))
  have hc : Computable₂ check := by
    apply Computable₂.mk
    have ev : Computable (fun p : ℕ × Vec (n+2) =>
        Code.evaln (p.2 (0 : Fin (n+1)).succ)
          (Jump.decodeCode p.1.unpair.2) (p.2 0)) :=
      Code.primrec_evaln.to_comp.comp
        ((((Wiring.coord_primrec (0 : Fin (n+1)).succ).to_comp.comp snd).pair
          (Jump.decodeCode_computable.comp (snd.comp (unpair.comp fst)))).pair
          ((Wiring.coord_primrec 0).to_comp.comp snd))
    refine Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp ev (const (some 0))) ?_
    have mem := D.member (X := ℕ × Vec (n+2)) hB
      (fun p => p.1.unpair.1) (fun p => p.2 0)
      (fun p j => p.2 j.succ.succ)
      (fst.comp (unpair.comp fst))
      ((Wiring.coord_primrec 0).to_comp.comp snd)
      (fun j => (Wiring.coord_primrec j.succ.succ).to_comp.comp snd)
    by_cases h : A
    · exact mem.decide.of_eq fun p => by simp [h]
    · exact (const true).of_eq fun p => by simp [h]
  obtain ⟨p,hp,he⟩ := line_vector_program check hc
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hp)
  let g (w : ℕ) := Nat.pair (Encodable.encode c) w
  have hg : Computable g :=
    Computable.encode.comp ((const c).pair Computable.id)
  have key (w : ℕ) : Jump.halts (g w) ↔ ∃ y, check w y = true := by
    simp [g,Jump.halts,Jump.machine,hc,← he]
  refine ⟨g,hg,fun z v => ?_⟩
  rw [key]
  simp only [check,Nat.unpair_pair,Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨y,ev,mem⟩
    exact ⟨y 0,y (0 : Fin (n+1)).succ,ev,fun h => ⟨_,mem h⟩⟩
  · rintro ⟨b,k,ev,hit⟩
    obtain ⟨x,hx⟩ : ∃ x : Vec n, A → x ∈ D.fiber B z b := by
      by_cases h : A
      · obtain ⟨x,hx⟩ := hit h
        exact ⟨x,fun _ => hx⟩
      · exact ⟨fun _ => 0,fun ha => (h ha).elim⟩
    have eq : Code.evaln k (Jump.decodeCode v) b = some 0 := ev
    refine ⟨lineCons b (lineCons k x),?_⟩
    simpa only [lineCons,Fin.cases_zero,Fin.cases_succ] using And.intro eq hx

theorem line_halting_implication (ho : Nat.RecursiveIn O Jump.haltOracle)
    {v : ℕ → ℕ} (hv : Nat.RecursiveIn O (fun z => Part.some (v z)))
    {g h : ℕ → ℕ} (hg : Computable g) (hh : Computable h) :
    Nat.RecursiveIn O (fun z => Part.some
      (if Jump.halts (g (Nat.pair z (v z))) →
          Jump.halts (h (Nat.pair z (v z))) then 0 else 1)) := by
  have hi : Nat.RecursiveIn O (fun z => Part.some z) :=
    RecursiveIn.iff_nat.mp
      (show Computable (fun z : ℕ => z) from Computable.id).computableIn
  have hseq (f : ℕ → ℕ) (x : Part ℕ) :
      (Part.some f <*> x) = x.map f := by
    change (pure f <*> x) = Functor.map f x
    exact pure_seq f x
  have ask {k : ℕ → ℕ} (hk : Computable k) :
      Nat.RecursiveIn O (fun z => Jump.haltOracle (k (Nat.pair z (v z)))) := by
    have idx : Nat.RecursiveIn O (fun w => Part.some (k w)) :=
      RecursiveIn.iff_nat.mp hk.computableIn
    apply (ho.comp (idx.comp (hi.pair hv))).of_eq
    intro z
    simp [hseq]
  have sub : Computable (fun w : ℕ => w.unpair.2 - w.unpair.1) :=
    Primrec.nat_sub.to_comp.comp (snd.comp unpair) (fst.comp unpair)
  have post : Nat.RecursiveIn O
      (fun w : ℕ => Part.some (w.unpair.2 - w.unpair.1)) :=
    RecursiveIn.iff_nat.mp sub.computableIn
  apply (post.comp ((ask hg).pair (ask hh))).of_eq
  intro z
  by_cases a : Jump.halts (g (Nat.pair z (v z))) <;>
    by_cases b : Jump.halts (h (Nat.pair z (v z))) <;>
      simp [Jump.haltOracle,hseq,a,b]

def AffineBoxData.TotalValid (D : AffineBoxData R J n) (B : ℕ)
    (p : ℕ →. ℕ) : Prop :=
  D.Valid B p ∧ ∀ z, (p z).Dom

theorem affine_total_promise_inf_lower (hB : 2 ≤ B)
    (all : ∀ (R J : Type) [Fintype R] [Fintype J] (n : ℕ)
      (D : AffineBoxData R J n),
      ∃ p : ℕ →. ℕ, Nat.RecursiveIn O p ∧ D.TotalValid B p) :
    Nat.RecursiveIn O Jump.infOracle := by
  have ho : Nat.RecursiveIn O Jump.haltOracle := by
    apply (affine_partial_degree hB O).mp
    intro R J _ _ k D
    obtain ⟨p,hp,ok,_⟩ := all R J k D
    exact ⟨p,hp,ok⟩
  obtain ⟨r,d,T,truth⟩ := line_domain_tall hB
  let D := (boxOfTemplate T).tall
  obtain ⟨p,hp,valid,total⟩ := all _ _ (d+1) D
  choose v hv using fun z => Part.dom_iff_mem.mp (total z)
  have hv' : Nat.RecursiveIn O (fun z => Part.some (v z)) :=
    hp.of_eq (fun z => Part.eq_some_iff.mpr (hv z))
  obtain ⟨g,hg,eg⟩ := D.rejection_key hB False
  obtain ⟨h,hh,eh⟩ := D.rejection_key hB True
  apply (line_halting_implication ho hv' hg hh).of_eq
  intro z
  let Q (b : ℕ) := (D.fiber B z b).Nonempty
  have univ : (∀ b, Q b) ↔ Runs.InfDomain (Jump.decodeCode z) :=
    (truth z).2
  have correct (miss : ¬ ∀ b, Q b) :
      Compiler.Decides (Jump.decodeCode (v z)) Q := by
    have fin : ∀ b, (D.fiber B z b).Finite :=
      (truth z).1.mpr (fun inf => miss (univ.mpr inf))
    obtain ⟨c,hc,ok⟩ := valid z fin
    rw [Part.eq_some_iff.mpr (hv z),Part.mem_some_iff] at hc
    rw [← hc,Jump.decodeCode_encode]
    exact ok
  have test := line_rejection_test Q (Jump.decodeCode (v z)) correct
  rw [Jump.infOracle,← univ,eg,eh]
  simp only [false_implies,true_implies,and_true]
  by_cases hq : ∀ b, Q b
  · rw [if_pos (test.mp hq),if_pos hq]
  · rw [if_neg (mt test.mpr hq),if_neg hq]

end
end FixedQuery.Astra
