import Extensions.Astra0031

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Nat.Partrec (Code)
open Direct Raw Numerical

variable {O : Set (ℕ →. ℕ)} {n : ℕ}

theorem line_halting_avoid (ho : Nat.RecursiveIn O Jump.haltOracle)
    {bad : ℕ → Prop}
    (hc : ∃ p : ℕ →. ℕ, Partrec p ∧ ∀ w, bad w ↔ (p w).Dom) :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn O f ∧
      ∀ z C, C ∈ f z ↔
        ¬ bad (Nat.pair z C) ∧ ∀ i < C, bad (Nat.pair z i) := by
  obtain ⟨p,hp,he⟩ := hc
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hp)
  let key (w : ℕ) := Nat.pair (Encodable.encode c) w
  have hk : Computable key :=
    Computable.encode.comp ((const c).pair Computable.id)
  have hk' : Nat.RecursiveIn O (fun w => Part.some (key w)) :=
    RecursiveIn.iff_nat.mp hk.computableIn
  have flip : Computable (fun y : ℕ => 1 - y) :=
    Primrec.nat_sub.to_comp.comp (const 1) Computable.id
  have hf : Nat.RecursiveIn O (fun y => Part.some (1 - y)) :=
    RecursiveIn.iff_nat.mp flip.computableIn
  have ht : Nat.RecursiveIn O
      (fun w => Part.some (if bad w then 1 else 0)) := by
    apply (hf.comp (ho.comp hk')).of_eq
    intro w
    by_cases hw : bad w <;>
      simp [Jump.haltOracle,Jump.halts,Jump.machine,key,Nat.unpair_pair,hc,← he,hw]
  refine ⟨_,ht.rfind,fun z C => ?_⟩
  constructor
  · intro h
    obtain ⟨hs,hm⟩ := Nat.mem_rfind.mp h
    constructor
    · intro hb
      simp [hb] at hs
    · intro i hi
      by_contra hb
      have h' := @hm i hi
      simp [hb] at h'
  · rintro ⟨hs,hm⟩
    apply Nat.mem_rfind.mpr
    constructor
    · simp [hs]
    · intro i hi
      simp [hm i hi]

theorem line_vector_program (check : ℕ → Vec n → Bool)
    (hc : Computable₂ check) :
    ∃ p : ℕ →. ℕ, Partrec p ∧
      ∀ w, (∃ x, check w x = true) ↔ (p w).Dom := by
  obtain ⟨f,hf,hs,hh⟩ := Wiring.inverse check hc (fun _ => 0) (const 0)
  have hp : Partrec (fun w => (f w 0).map fun _ => 0) :=
    (hf.comp Computable.id (const 0)).map (const 0)
  refine ⟨_,hp,fun w => ?_⟩
  change (∃ x, check w x = true) ↔ (f w 0).Dom
  constructor
  · rintro ⟨x,hx⟩
    exact hh w 0 x hx rfl
  · intro hd
    exact ⟨_,(hs w 0 _ (Part.get_mem hd)).1⟩

theorem line_sum_computable {X : Type} [Primcodable X]
    {g : Fin n → X → ℕ} (hg : ∀ j, Computable (g j)) :
    Computable (fun x => ∑ j, g j x) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    exact const 0
  | succ k ih =>
    simp only [Fin.sum_univ_succ]
    exact Primrec.nat_add.to_comp.comp (hg 0)
      (ih (g := fun j => g j.succ) (fun j => hg j.succ))

def LineBoxFits (F : ℕ → ℕ → Set (Vec n)) (size : ℕ → ℕ → ℕ)
    (z C : ℕ) : Prop :=
  ∀ b x, x ∈ F z b → (∑ j, x j) < size C b

theorem line_find_box (ho : Nat.RecursiveIn O Jump.haltOracle)
    (F : ℕ → ℕ → Set (Vec n)) (size : ℕ → ℕ → ℕ)
    (hF : Computable₂ (fun z (y : Vec (n+1)) =>
      decide ((fun j : Fin n => y j.succ) ∈ F z (y 0))))
    (hs : Computable₂ size) :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn O f ∧
      ∀ z C, C ∈ f z ↔
        LineBoxFits F size z C ∧ ∀ i < C, ¬ LineBoxFits F size z i := by
  let check (w : ℕ) (y : Vec (n+1)) :=
    decide ((fun j : Fin n => y j.succ) ∈ F w.unpair.1 (y 0)) &&
      decide (size w.unpair.2 (y 0) ≤ ∑ j : Fin n, y j.succ)
  have hsum : Computable (fun y : Vec (n+1) => ∑ j : Fin n, y j.succ) :=
    line_sum_computable (g := fun j (y : Vec (n+1)) => y j.succ)
      (fun j => (Wiring.coord_primrec j.succ).to_comp)
  have hc : Computable₂ check := by
    apply Computable₂.mk
    exact Primrec.and.to_comp.comp
      (hF.comp (fst.comp (unpair.comp fst)) snd)
      (Primrec.nat_le.decide.to_comp.comp
        (hs.comp (snd.comp (unpair.comp fst))
          ((Wiring.coord_primrec 0).to_comp.comp snd))
        (hsum.comp snd))
  have hb (w : ℕ) :
      (¬ LineBoxFits F size w.unpair.1 w.unpair.2) ↔
        ∃ y, check w y = true := by
    unfold LineBoxFits
    push Not
    constructor
    · rintro ⟨b,x,hx,hg⟩
      refine ⟨lineCons b x,?_⟩
      simp only [check,Bool.and_eq_true,decide_eq_true_iff]
      simpa [lineCons] using And.intro hx hg
    · rintro ⟨y,hy⟩
      simp only [check,Bool.and_eq_true,decide_eq_true_iff] at hy
      exact ⟨y 0,fun j => y j.succ,hy⟩
  obtain ⟨p,hp,he⟩ := line_vector_program check hc
  obtain ⟨f,hf,h⟩ := line_halting_avoid ho
    (bad := fun w => ¬ LineBoxFits F size w.unpair.1 w.unpair.2)
    ⟨p,hp,fun w => (hb w).trans (he w)⟩
  refine ⟨f,hf,fun z C => ?_⟩
  simpa only [Nat.unpair_pair,not_not] using h z C

theorem line_find_box_domain {F : ℕ → ℕ → Set (Vec n)}
    {size : ℕ → ℕ → ℕ} {f : ℕ →. ℕ}
    (h : ∀ z C, C ∈ f z ↔
      LineBoxFits F size z C ∧ ∀ i < C, ¬ LineBoxFits F size z i)
    (z : ℕ) : (f z).Dom ↔ ∃ C, LineBoxFits F size z C := by
  constructor
  · intro hd
    obtain ⟨C,hC⟩ := Part.dom_iff_mem.mp hd
    exact ⟨C,((h z C).mp hC).1⟩
  · intro he
    exact Part.dom_iff_mem.mpr ⟨Nat.find he,(h z _).mpr
      ⟨Nat.find_spec he,fun _ hi => Nat.find_min he hi⟩⟩

end
end FixedQuery.Astra
