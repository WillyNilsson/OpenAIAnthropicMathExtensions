import Extensions.Astra0033

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Raw
open Nat.Partrec (Code)

variable {R J X : Type} {n B : ℕ} {O : Set (ℕ →. ℕ)}

structure AffineBoxData (R J : Type) (n : ℕ) where
  matrix : ℕ → R → Fin n → ℤ
  col : J → Fin n
  origin : ℕ → R → ℤ
  slope : ℕ → R → ℤ
  matrix_comp : ∀ i j, LineInt (fun z => matrix z i j)
  origin_comp : ∀ i, LineInt (fun z => origin z i)
  slope_comp : ∀ i, LineInt (fun z => slope z i)

def AffineBoxData.fiber (D : AffineBoxData R J n) (B z b : ℕ) : Set (Vec n) :=
  lineFiber B (D.matrix z) D.col (fun i => D.origin z i + (b : ℤ) * D.slope z i)

theorem AffineBoxData.member [Fintype R] [Fintype J] [Primcodable X]
    (D : AffineBoxData R J n) (hB : 2 ≤ B)
    (z b : X → ℕ) (a : X → Vec n)
    (hz : Computable z) (hb : Computable b)
    (ha : ∀ j, Computable (fun x => a x j)) :
    ComputablePred (fun x => a x ∈ D.fiber B (z x) (b x)) :=
  line_affine_member hB (fun x => D.matrix (z x)) D.col
    (fun x => D.origin (z x)) (fun x => D.slope (z x)) b a
    (fun i j => line_int_comp (D.matrix_comp i j) hz)
    (fun i => line_int_comp (D.origin_comp i) hz)
    (fun i => line_int_comp (D.slope_comp i) hz) hb ha

theorem line_size_computable (B d : ℕ) {cost : ℕ → ℕ} (hc : Computable cost) :
    Computable₂ (fun C b => lineBox B d C (cost b)) := by
  have he : Computable (fun p : ℕ × ℕ => (cost p.2 + p.1) * 2 ^ d) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp (hc.comp snd) fst) (const (2 ^ d))
  exact Primrec.nat_mul.to_comp.comp he ((line_power_computable B).comp he)

theorem line_lt_of_sum_lt {x : Vec n} {k : ℕ} (h : (∑ i, x i) < k)
    (j : Fin n) : x j < k :=
  (Finset.single_le_sum (f := x) (fun i _ => Nat.zero_le (x i))
    (Finset.mem_univ j)).trans_lt h

theorem line_box_finite {F : ℕ → ℕ → Set (Vec n)} {size : ℕ → ℕ → ℕ}
    {z C : ℕ} (h : LineBoxFits F size z C) (b : ℕ) :
    (F z b).Finite := by
  let forget (y : Fin n → Fin (size C b)) : Vec n := fun j => (y j).val
  refine (Set.finite_range forget).subset ?_
  intro x hx
  exact ⟨fun j => ⟨x j,line_lt_of_sum_lt (h b x hx) j⟩,rfl⟩

theorem AffineBoxData.find_box [Fintype R] [Fintype J]
    (D : AffineBoxData R J n) (hB : 2 ≤ B)
    (ho : Nat.RecursiveIn O Jump.haltOracle)
    {cost : ℕ → ℕ} (hc : Computable cost) (hl : ∀ b, b ≤ B ^ cost b) :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn O f ∧
      (∀ z C, C ∈ f z ↔
        LineBoxFits (D.fiber B)
          (fun c b => lineBox B (Fintype.card (Option J)) c (cost b)) z C ∧
        ∀ i < C, ¬ LineBoxFits (D.fiber B)
          (fun c b => lineBox B (Fintype.card (Option J)) c (cost b)) z i) ∧
      ∀ z, (f z).Dom ↔ ∀ b, (D.fiber B z b).Finite := by
  have ht : Computable₂ (fun z (y : Vec (n+1)) =>
      decide ((fun j : Fin n => y j.succ) ∈ D.fiber B z (y 0))) := by
    apply Computable₂.mk
    exact (D.member (X := ℕ × Vec (n+1)) hB
      (fun p => p.1) (fun p => p.2 0) (fun p j => p.2 j.succ)
      fst ((Wiring.coord_primrec 0).to_comp.comp snd)
      (fun j => (Wiring.coord_primrec j.succ).to_comp.comp snd)).decide
  obtain ⟨f,hf,h⟩ := line_find_box ho (D.fiber B) _ ht
    (line_size_computable B (Fintype.card (Option J)) hc)
  refine ⟨f,hf,h,fun z => ?_⟩
  rw [line_find_box_domain h z]
  constructor
  · rintro ⟨C,hC⟩
    exact line_box_finite hC
  · exact affine_fiber_bound hB (D.matrix z) D.col
      (D.origin z) (D.slope z) cost hl

theorem line_vector_exists [Primcodable X] (n : ℕ)
    (P : X → Vec n → Prop) {u : X → ℕ} (hu : Computable u)
    (hp : ∀ (Y : Type) [Primcodable Y] (f : Y → X) (a : Y → Vec n),
      Computable f → (∀ j, Computable (fun y => a y j)) →
      ComputablePred (fun y => P (f y) (a y))) :
    ComputablePred (fun x => ∃ a : Vec n, (∀ j, a j < u x) ∧ P x a) := by
  induction n generalizing X with
  | zero =>
    refine (hp X (fun x => x) (fun _ _ => 0) Computable.id
      (fun _ => const 0)).of_eq fun x => ?_
    constructor
    · exact fun h => ⟨fun _ => 0,fun j => Fin.elim0 j,h⟩
    · rintro ⟨a,_,ha⟩
      have he : a = fun _ => 0 := funext fun j => Fin.elim0 j
      rw [he] at ha
      exact ha
  | succ n ih =>
    have ht : ComputablePred (fun p : X × ℕ =>
        ∃ a : Vec n, (∀ j, a j < u p.1) ∧ P p.1 (lineCons p.2 a)) := by
      refine ih (X := X × ℕ) (P := fun p a => P p.1 (lineCons p.2 a))
        (u := fun p => u p.1) (hu.comp fst) ?_
      intro Y _ f a hf ha
      refine hp Y (fun y => (f y).1) (fun y => lineCons (f y).2 (a y))
        (fst.comp hf) ?_
      intro j
      cases j using Fin.cases with
      | zero => simpa [lineCons] using snd.comp hf
      | succ j => simpa [lineCons] using ha j
    refine (line_bounded_exists (P := fun x i =>
      ∃ a : Vec n, (∀ j, a j < u x) ∧ P x (lineCons i a)) hu ht).of_eq
        fun x => ?_
    constructor
    · rintro ⟨i,hi,a,ha,h⟩
      refine ⟨lineCons i a,?_,h⟩
      intro j
      cases j using Fin.cases with
      | zero => simpa [lineCons] using hi
      | succ j => simpa [lineCons] using ha j
    · rintro ⟨a,ha,h⟩
      refine ⟨a 0,ha 0,fun j => a j.succ,fun j => ha j.succ,?_⟩
      have he : lineCons (a 0) (fun j : Fin n => a j.succ) = a := by
        funext j
        cases j using Fin.cases <;> simp [lineCons]
      rw [he]
      exact h

theorem AffineBoxData.factory [Fintype R] [Fintype J]
    (D : AffineBoxData R J n) (hB : 2 ≤ B)
    {size : ℕ → ℕ → ℕ} (hs : Computable₂ size) :
    ∃ make : ℕ × ℕ → Code, Computable make ∧
      ∀ z C, LineBoxFits (D.fiber B) size z C →
        Compiler.Decides (make (z,C)) (fun b => (D.fiber B z b).Nonempty) := by
  let P (p : (ℕ × ℕ) × ℕ) :=
    ∃ a : Vec n, (∀ j, a j < size p.1.2 p.2) ∧ a ∈ D.fiber B p.1.1 p.2
  have hc : ComputablePred P := by
    refine line_vector_exists n
      (fun (p : (ℕ × ℕ) × ℕ) a => a ∈ D.fiber B p.1.1 p.2)
      (u := fun p => size p.1.2 p.2) (hs.comp (snd.comp fst) snd) ?_
    intro Y _ f a hf ha
    exact D.member hB (fun y => (f y).1.1) (fun y => (f y).2) a
      (fst.comp (fst.comp hf)) (snd.comp hf) ha
  let bit (p : ℕ × ℕ) (b : ℕ) := (decide (P (p,b))).toNat
  have hb : Computable₂ bit := (Primrec.dom_finite Bool.toNat).to_comp.comp hc.decide
  have hp : Partrec₂ (fun p b => Part.some (bit p b)) := hb.partrec
  obtain ⟨make,hm,he⟩ := Runs.specialize_program hp
  refine ⟨make,hm,fun z C h => ⟨fun b => ?_,fun b => ?_⟩⟩
  · rw [he]
    trivial
  · have hh : P ((z,C),b) ↔ (D.fiber B z b).Nonempty := by
      constructor
      · rintro ⟨a,_,ha⟩
        exact ⟨a,ha⟩
      · rintro ⟨a,ha⟩
        exact ⟨a,line_lt_of_sum_lt (h b a ha),ha⟩
    rw [he,Part.mem_some_iff,← hh]
    by_cases ht : P ((z,C),b) <;> simp [bit,ht]

end
end FixedQuery.Astra
