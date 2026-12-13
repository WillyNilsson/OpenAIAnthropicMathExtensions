import Extensions.Twin
import Extensions.Components
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! Two optional vertices in the shrinking model. A resource specifies a
finite terminal support and two availability bits. The only possible
empty terminal support is the pure pair. We include singletons with
nonempty support as harmless resources when they offer no pair. -/
namespace Extensions.Duo
open Finset Partition Choice
noncomputable section

abbrev Kind := Bool × Bool
abbrev Slot := Σ _ : Kind, ℕ
abbrev Place (E V : Type*) := E × Slot × V × V

def amounts (i j l n : ℕ) (t : Kind) :=
  if t.1 then (if t.2 then n else j) else (if t.2 then l else i)

def slots (m : Kind → ℕ) : Finset Slot := univ.sigma fun t => range (m t)

def accepts (t u : Kind) : Prop :=
  (t.1 = true → u.1 = true) ∧ (t.2 = true → u.2 = true)

instance (t u : Kind) : Decidable (accepts t u) := by unfold accepts; infer_instance

structure Stock (E V : Type*) where
  S : Finset E
  T : Finset V
  U : V
  W : V
  live : T.Nonempty
  left : U ∉ T
  right : W ∉ T
  ne : U ≠ W
  support : E → Finset V
  kind : E → Kind
  fits : ∀ e ∈ S, support e ⊆ T
  valid : ∀ e ∈ S, (support e).Nonempty ∨ kind e = (true,true)

namespace Stock
variable {E V : Type*} [DecidableEq E] [DecidableEq V]
variable (I : Stock E V)


def bare := I.S.filter fun e => I.support e = ∅

def bill (A : Finset V) (t : Kind) := I.S.filter fun e =>
  (I.support e).Nonempty ∧ I.support e ⊆ A ∧ accepts (I.kind e) t

def covered (P : Finset (Finset V)) (tags : Finset V → Kind) (link : Prop)
    [Decidable link] :=
  (P.biUnion fun A => I.bill A (tags A)) ∪ (if link then I.bare else ∅)

def label (A B X : Finset V) : Kind := (decide (A=X),decide (B=X))

/-- A helper is placed into block A, the other in B. Resources inside
one enlarged block are removed before counting crossing resources. -/
def Ordinary (k : ℕ) : Prop :=
  ∀ P, parts P I.T → ∀ A ∈ P, ∀ B ∈ P,
    k*P.card ≤ k + (I.S \ I.covered P (label A B) (A=B)).card

def stock (test : Kind → Prop) [DecidablePred test] (e : E) : ℝ :=
  if (I.support e).Nonempty ∧ test (I.kind e) then 1 else 0

def fee (test : Kind → Prop) [DecidablePred test] :=
  internal I.S I.support (I.stock test)

def base (k : ℕ) (X : Finset V) := (k:ℝ) + I.fee (· = (false,false)) X
def a := I.fee (· = (true,false))
def b := I.fee (· = (false,true))
def g := I.fee (· ≠ (false,false))

omit [DecidableEq E] [DecidableEq V] in
private lemma stock_nn (test : Kind → Prop) [DecidablePred test] (e : E) :
    0 ≤ I.stock test e := by unfold stock; split <;> simp

omit [DecidableEq E] in
private lemma fee_empty (test : Kind → Prop) [DecidablePred test] :
    I.fee test ∅ = 0 := by
  apply sum_eq_zero
  intro i _
  split
  next sub =>
    have e : I.support i = ∅ := Subset.antisymm sub (empty_subset _)
    simp [stock,e]
  rfl

omit [DecidableEq E] in
private lemma fee_merge (test : Kind → Prop) [DecidablePred test] :
    Resource (I.fee test) := by
  constructor
  · intro X
    exact sum_nonneg (fun e _ => by split; exact I.stock_nn test e; exact le_rfl)
  intro A B dis
  have t := internal_supermodular I.S I.support (I.stock test)
    (fun e _ => I.stock_nn test e) A B
  change I.fee test A + I.fee test B ≤ I.fee test (A∪B) + I.fee test (A∩B) at t
  rwa [disjoint_iff_inter_eq_empty.mp dis,I.fee_empty,add_zero] at t

omit [DecidableEq E] in
private lemma fee_whole (test : Kind → Prop) [DecidablePred test] (X : Finset V) :
    Twin.Whole (I.fee test X) := by
  classical
  unfold fee internal stock
  induction I.S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert e S ne ih =>
    rw [sum_insert ne]
    obtain ⟨z,hz⟩ := ih
    split_ifs
    · exact ⟨1+z,by push_cast; rw [hz]⟩
    all_goals exact ⟨z,by rw [hz,zero_add]⟩

omit [DecidableEq E] in
private lemma dom (X : Finset V) : I.a X + I.b X ≤ I.g X := by
  unfold a b g fee internal
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  simp only [stock]
  rcases h : I.kind e with ⟨x,y⟩
  cases x <;> cases y <;> simp
  all_goals split_ifs <;> norm_num

omit [DecidableEq E] in
private lemma prices (X : Finset V) (t : Kind) :
    ((I.bill X t).card:ℝ) = I.fee (· = (false,false)) X +
       if t.1 then (if t.2 then I.g X else I.a X) else if t.2 then I.b X else 0 := by
  have base : ((I.bill X t).card:ℝ) =
    ∑ e ∈ I.S, if (I.support e).Nonempty ∧ I.support e ⊆ X ∧ accepts (I.kind e) t
      then (1:ℝ) else 0 := by simp [bill]
  rw [base]
  rcases t with ⟨u,v⟩
  cases u <;> cases v <;>
    simp only [Bool.false_eq_true,if_false,if_true,add_zero,g,a,b,fee,internal,← sum_add_distrib] <;>
    apply sum_congr rfl <;> intro e he <;>
    simp only [stock,accepts] <;>
    rcases h : I.kind e with ⟨x,y⟩ <;> cases x <;> cases y <;>
    simp <;> split_ifs <;> simp_all


private lemma cover_sub (P : Finset (Finset V)) (tags : Finset V → Kind)
    (link : Prop) [Decidable link] : I.covered P tags link ⊆ I.S := by
  intro e h
  rcases mem_union.mp h with left|right
  · obtain ⟨_,_,h⟩ := mem_biUnion.mp left
    exact (mem_filter.mp h).1
  split_ifs at right
  · exact (mem_filter.mp right).1
  exact False.elim (notMem_empty e right)

private lemma cover_size (P : Finset (Finset V)) (hp : parts P I.T)
    (tags : Finset V → Kind) (link : Prop) [Decidable link] :
    ((I.covered P tags link).card:ℝ) =
    (∑ X ∈ P, ((I.bill X (tags X)).card:ℝ))+(if link then (I.bare.card:ℝ) else 0) := by
  have dis : (P : Set (Finset V)).PairwiseDisjoint (fun X => I.bill X (tags X)) := by
    intro X hx Y hy ne
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨_,⟨z,hz⟩,s,_⟩ := mem_filter.mp he
    exact ne (hp.1.unique X hx Y hy z (s hz) ((mem_filter.mp hf).2.2.1 hz))
  have da : Disjoint (P.biUnion fun X => I.bill X (tags X)) I.bare := by
    apply disjoint_left.mpr
    intro e he hb
    obtain ⟨X,_,hx⟩ := mem_biUnion.mp he
    exact (mem_filter.mp hx).2.1.ne_empty (mem_filter.mp hb).2
  unfold covered
  by_cases h : link
  · simp only [if_pos h,card_union_of_disjoint da,card_biUnion dis,Nat.cast_add,Nat.cast_sum]
  simp only [if_neg h,union_empty,card_biUnion dis,Nat.cast_sum,add_zero]

def limit (k : ℕ) := (k:ℝ) + I.S.card - I.bare.card

private lemma raw {k : ℕ} (ordinary : I.Ordinary k) (P : Finset (Finset V))
    (hP : parts P I.T) (A : Finset V) (ha : A ∈ P) (B : Finset V) (hb : B ∈ P) :
    (∑ X ∈ P, ((k:ℝ)+(I.bill X (label A B X)).card)) +
       (if A=B then (I.bare.card:ℝ) else 0) ≤ k + (I.S.card:ℝ) := by
  have z := ordinary P hP A ha B hb
  have sum := card_sdiff_add_card_eq_card (I.cover_sub P (label A B) (A=B))
  have w : (k:ℝ)*P.card+(I.covered P (label A B) (A=B)).card ≤ k+(I.S.card:ℝ) := by
    exact_mod_cast (show k*P.card+(I.covered P (label A B) (A=B)).card ≤ k+I.S.card by omega)
  rw [I.cover_size P hP] at w
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith


private lemma common {k : ℕ} (ordinary : I.Ordinary k) :
    Twin.Together (I.base k) I.g I.T (I.limit k) := by
  intro P hP A ha
  have t := I.raw ordinary P hP A ha A ha
  have e (X : Finset V) : (k:ℝ)+(I.bill X (label A A X)).card =
      I.base k X+(if A=X then I.g X else 0) := by
    rw [I.prices]
    by_cases h : A=X <;> simp [label,h,base,add_assoc]
  simp only [e,sum_add_distrib,sum_ite_eq,ha,if_true] at t
  unfold limit
  linarith

private lemma apart {k : ℕ} (ordinary : I.Ordinary k) :
    Twin.Apart (I.base k) I.a I.b I.T (I.limit k+I.bare.card) := by
  intro P hP A ha B hb ne
  have t := I.raw ordinary P hP A ha B hb
  have e (X : Finset V) : (k:ℝ)+(I.bill X (label A B X)).card =
      I.base k X+(if A=X then I.a X else 0)+(if B=X then I.b X else 0) := by
    rw [I.prices]
    by_cases h : A=X
    · subst X
      simp [label,ne.symm,base,add_assoc]
    by_cases hh : B=X <;> simp [label,h,hh,base,add_assoc]
  simp only [e,sum_add_distrib,sum_ite_eq,ha,hb,if_true,if_neg ne,add_zero] at t
  unfold limit
  linarith

private lemma mixed {k : ℕ} (ordinary : I.Ordinary k) :
    ∃ i j l n : ℕ, i+j+l+n=k ∧
    ∀ P, parts P I.T →
      (∑ A ∈ P, Twin.singleGain (I.base k) I.a I.b (j+n) (l+n) A) ≤
          I.limit k+I.bare.card-(j+n)-(l+n) ∧
      (∑ A ∈ P, Twin.doubleGain (I.base k) I.a I.b I.g (j+l+n) (j+n) (l+n) A) ≤
          I.limit k-(j+l+n) := by
  refine Twin.whole_profile (I.base k) I.a I.b I.g ?_ (I.fee_merge _) (I.fee_merge _)
    (I.fee_merge _) I.dom _ I.live k (Nat.cast_nonneg I.bare.card) ?_ ?_ (I.fee_whole _)
    (I.fee_whole _) ?_ (I.common ordinary) (I.apart ordinary)
  · intro X Y
    have q := internal_supermodular I.S I.support (I.stock (· = (false,false)))
      (fun e _ => I.stock_nn _ e) X Y
    unfold base fee
    linarith
  · rw [base,I.fee_empty,add_zero]
  · intro X
    obtain ⟨z,hz⟩ := I.fee_whole (· = (false,false)) X
    exact ⟨(k:ℤ)+z, by simp [base,hz]⟩
  · exact ⟨(k:ℤ)+I.S.card-I.bare.card,by simp [limit]⟩


def includeAt (t : Kind) (A : Finset V) :=
  A ∪ (if t.1 then {I.U} else ∅) ∪ (if t.2 then {I.W} else ∅)
def terminals (t : Kind) := I.includeAt t I.T
def ports (e : E) := I.includeAt (I.kind e) (I.support e)

def view (j : Slot) : Graph (Place E V) V where
  nodes := I.terminals j.1
  left a := a.2.2.1
  right a := a.2.2.2
  active a := a.2.1 = j ∧ a.2.2.1 ∈ I.terminals j.1 ∧ a.2.2.2 ∈ I.terminals j.1
  valid _ ha := ha.2

def choices (m : Kind → ℕ) : Finset (Place E V) :=
  let Z := I.terminals (true,true)
  (I.S ×ˢ slots m ×ˢ Z ×ˢ Z).filter fun a =>
    a.2.2.1 ≠ a.2.2.2 ∧ a.2.2.1 ∈ I.ports a.1 ∧ a.2.2.2 ∈ I.ports a.1 ∧
    a.2.2.1 ∈ I.terminals a.2.1.1 ∧ a.2.2.2 ∈ I.terminals a.2.1.1

def pack (m : Kind → ℕ) : Prop :=
  ∃ Z ⊆ I.choices m, Set.InjOn Prod.fst (Z : Set (Place E V)) ∧
    ∀ j ∈ slots m, (I.view j).Connected Z

def Trees (m : Kind → ℕ) : Prop :=
  ∃ Z ⊆ I.choices m, Set.InjOn Prod.fst (Z : Set (Place E V)) ∧
    (∀ j ∈ slots m, (I.view j).Connected Z) ∧
    ∀ a ∈ Z, ¬(I.view a.2.1).Connected (Z.erase a)

omit [DecidableEq E] in
private lemma adds (t : Kind) (A : Finset V) (x : V) :
    x ∈ I.includeAt t A ↔ x ∈ A ∨ (t.1=true ∧ x=I.U) ∨ (t.2=true ∧ x=I.W) := by
  rcases t with ⟨u,v⟩
  cases u <;> cases v <;> simp [includeAt] <;> tauto

omit [DecidableEq E] in
private lemma scope (t : Kind) : I.T ⊆ I.terminals t :=
  fun x hx => (I.adds t I.T x).mpr (.inl hx)

omit [DecidableEq E] in
private lemma allowed (e : E) : I.support e ⊆ I.ports e :=
  fun x hx => (I.adds _ _ x).mpr (.inl hx)

omit [DecidableEq E] in
private lemma wide (t : Kind) : I.terminals t ⊆ I.terminals (true,true) := by
  intro x hx
  rw [terminals,I.adds] at hx ⊢
  rcases hx with h|⟨_,rfl⟩|⟨_,rfl⟩
  · exact .inl h
  · exact .inr (.inl ⟨rfl,rfl⟩)
  exact .inr (.inr ⟨rfl,rfl⟩)

private lemma tested (m : Kind → ℕ) :
    I.pack m ↔ Tests Prod.fst (I.choices m) I.S (total (slots m) I.view) (slots m).card := by
  refine packing_iff (slots m) I.view ?_ (fun a => a.2.1) ?_ _ _ _ ?_
  · intro j _
    exact I.live.mono (I.scope j.1)
  · intro _ _ _ h
    exact h.1
  intro a ha
  exact (mem_product.mp (mem_filter.mp ha).1).1

private def layer (m : Kind → ℕ) (F : Finset E) :=
  options Prod.fst (I.choices m) F

variable {m : Kind → ℕ} {F : Finset E} {j : Slot} {e : E} {x y : V}

private lemma same_option (hs : F ⊆ I.S) (he : e ∈ F) (hj : j ∈ slots m)
    (hx : x ∈ I.ports e) (hy : y ∈ I.ports e)
    (sx : x ∈ I.terminals j.1) (sy : y ∈ I.terminals j.1) :
    (I.view j).block (I.layer m F) x = (I.view j).block (I.layer m F) y := by
  by_cases ne : x = y
  · rw [ne]
  have z : (e,j,x,y) ∈ I.layer m F :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs he,mem_product.mpr ⟨hj,
    mem_product.mpr ⟨I.wide _ sx,I.wide _ sy⟩⟩⟩,ne,hx,hy,sx,sy⟩,he⟩
  exact (I.view j).constant_block _ _ z ⟨rfl,sx,sy⟩

/-- The cliques on the terminal supports define the partition used
in the sufficiency proof. Including the diagonal has no effect on components. -/
private def core : Graph (E × V × V) V where
  nodes := I.T
  left a := a.2.1
  right a := a.2.2
  active a := a.2.1 ∈ I.T ∧ a.2.2 ∈ I.T
  valid _ ha := ha

private def drawn (F : Finset E) :=
  (F ×ˢ I.T ×ˢ I.T).filter fun a => a.2.1 ∈ I.support a.1 ∧ a.2.2 ∈ I.support a.1

private def terminal (F : Finset E) := I.core.classes (I.drawn F)

private def touch (F : Finset E) (B : Finset V) (x : V) : Prop :=
  ∃ e ∈ F, x ∈ I.ports e ∧ (I.support e).Nonempty ∧ I.support e ⊆ B

private def tags (F : Finset E) (B : Finset V) : Kind := by
  classical
  exact (decide (I.touch F B I.U),decide (I.touch F B I.W))

private def link (F : Finset E) : Bool := by
  classical
  exact decide ((∃ e ∈ F, I.support e = ∅) ∨
    ∃ B ∈ I.terminal F, I.touch F B I.U ∧ I.touch F B I.W)

private lemma contained (hs : F ⊆ I.S) :
    F ⊆ I.covered (I.terminal F) (I.tags F) (I.link F=true) := by
  classical
  intro e he
  apply mem_union.mpr
  rcases (I.support e).eq_empty_or_nonempty with emp|ne
  · have z : I.link F = true := by
      unfold link
      exact decide_eq_true (.inl ⟨e,he,emp⟩)
    right
    rw [if_pos z]
    exact mem_filter.mpr ⟨hs he,emp⟩
  left
  obtain ⟨x,hx⟩ := ne
  have tx := I.fits e (hs he) hx
  let B := I.core.block (I.drawn F) x
  have hb : B ∈ I.terminal F := mem_image.mpr ⟨x,tx,rfl⟩
  have fit : I.support e ⊆ B := by
    intro y hy
    have ty := I.fits e (hs he) hy
    apply I.core.mem_block.mpr
    refine ⟨ty,fun f hf => hf (e,x,y) ?_ ⟨tx,ty⟩⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨he,mem_product.mpr ⟨tx,ty⟩⟩,hx,hy⟩
  refine mem_biUnion.mpr ⟨B,hb,mem_filter.mpr ⟨hs he,⟨x,hx⟩,fit,?_,?_⟩⟩
  · intro h
    have hit : I.U ∈ I.ports e := (I.adds _ _ _).mpr (.inr (.inl ⟨h,rfl⟩))
    exact decide_eq_true (show I.touch F B I.U from ⟨e,he,hit,⟨x,hx⟩,fit⟩)
  intro h
  have hit : I.W ∈ I.ports e := (I.adds _ _ _).mpr (.inr (.inr ⟨h,rfl⟩))
  exact decide_eq_true (show I.touch F B I.W from ⟨e,he,hit,⟨x,hx⟩,fit⟩)

private lemma from_terminal (hs : F ⊆ I.S) (hj : j ∈ slots m) :
    I.core.Constant (I.drawn F) ((I.view j).block (I.layer m F)) := by
  rintro ⟨e,x,y⟩ h a
  obtain ⟨u,hx,hy⟩ := mem_filter.mp h
  have he : e ∈ F := (mem_product.mp u).1
  exact I.same_option hs he hj (I.allowed e hx) (I.allowed e hy)
    (I.scope _ a.1) (I.scope _ a.2)

private lemma same_touch {B : Finset V} (hs : F ⊆ I.S) (hj : j ∈ slots m)
    (hb : B ∈ I.terminal F) (hx : x ∈ B) (hy : I.touch F B y)
    (sy : y ∈ I.terminals j.1) :
    (I.view j).block (I.layer m F) x = (I.view j).block (I.layer m F) y := by
  obtain ⟨e,he,ey,⟨z,hz⟩,fit⟩ := hy
  have h := I.same_option hs he hj (I.allowed e hz) ey
    (I.scope _ (I.fits e (hs he) hz)) sy
  obtain ⟨u,_,rfl⟩ := mem_image.mp hb
  have h1 := (I.core.mem_block.mp hx).2 _ (I.from_terminal hs hj)
  have h2 := (I.core.mem_block.mp (fit hz)).2 _ (I.from_terminal hs hj)
  exact (h1.symm.trans h2).trans h


private def width (t : Kind) (z : Bool) : ℕ :=
  if t.1 then (if t.2 then (if z then 1 else 2) else 1) else if t.2 then 1 else 0

private def shares (t r : Kind) : Prop :=
  (t.1=true ∧ r.1=true) ∨ (t.2=true ∧ r.2=true)

private instance (t r : Kind) : Decidable (shares t r) := by unfold shares; infer_instance

private def upper (F : Finset E) (t : Kind) :=
  ((I.terminal F).filter (fun B => ¬shares t (I.tags F B))).card + width t (I.link F)

private lemma same_link (hs : F ⊆ I.S) (hj : j ∈ slots m)
    (hu : j.1.1=true) (hw : j.1.2=true) (eq : I.link F = true) :
    (I.view j).block (I.layer m F) I.U = (I.view j).block (I.layer m F) I.W := by
  classical
  have v1 : I.U ∈ I.terminals j.1 := (I.adds _ _ _).mpr (.inr (.inl ⟨hu,rfl⟩))
  have v2 : I.W ∈ I.terminals j.1 := (I.adds _ _ _).mpr (.inr (.inr ⟨hw,rfl⟩))
  unfold link at eq
  rcases of_decide_eq_true eq with ⟨e,he,emp⟩|⟨B,hB,hit1,hit2⟩
  · have kind : I.kind e = (true,true) := (I.valid e (hs he)).resolve_left
      (fun a => a.ne_empty emp)
    exact I.same_option hs he hj
      ((I.adds _ _ _).mpr (.inr (.inl ⟨by rw [kind],rfl⟩)))
      ((I.adds _ _ _).mpr (.inr (.inr ⟨by rw [kind],rfl⟩))) v1 v2
  obtain ⟨x,hx⟩ := (I.core.classes_parts (I.drawn F)).1.live B hB
  exact (I.same_touch hs hj hB hx hit1 v1).symm.trans (I.same_touch hs hj hB hx hit2 v2)

private lemma component_cap (hs : F ⊆ I.S) (hj : j ∈ slots m) :
    (I.view j).count (I.layer m F) ≤ I.upper F j.1 := by
  classical
  let f := (I.view j).block (I.layer m F)
  let lbl := fun B : Finset V => if hb : B.Nonempty then f hb.choose else ∅
  let M := (I.terminal F).filter fun B => ¬shares j.1 (I.tags F B)
  let A := if j.1.1=true then {f I.U} else (∅ : Finset (Finset V))
  let B := if j.1.2=true then {f I.W} else (∅ : Finset (Finset V))
  have l (h : j.1.1=true) : f I.U ∈ A := by simp [A,h]
  have r (h : j.1.2=true) : f I.W ∈ B := by simp [B,h]
  have bound : (A ∪ B).card ≤ width j.1 (I.link F) := by
    by_cases h : j.1.1=true
    · by_cases d : j.1.2=true
      · by_cases e : I.link F=true
        · have eq : f I.U = f I.W := I.same_link hs hj h d e
          simp [width,h,d,e,A,B,eq]
        exact (card_union_le A B).trans (by simp [A,B,h,d,width,e])
      simp [width,h,d,A,B]
    simp [width,h,A,B]
    split <;> simp
  have cov : (I.view j).classes (I.layer m F) ⊆ M.image lbl ∪ (A ∪ B) := by
    intro W h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    change x ∈ I.terminals j.1 at hx
    rcases (I.adds j.1 I.T x).mp hx with ht|⟨hh,rfl⟩|⟨hh,rfl⟩
    · let X := I.core.block (I.drawn F) x
      have mem : X ∈ I.terminal F := mem_image.mpr ⟨x,ht,rfl⟩
      have own : x ∈ X := I.core.own ht
      by_cases sh : shares j.1 (I.tags F X)
      · apply mem_union_right
        change f x ∈ A ∪ B
        unfold shares tags at sh
        rcases sh with ⟨use,meet⟩|⟨use,meet⟩
        · have eq : f x = f I.U := I.same_touch hs hj mem own (of_decide_eq_true meet)
            ((I.adds _ _ _).mpr (.inr (.inl ⟨use,rfl⟩)))
          exact mem_union_left _ (eq.symm ▸ l use)
        have eq : f x = f I.W := I.same_touch hs hj mem own (of_decide_eq_true meet)
          ((I.adds _ _ _).mpr (.inr (.inr ⟨use,rfl⟩)))
        exact mem_union_right _ (eq.symm ▸ r use)
      have ne : X.Nonempty := ⟨x,own⟩
      apply mem_union_left
      refine mem_image.mpr ⟨X,mem_filter.mpr ⟨mem,sh⟩,?_⟩
      unfold lbl
      rw [dif_pos ne]
      exact ((I.core.mem_block.mp ne.choose_spec).2 f (I.from_terminal hs hj)).symm
    · exact mem_union_right _ (mem_union_left _ (l hh))
    · exact mem_union_right _ (mem_union_right _ (r hh))
  exact (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le bound))


private def pay (i j l n : ℕ) (t : Kind) : ℝ :=
  (i:ℝ)+(if t.1 then 0 else (j:ℝ))+(if t.2 then 0 else (l:ℝ))+
    (if t.1 || t.2 then 0 else (n:ℝ))

private lemma all_slots (i j l n : ℕ) (f : Kind → ℝ) :
    (∑ z ∈ slots (amounts i j l n), f z.1) =
      (i:ℝ)*f (false,false)+j*f (true,false)+l*f (false,true)+n*f (true,true) := by
  simp [slots,sum_sigma,Fintype.sum_prod_type,amounts]
  ring

private lemma size (i j l n : ℕ) :
    (slots (amounts i j l n)).card=i+j+l+n := by
  have t := all_slots i j l n (fun _ => 1)
  simp at t
  exact_mod_cast t

omit [DecidableEq E] in
private lemma upper_cast (F : Finset E) (t : Kind) :
    (I.upper F t : ℝ) =
    (∑ X ∈ I.terminal F, if shares t (I.tags F X) then (0:ℝ) else 1)+width t (I.link F) := by
  have e : ∀ X, (if ¬shares t (I.tags F X) then (1:ℝ) else 0) =
      if shares t (I.tags F X) then 0 else 1 := fun X => by split_ifs <;> rfl
  simp only [upper,Nat.cast_add]
  congr 1
  simp_rw [← e]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

private lemma total_cap {i j l n : ℕ} (hs : F ⊆ I.S) :
    (total (slots (amounts i j l n)) I.view (I.layer (amounts i j l n) F) : ℝ) ≤
    (∑ X ∈ I.terminal F, pay i j l n (I.tags F X)) +
    ((j:ℝ)+l+n*(if I.link F then (1:ℝ) else 2)) := by
  let W := slots (amounts i j l n)
  have h : (total W I.view (I.layer (amounts i j l n) F) : ℝ) ≤
      ∑ z ∈ W, (I.upper F z.1:ℝ) := by
    unfold total
    rw [Nat.cast_sum]
    exact sum_le_sum fun z hz => by exact_mod_cast (I.component_cap hs hz)
  refine h.trans (le_of_eq ?_)
  rw [all_slots i j l n (fun t => (I.upper F t:ℝ))]
  simp only [I.upper_cast, mul_add,mul_sum]
  have term (t : Kind) : (i:ℝ)*(if shares (false,false) t then (0:ℝ) else 1) +
      (j:ℝ)*(if shares (true,false) t then (0:ℝ) else 1) +
      (l:ℝ)*(if shares (false,true) t then (0:ℝ) else 1) +
      (n:ℝ)*(if shares (true,true) t then (0:ℝ) else 1) = pay i j l n t := by
    rcases t with ⟨u,v⟩
    cases u <;> cases v <;> simp [pay,shares]
  have sum := sum_congr (s₁:=I.terminal F) rfl (fun X _ => term (I.tags F X))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib] at sum
  simp only [width,if_true,Bool.false_eq_true,if_false,Nat.cast_zero,Nat.cast_one]
  split_ifs <;> norm_num at * <;> linarith only [sum]


omit [DecidableEq E] in
private lemma priced {i j l n k : ℕ} (tot : i+j+l+n=k) (X : Finset V) (t : Kind) :
    pay i j l n t + (I.bill X t).card ≤
    Twin.doubleGain (I.base k) I.a I.b I.g (j+l+n) (j+n) (l+n) X ∧
    (t ≠ (true,true) → pay i j l n t + (I.bill X t).card ≤
      Twin.singleGain (I.base k) I.a I.b (j+n) (l+n) X) := by
  have eq : (i:ℝ)+j+l+n=k := by exact_mod_cast tot
  rw [I.prices]
  unfold Twin.doubleGain Twin.singleGain base
  by_cases hh : t=(true,true)
  · subst t
    refine ⟨le_max_of_le_right ?_,fun h => (h rfl).elim⟩
    simp only [pay,if_true,Bool.or_true]
    linarith
  suffices z : pay i j l n t + (I.fee (· = (false,false)) X +
       if t.1 then (if t.2 then I.g X else I.a X) else if t.2 then I.b X else 0) ≤
      Twin.singleGain (I.base k) I.a I.b (j+n) (l+n) X by
    exact ⟨le_max_of_le_left z,fun _ => z⟩
  rcases t with ⟨u,v⟩
  cases u <;> cases v
  · apply le_max_of_le_left
    simp [pay,base]
    linarith
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    simp [pay,base]
    linarith
  · refine le_max_of_le_right (le_max_of_le_left ?_)
    simp [pay,base]
    linarith
  exact (hh rfl).elim

/-- An ordinary test on terminal-containing blocks produces a single
integer type profile and a disjoint connected choice of actual pairs. -/
theorem obtain_pack {k : ℕ} (ordinary : I.Ordinary k) :
    ∃ i j l n : ℕ, i+j+l+n=k ∧ I.pack (amounts i j l n) := by
  classical
  obtain ⟨i,j,l,n,eq,rows⟩ := I.mixed ordinary
  refine ⟨i,j,l,n,eq,(I.tested _).mpr ?_⟩
  intro F hs
  have part : parts (I.terminal F) I.T := I.core.classes_parts _
  obtain ⟨single,double⟩ := rows _ part
  have lim : (F.card:ℝ) ≤
      (∑ A ∈ I.terminal F, ((I.bill A (I.tags F A)).card:ℝ))+
       (if I.link F=true then (I.bare.card:ℝ) else 0) :=
    le_trans (Nat.cast_le.mpr (card_le_card (I.contained hs))) (I.cover_size _ part _ _).le
  have card : ((I.S \ F).card:ℝ)+F.card=I.S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hs
  have cap := I.total_cap (i:=i) (j:=j) (l:=l) (n:=n) hs
  rw [size,eq]
  change total (slots (amounts i j l n)) I.view (I.layer (amounts i j l n) F) ≤ _
  suffices t : (total (slots (amounts i j l n)) I.view (I.layer (amounts i j l n) F) : ℝ)
      ≤ (k:ℝ)+(I.S\F).card by exact_mod_cast t
  unfold limit at single double
  by_cases h : I.link F=true
  · have z := (sum_le_sum (s:=I.terminal F)
      (fun X _ => (I.priced eq X (I.tags F X)).1)).trans double
    rw [sum_add_distrib] at z
    rw [if_pos h] at cap lim
    linarith only [cap,lim,z,card]
  have no (X) (hx : X ∈ I.terminal F) : I.tags F X ≠ (true,true) := by
    intro bad
    apply h
    unfold tags at bad
    have hu := of_decide_eq_true (congrArg Prod.fst bad)
    have hw := of_decide_eq_true (congrArg Prod.snd bad)
    unfold link
    exact decide_eq_true (.inr ⟨X,hx,hu,hw⟩)
  have z := (sum_le_sum (s:=I.terminal F) (fun X hx =>
    (I.priced eq X (I.tags F X)).2 (no X hx))).trans single
  rw [sum_add_distrib] at z
  rw [if_neg h] at cap lim
  linarith only [cap,lim,z,card]


private def paint (P : Finset (Finset V)) (A B : Finset V) (x : V) :=
  if x=I.U then A else if x=I.W then B else (P.filter (fun X => x ∈ X)).biUnion id

variable {P : Finset (Finset V)} {A B X : Finset V}

omit [DecidableEq E] in
private lemma paint_t (hP : parts P I.T) (hx : X ∈ P) (h : x ∈ X) :
    I.paint P A B x = X := by
  have tx : x ∈ I.T := hP.2 ▸ inside hx h
  have a : x ≠ I.U := fun e => I.left (e ▸ tx)
  have b : x ≠ I.W := fun e => I.right (e ▸ tx)
  rw [paint,if_neg a,if_neg b]
  ext v
  constructor
  · intro hv
    obtain ⟨Y,hY,hy⟩ := mem_biUnion.mp hv
    obtain ⟨mem,hit⟩ := mem_filter.mp hY
    exact hP.1.unique Y mem X hx x hit h ▸ (show v ∈ Y from hy)
  exact fun hv => mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨hx,h⟩,hv⟩

private lemma paint_equiv (hP : parts P I.T)
    (he : e ∈ I.covered P (label A B) (A=B))
    (hx : x ∈ I.ports e) (hy : y ∈ I.ports e) :
    I.paint P A B x = I.paint P A B y := by
  have au : I.paint P A B I.U = A := by simp [paint]
  have bw : I.paint P A B I.W = B := by simp [paint,I.ne.symm]
  rcases mem_union.mp he with charged|bar
  · obtain ⟨X,hX,hb⟩ := mem_biUnion.mp charged
    obtain ⟨_,_,sub,u,v⟩ := mem_filter.mp hb
    have eq (z : V) (hz : z ∈ I.ports e) : I.paint P A B z = X := by
      rcases (I.adds _ _ _).mp hz with ht|⟨hh,rfl⟩|⟨hh,rfl⟩
      · exact I.paint_t hP hX (sub ht)
      · exact au.trans (of_decide_eq_true (u hh))
      exact bw.trans (of_decide_eq_true (v hh))
    exact (eq x hx).trans (eq y hy).symm
  by_cases same : A=B
  · rw [if_pos same] at bar
    have emp := (mem_filter.mp bar).2
    have eq (z : V) (hz : z ∈ I.ports e) : I.paint P A B z = B := by
      rcases (I.adds _ _ _).mp hz with ht|⟨_,rfl⟩|⟨_,rfl⟩
      · rw [emp] at ht
        exact (notMem_empty _ ht).elim
      · exact au.trans same
      exact bw
    exact (eq x hx).trans (eq y hy).symm
  rw [if_neg same] at bar
  exact (notMem_empty _ bar).elim


/-- Assign both optional vertices to terminal blocks and count
components via the resulting coloring. -/
theorem ordinary_of_pack (p : I.pack m) : I.Ordinary (slots m).card := by
  intro P hP A _ B _
  let M := I.covered P (label A B) (A=B)
  have tested := (I.tested m).mp p M (I.cover_sub _ _ _)
  have step (z : Slot) : P.card ≤ (I.view z).count (I.layer m M) := by
    have low : P ⊆ (I.view z).nodes.image (I.paint P A B) := by
      intro X hX
      obtain ⟨x,hx⟩ := hP.1.live X hX
      exact mem_image.mpr ⟨x,I.scope _ (hP.2 ▸ inside hX hx),I.paint_t hP hX hx⟩
    refine le_trans (card_le_card low) ((I.view z).colors_le ?_)
    rintro ⟨e,j,x,y⟩ hw _
    obtain ⟨ch,mem⟩ := mem_filter.mp hw
    obtain ⟨_,_,px,py,_⟩ := mem_filter.mp ch
    exact I.paint_equiv hP mem px py
  have cap : (∑ _z ∈ slots m, P.card) ≤ total (slots m) I.view (I.layer m M) :=
    sum_le_sum fun z _ => step z
  rw [sum_const,smul_eq_mul] at cap
  exact cap.trans tested

private lemma prune (m : Kind → ℕ) : I.pack m ↔ I.Trees m := by
  classical
  constructor
  · rintro ⟨Z,sub,inj,con⟩
    let W := Z.powerset.filter fun R => ∀ j ∈ slots m, (I.view j).Connected R
    obtain ⟨R,hR,least⟩ := exists_min_image W card
      ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),con⟩⟩
    obtain ⟨b,good⟩ := mem_filter.mp hR
    have sz := mem_powerset.mp b
    refine ⟨R,sz.trans sub,inj.mono sz,good,?_⟩
    intro a ha rem
    apply (card_erase_lt_of_mem ha).not_ge
    refine least (R.erase a) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sz),?_⟩)
    intro j hj
    by_cases same : a.2.1 = j
    · rw [← same]
      exact rem
    intro x hx y hy f hc
    apply good j hj x hx y hy f
    intro i hi act
    have ne : i ≠ a := fun e => same (e ▸ (show i.2.1 = j from act.1))
    exact hc i (mem_erase.mpr ⟨ne,hi⟩) act
  rintro ⟨Z,sub,inj,con,_⟩
  exact ⟨Z,sub,inj,con⟩

/-- Complete two-helper criterion in the selectable-pair model.
The quantified type counts describe all slots. A selection assigns
actual pairs and is injective on resource indices. Each slot spans
its required vertices and is minimal connected. -/
theorem tree_packing (k : ℕ) :
    I.Ordinary k ↔ ∃ m : Kind → ℕ, (slots m).card = k ∧ I.Trees m := by
  constructor
  · intro test
    obtain ⟨i,j,l,n,sz,p⟩ := I.obtain_pack test
    exact ⟨_,(size i j l n).trans sz,(I.prune _).mp p⟩
  rintro ⟨m,rfl,p⟩
  exact I.ordinary_of_pack ((I.prune m).mpr p)

end Stock
end
end Extensions.Duo
