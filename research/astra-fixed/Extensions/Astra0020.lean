import Extensions.Astra0019

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def ageRem (m x y : ℕ) : ℕ :=
  (x + y * (m-1)) % m

theorem ageRem_cast {m : ℕ} (hm : 0 < m) (x y : ℕ) :
    (ageRem m x y : ℤ) = ((x : ℤ) - y) % (m : ℤ) := by
  have he : (x : ℤ) - y + (y : ℤ) * m = ↑(x + y * (m-1)) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    ring
  rw [ageRem,Int.natCast_emod,← he,Int.add_mul_emod_self_right]

theorem ageEmodAdd (x y m : ℤ) :
    (x % m + y) % m = (x + y) % m := by
  rw [Int.add_emod (x % m) y m,Int.emod_emod,← Int.add_emod]

abbrev AgeRow := ℕ × AgeAffine

def ageResidueReader (B : ℕ) (p : AgeRow) : AgeReader ℕ where
  init := ageRem p.1 p.2.1.1 p.2.1.2
  step t a q :=
    let d := ageAffineDigit p.2 t a
    ageRem p.1 (q + d.1 * B ^ t) (d.2 * B ^ t)
  event _ _ _ q := decide (q = 0)
  count := 1
  rule b := b.getD 0 false
  width := p.1

theorem ageResidue_bounded (B : ℕ) (p : AgeRow) (hm : 0 < p.1) :
    (ageResidueReader B p).Bounded := by
  intro w _ s _
  refine ⟨s+1,Nat.lt_succ_self s,List.range p.1,by simp [ageResidueReader],?_⟩
  intro q _
  rw [ageAdvance_next _ le_rfl,ageAdvance_start,Function.comp_apply]
  exact List.mem_range.mpr (Nat.mod_lt _ hm)

theorem ageResidue_state (B : ℕ) (p : AgeRow) (hm : 0 < p.1)
    (w : ℕ → List Bool) (n : ℕ) :
    ((ageResidueReader B p).state w n : ℤ) =
      (ageDiff p.2.1 + ∑ i ∈ Finset.range n,
        ageDiff (ageAffineDigit p.2 i (w i)) * (B : ℤ)^i) % (p.1 : ℤ) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,add_zero]
    exact ageRem_cast hm _ _
  | succ n ih =>
    rw [AgeReader.state_next]
    let d := ageAffineDigit p.2 n (w n)
    change (ageRem p.1 ((ageResidueReader B p).state w n + d.1 * B ^ n)
      (d.2 * B ^ n) : ℤ) = _
    rw [ageRem_cast hm,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
      ih,add_sub_assoc,← sub_mul,ageEmodAdd,Finset.sum_range_succ,← add_assoc]
    rfl

theorem ageResidue_iff (B : ℕ) (p : AgeRow) (hm : 0 < p.1)
    (xs : List ℕ) :
    (ageResidueReader B p).Accepts (ageMarks xs) ↔
      (p.1 : ℤ) ∣ ageAffineEval B p.2 xs := by
  obtain ⟨N,hN⟩ := ageAffine_stable B p.2 xs
  let R := ageResidueReader B p
  let w := ageMarks xs
  let E (j t : ℕ) := R.event t (w t) j (R.state w t)
  change (eventBits 1 E).getD 0 false = true ↔ _
  rw [eventBits_get _ _ (by decide : 0 < 1)]
  have he (t : ℕ) (ht : N ≤ t) :
      E 0 t = true ↔ (p.1 : ℤ) ∣ ageAffineEval B p.2 xs := by
    change decide ((ageResidueReader B p).state (ageMarks xs) t = 0) = true ↔ _
    rw [decide_eq_true_iff,Int.dvd_iff_emod_eq_zero,← hN t ht,
      ← ageResidue_state B p hm (ageMarks xs) t]
    omega
  constructor
  · intro hr
    obtain ⟨t,ht,hx⟩ := hr N
    exact (he t ht).mp hx
  · intro hz n
    exact ⟨max n N,le_max_left _ _,(he _ (le_max_right _ _)).mpr hz⟩

variable {X : Type} [Primcodable X]

theorem ageRem_computable {m x y : X → ℕ}
    (hm : Computable m) (hx : Computable x) (hy : Computable y) :
    Computable (fun u => ageRem (m u) (x u) (y u)) := by
  have ha := Primrec.nat_add.to_comp.comp hx
    (Primrec.nat_mul.to_comp.comp hy
      (Primrec.nat_sub.to_comp.comp hm (const 1)))
  refine (Primrec.nat_sub.to_comp.comp ha
    (Primrec.nat_mul.to_comp.comp hm
      (Primrec.nat_div.to_comp.comp ha hm))).of_eq fun u => ?_
  unfold ageRem
  rw [Nat.mod_eq_sub_mul_div]

theorem ageRadixPower_computable (B : ℕ) :
    Computable (fun n : ℕ => B ^ n) := by
  let step (_ : ℕ) (p : ℕ × ℕ) := p.2 * B
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact Primrec.nat_mul.to_comp.comp (snd.comp snd) (const B)
  refine (Computable.nat_rec Computable.id (const 1) hs).of_eq fun n => ?_
  induction n with
  | zero => exact (pow_zero B).symm
  | succ n ih =>
    rw [pow_succ]
    exact congrArg (fun q => q * B) ih

theorem ageResidue_effective (B : ℕ) :
    AgeEffective (ageResidueReader B) := by
  refine ⟨ageRem_computable fst (fst.comp (fst.comp snd))
    (snd.comp (fst.comp snd)),?_,?_,const 1,?_,fst⟩
  · apply Computable₂.mk
    have ht : Computable (fun u : (AgeRow × ℕ × List Bool) × ℕ => u.1.2.1) :=
      fst.comp (snd.comp fst)
    have hd := ageAffineDigit_computable (snd.comp (fst.comp fst)) ht
      (snd.comp (snd.comp fst))
    have hb := (ageRadixPower_computable B).comp ht
    exact ageRem_computable (fst.comp (fst.comp fst))
      (Primrec.nat_add.to_comp.comp snd
        (Primrec.nat_mul.to_comp.comp (fst.comp hd) hb))
      (Primrec.nat_mul.to_comp.comp (snd.comp hd) hb)
  · apply Computable₂.mk
    exact Primrec.eq.decide.to_comp.comp snd (const 0)
  · apply Computable₂.mk
    exact (Primrec.list_getD false).to_comp.comp snd (const 0)

theorem AgeEffective.branch {A D : X → AgeReader ℕ} {b : X → Bool}
    (hb : Computable b) (ha : AgeEffective A) (hd : AgeEffective D) :
    AgeEffective (fun x => cond (b x) (A x) (D x)) := by
  obtain ⟨a,ca,sa⟩ := ageEffective_iff_programs.mp ha
  obtain ⟨d,cd,sd⟩ := ageEffective_iff_programs.mp hd
  refine ageEffective_iff_programs.mpr
    ⟨fun x => cond (b x) (a x) (d x),Computable.cond hb ca cd,?_⟩
  intro x
  change AgePresents (cond (b x) (a x) (d x)) (cond (b x) (A x) (D x))
  cases b x with
  | false => exact sd x
  | true => exact sa x

def ageRowSat (B : ℕ) (p : AgeRow) (xs : List ℕ) : Prop :=
  if p.1 = 0 then 0 ≤ ageAffineEval B p.2 xs
  else (p.1 : ℤ) ∣ ageAffineEval B p.2 xs

theorem ageRow_ttInf {B : ℕ} (hB : 2 ≤ B)
    {p : ℕ → AgeRow} (hp : Computable p) :
    Tarski.TTInf (fun z => ageIndexSat (fun i => ageRowSat B (p i)) z []) := by
  have ht : Computable (fun r : AgeRow => decide (r.1 = 0)) :=
    Primrec.eq.decide.to_comp.comp fst (const 0)
  have he := AgeEffective.branch ht
    ((ageSigned_effective hB).recode.precomp snd) (ageResidue_effective B)
  refine ageIndex_ttInf (he.precomp hp) ?_ ?_
  · intro z
    by_cases hm : (p z).1 = 0
    · simp only [hm,decide_true,cond_true]
      exact ((ageAffineReader_bounded hB (p z).2).transport ageDiff_split).recode
    · simp only [hm,decide_false,cond_false]
      exact ageResidue_bounded B (p z) (Nat.pos_of_ne_zero hm)
  · intro z xs
    by_cases hm : (p z).1 = 0
    · simp only [ageRowSat,hm,if_true,decide_true,cond_true,AgeReader.recode_iff]
      unfold ageSignedReader
      rw [AgeReader.transport_iff _ ageDiff_split,ageAffineReader_iff hB]
    · simp only [ageRowSat,hm,if_false,decide_false,cond_false]
      exact (ageResidue_iff B (p z) (Nat.pos_of_ne_zero hm) xs).symm

end
end FixedQuery.Astra
