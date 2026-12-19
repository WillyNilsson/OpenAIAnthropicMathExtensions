import Extensions.Astra0025

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def ageSkipSlot (j n : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  (cond (decide (j - v.1 = 0)) (v.1 + n) v.1,v.2)

theorem ageSkipSlot_get (us vs xs : List ℕ) (v : ℕ × ℕ) :
    (us ++ (vs ++ xs)).getD (ageSkipSlot us.length vs.length v).1 0 =
      (us ++ xs).getD v.1 0 := by
  rcases v with ⟨i,c⟩
  induction us generalizing i with
  | nil =>
    simp only [List.nil_append,List.length_nil,ageSkipSlot,Nat.zero_sub,
      decide_true,cond_true]
    induction vs with
    | nil => rfl
    | cons k vs ih =>
      simpa only [List.cons_append,List.length_cons,Nat.add_succ,
        List.getD_eq_getElem?_getD,List.getElem?_cons_succ] using ih
  | cons k us ih =>
    cases i with
    | zero => simp [ageSkipSlot,List.getD_eq_getElem?_getD]
    | succ i =>
      have he : (ageSkipSlot us.length.succ vs.length (i.succ,c)).1 =
          (ageSkipSlot us.length vs.length (i,c)).1.succ := by
        simp only [ageSkipSlot,Nat.succ_sub_succ_eq_sub,Nat.succ_add]
        cases decide (us.length - i = 0) <;> rfl
      rw [List.length_cons,he]
      simpa only [List.cons_append,List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ] using ih i

def ageSkipTest (j n : ℕ) (p : AgeTest) : AgeTest :=
  (p.1,p.2.1,ageAffineEdit 1 (ageSkipSlot j n) p.2.2)

def ageSkipLeaf (n i j : ℕ) : ℕ :=
  ageCodeTest (ageSkipTest j n (ageReadTest i))

def ageSkipCode (n z : ℕ) : ℕ :=
  (ageDepthTree z (ageSkipLeaf n) z).getD 0 0

variable {X : Type} [Primcodable X]

theorem ageSkipSlot_computable {j n : X → ℕ}
    (hj : Computable j) (hn : Computable n) :
    Computable₂ (fun x => ageSkipSlot (j x) (n x)) := by
  apply Computable₂.mk
  have hi : Computable (fun u : X × ℕ × ℕ => u.2.1) := fst.comp snd
  exact (Computable.cond
    (Primrec.eq.decide.to_comp.comp
      (Primrec.nat_sub.to_comp.comp (hj.comp fst) hi) (const 0))
    (Primrec.nat_add.to_comp.comp hi (hn.comp fst)) hi).pair (snd.comp snd)

theorem ageSkipTest_computable {j n : X → ℕ} {p : X → AgeTest}
    (hj : Computable j) (hn : Computable n) (hp : Computable p) :
    Computable (fun x => ageSkipTest (j x) (n x) (p x)) := by
  have ht : Computable (fun x => (p x).2) := snd.comp hp
  have hr := ageSkipSlot_computable hj hn
  have he := ageAffineEdit_computable (const 1) hr (snd.comp ht)
  exact (fst.comp hp).pair ((fst.comp ht).pair he)

theorem ageSkipLeaf_computable {n i j : X → ℕ}
    (hn : Computable n) (hi : Computable i) (hj : Computable j) :
    Computable (fun x => ageSkipLeaf (n x) (i x) (j x)) := by
  have hp := ageReadTest_computable.comp hi
  have ht := ageSkipTest_computable hj hn hp
  exact ageCodeTest_computable.comp ht

theorem ageSkipCode_computable : Computable₂ ageSkipCode := by
  have hf : Computable₂ (fun p : (ℕ × ℕ) × ℕ => ageSkipLeaf p.1.1 p.2) := by
    apply Computable₂.mk
    exact ageSkipLeaf_computable (fst.comp (fst.comp fst)) (snd.comp fst) snd
  have ht := ageDepthTree_computable
    (f := fun p : ℕ × ℕ => ageSkipLeaf p.1) snd hf
  apply Computable₂.mk
  exact (Primrec.list_getD 0).to_comp.comp (ht.comp Computable.id snd) (const 0)

theorem ageMixedSat_skip (B x z : ℕ) (vs xs : List ℕ) :
    ageMixedSat B x (ageSkipCode vs.length z) (vs ++ xs) ↔
      ageMixedSat B x z xs := by
  refine ageDepthTree_spec z (ageSkipLeaf vs.length) (ageMixedAtom B x)
    (ageMixedAtom B x) (vs ++ xs) xs ?_ z [] (by simp)
  intro i us
  have he (p : AgeAffine) :
      ageAffineEval B (ageAffineEdit 1 (ageSkipSlot us.length vs.length) p)
        (us ++ (vs ++ xs)) = ageAffineEval B p (us ++ xs) := by
    unfold ageAffineEval
    refine Eq.trans ?_ (one_mul _)
    refine ageLinear_edit 1 (ageSkipSlot us.length vs.length) p _ _ ?_
    intro v
    have hs : (ageSkipSlot us.length vs.length v).2 = v.2 := rfl
    simp only [hs,ageSkipSlot_get,one_mul]
  change ageMixedSat B x (ageSkipLeaf vs.length i us.length)
    (us ++ (vs ++ xs)) ↔ _
  simp only [ageSkipLeaf,ageSkipTest,ageMixedSat_test,ageMixedAtom,ageTestSat,
    ageMixedEval,he]

def ageGuarded (n d : ℕ) (N : AgeMixed) (z : ℕ) : ℕ :=
  ageCodeAnd (ageCodeAnd (ageCodeTest (0,N)) (ageCodeTest (d,N)))
    (ageSubCode d N (ageSkipCode n z))

theorem ageGuarded_computable {n d z : X → ℕ} {N : X → AgeMixed}
    (hn : Computable n) (hd : Computable d) (hN : Computable N)
    (hz : Computable z) :
    Computable (fun x => ageGuarded (n x) (d x) (N x) (z x)) :=
  ageCodeAnd_computable.comp
    (ageCodeAnd_computable.comp
      (ageCodeTest_computable.comp ((const 0).pair hN))
      (ageCodeTest_computable.comp (hd.pair hN)))
    (ageSubCode_computable hd hN (ageSkipCode_computable.comp hn hz))

theorem ageMixedSat_and (B x p q : ℕ) (xs : List ℕ) :
    ageMixedSat B x (ageCodeAnd p q) xs ↔
      ageMixedSat B x p xs ∧ ageMixedSat B x q xs :=
  ageIndexSat_and (ageMixedAtom B x) p q xs

theorem ageMixedSat_guarded (B x z : ℕ) (vs xs : List ℕ)
    {d : ℕ} (hd : 0 < d) (N : AgeMixed) :
    ageMixedSat B x (ageGuarded vs.length d N z) (vs ++ xs) ↔
      ∃ y : ℕ, ageMixedEval B N x (vs ++ xs) = (d : ℤ) * y ∧
        ageMixedSat B (Nat.pair y x) z xs := by
  rw [ageGuarded,ageMixedSat_and,ageMixedSat_and,ageMixedSat_test,
    ageMixedSat_test,ageTestSat_guard B x _ hd]
  constructor
  · rintro ⟨⟨y,hy⟩,h⟩
    rw [ageMixedSat_sub B x _ _ hd hy,ageMixedSat_skip] at h
    exact ⟨y,hy,h⟩
  · rintro ⟨y,hy,h⟩
    refine ⟨⟨y,hy⟩,?_⟩
    rw [ageMixedSat_sub B x _ _ hd hy,ageMixedSat_skip]
    exact h

def ageMixedNat (r : ℕ) : AgeMixed :=
  (((r,0),[],[]),((0,0),[],[]))

def ageNumerator (r : ℕ) (s : ℕ × ℕ) (p : AgeMixed) : AgeMixed :=
  ageMixedAdd (ageMixedNat r) (ageMixedScale s p)

theorem ageMixedNat_computable : Computable ageMixedNat :=
  ((Computable.id.pair (const 0)).pair
    (const (([] : AgeCoeffs),([] : AgeCoeffs)))).pair
      (const (((0,0),[],[]) : AgeAffine))

theorem ageNumerator_computable {r : X → ℕ} {s : X → ℕ × ℕ}
    {p : X → AgeMixed} (hr : Computable r) (hs : Computable s)
    (hp : Computable p) :
    Computable (fun x => ageNumerator (r x) (s x) (p x)) :=
  ageMixedAdd_computable (ageMixedNat_computable.comp hr)
    (ageMixedScale_computable hs hp)

theorem ageMixedEval_nat (B x r : ℕ) (xs : List ℕ) :
    ageMixedEval B (ageMixedNat r) x xs = (r : ℤ) := by
  simp [ageMixedEval,ageMixedNat,ageAffineEval,ageLinear,ageDiff,ageDot]

theorem ageMixedEval_numerator (B x r : ℕ) (s : ℕ × ℕ)
    (p : AgeMixed) (xs : List ℕ) :
    ageMixedEval B (ageNumerator r s p) x xs =
      (r : ℤ) + ageDiff s * ageMixedEval B p x xs := by
  rw [ageNumerator,ageMixedEval_add,ageMixedEval_nat,ageMixedEval_scale]

end
end FixedQuery.Astra
