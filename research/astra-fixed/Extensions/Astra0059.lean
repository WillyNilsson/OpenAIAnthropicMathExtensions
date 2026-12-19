import Extensions.Astra0058

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem ageValueEx_computable : Computable ageValueEx := by
  have ht : Computable (fun u : ℕ × ℕ => (ageReadTest u.2).2) :=
    snd.comp (ageReadTest_computable.comp snd)
  have hs := ageAffineHead_computable.comp (fst.comp ht)
  have hp := ageMixedTail_computable.comp ht
  unfold ageValueEx
  refine ageCodeOr_computable.comp
    (ageValueSweep_computable Computable.id (const 1) (const (0,0))
      (const (ageMixedNat 0))) ?_
  refine ageBoundOr_computable Computable.id ?_
  apply Computable₂.mk
  exact ageCodeOr_computable.comp
    (ageValueSweep_computable fst
      (Primrec.nat_sub.to_comp.comp (fst.comp hs) (snd.comp hs)) (const (0,1)) hp)
    (ageValueSweep_computable fst
      (Primrec.nat_sub.to_comp.comp (snd.comp hs) (fst.comp hs)) (const (1,0)) hp)

def ageOrdSlot (i : ℕ) : AgeMixed :=
  (((0,0),[(i,1)],[]),((0,0),[],[]))

def ageSeqSlot : AgeMixed :=
  (((0,0),[],[]),((0,0),[(0,1)],[]))

def ageOrdCode (p q : AgeMixed) : ℕ :=
  ageCodeTest (0,ageMixedAdd q (ageMixedScale (0,1) p))

def ageSameCode (p q : AgeMixed) : ℕ :=
  ageCodeAnd (ageOrdCode p q) (ageOrdCode q p)

theorem ageOrdSlot_eval (B x i : ℕ) (xs : List ℕ) :
    ageMixedEval B (ageOrdSlot i) x xs = (Tarski.lookup x i : ℤ) := by
  simp [ageMixedEval,ageOrdSlot,ageLinear,ageAffineEval,ageDiff,ageDot]

theorem ageSeqSlot_eval (B x i : ℕ) (xs : List ℕ) :
    ageMixedEval B ageSeqSlot x (i :: xs) = ((i * B^i : ℕ) : ℤ) := by
  simp [ageMixedEval,ageSeqSlot,ageLinear,ageAffineEval,ageDiff,ageDot,
    List.getD_eq_getElem?_getD]

theorem ageOrdCode_sat (B x : ℕ) (p q : AgeMixed) (xs : List ℕ) :
    ageMixedSat B x (ageOrdCode p q) xs ↔
      ageMixedEval B p x xs ≤ ageMixedEval B q x xs := by
  simp only [ageOrdCode,ageMixedSat_test,ageTestSat,if_true,
    ageMixedEval_add,ageMixedEval_scale,show ageDiff (0,1) = -1 by decide,neg_one_mul]
  omega

theorem ageSameCode_sat (B x : ℕ) (p q : AgeMixed) (xs : List ℕ) :
    ageMixedSat B x (ageSameCode p q) xs ↔
      ageMixedEval B p x xs = ageMixedEval B q x xs := by
  rw [ageSameCode,ageMixedSat_and,ageOrdCode_sat,ageOrdCode_sat]
  exact le_antisymm_iff.symm

theorem ageOrdSlot_computable : Computable ageOrdSlot :=
  ((const ((0,0) : ℕ × ℕ)).pair
    ((Primrec.list_cons.to_comp.comp (Computable.id.pair (const 1)) (const [])).pair
      (const []))).pair (const (((0,0),[],[]) : AgeAffine))

theorem ageOrdCode_computable : Computable₂ ageOrdCode := by
  apply Computable₂.mk
  exact ageCodeTest_computable.comp ((const 0).pair
    (ageMixedAdd_computable snd (ageMixedScale_computable (const (0,1)) fst)))

theorem ageSameCode_computable : Computable₂ ageSameCode := by
  apply Computable₂.mk
  exact ageCodeAnd_computable.comp (ageOrdCode_computable.comp fst snd)
    (ageOrdCode_computable.comp snd fst)

theorem ageTagCase {X : Type} [Primcodable X] (i : ℕ) {t a b : X → ℕ}
    (ht : Computable t) (ha : Computable a) (hb : Computable b) :
    Computable (fun x => if t x = i then a x else b x) := by
  refine (Computable.cond (Primrec.eq.decide.to_comp.comp ht (const i))
    ha hb).of_eq fun x => ?_
  by_cases h : t x = i <;> simp [h]

def ageAtomCode (t d : ℕ) : ℕ :=
  let a := ageOrdSlot d.unpair.1
  let b := ageOrdSlot d.unpair.2.unpair.1
  let c := ageOrdSlot d.unpair.2.unpair.2
  if t = 0 then ageSameCode (ageMixedAdd a b) c
  else if t = 1 then ageOrdCode a b
  else if t = 2 then ageSameCode a (ageMixedNat d.unpair.2)
  else ageCodeEx (ageSameCode a ageSeqSlot)

theorem ageAtomCode_computable : Computable₂ ageAtomCode := by
  have hd : Computable (fun u : ℕ × ℕ => u.2.unpair) := unpair.comp snd
  have ha := ageOrdSlot_computable.comp (fst.comp hd)
  have hr := unpair.comp (snd.comp hd)
  have hb := ageOrdSlot_computable.comp (fst.comp hr)
  have hc := ageOrdSlot_computable.comp (snd.comp hr)
  apply Computable₂.mk
  exact ageTagCase 0 fst
    (ageSameCode_computable.comp (ageMixedAdd_computable ha hb) hc)
    (ageTagCase 1 fst (ageOrdCode_computable.comp ha hb)
      (ageTagCase 2 fst
        (ageSameCode_computable.comp ha (ageMixedNat_computable.comp (snd.comp hd)))
        (ageCodeEx_computable.comp (ageSameCode_computable.comp ha (const ageSeqSlot)))))

theorem ageMixedSat_indexEx (B x z : ℕ) (xs : List ℕ) :
    ageMixedSat B x (ageCodeEx z) xs ↔ ∃ i, ageMixedSat B x z (i :: xs) :=
  ageIndexSat_ex (ageMixedAtom B x) z xs

theorem ageAtomCode_sat (B t d x : ℕ) (xs : List ℕ) :
    ageMixedSat B x (ageAtomCode t d) xs ↔ Tarski.atom B t d x := by
  unfold ageAtomCode Tarski.atom
  split
  · simp only [ageSameCode_sat,ageMixedEval_add,ageOrdSlot_eval]
    omega
  · split
    · simp [ageOrdCode_sat,ageOrdSlot_eval]
    · split
      · simp [ageSameCode_sat,ageOrdSlot_eval,ageMixedEval_nat]
      · simp only [ageMixedSat_indexEx,ageSameCode_sat,ageOrdSlot_eval,
          ageSeqSlot_eval,Int.natCast_inj,Numerical.rangeB]

def ageSentenceLeaf (z : ℕ) : ℕ :=
  if z = 0 then ageOrdCode (ageMixedNat 1) (ageMixedNat 0)
  else ageAtomCode (z-1).unpair.1 (z-1).unpair.2

def ageSentence : ℕ → ℕ :=
  ageTree ageSentenceLeaf ageCodeNeg ageCodeAnd ageValueEx

theorem ageSentence_computable : Computable ageSentence := by
  have hd := unpair.comp (Primrec.nat_sub.to_comp.comp Computable.id (const 1))
  have ha : Computable ageSentenceLeaf :=
    ageTagCase 0 Computable.id (const (ageOrdCode (ageMixedNat 1) (ageMixedNat 0)))
      (ageAtomCode_computable.comp (fst.comp hd) (snd.comp hd))
  have ht : Computable₂ (fun (_ : ℕ) => ageSentence) := by
    unfold ageSentence
    refine ageTree_with 0 ?_ ?_ ?_ ?_
    · apply Computable₂.mk
      exact ha.comp snd
    · apply Computable₂.mk
      exact ageCodeNeg_computable.comp snd
    · apply Computable₂.mk
      exact ageCodeAnd_computable.comp (fst.comp snd) (snd.comp snd)
    · apply Computable₂.mk
      exact ageValueEx_computable.comp snd
  exact ht.comp (const 0) Computable.id

theorem ageSentence_sat (B z x : ℕ) (xs : List ℕ) :
    ageMixedSat B x (ageSentence z) xs ↔ Tarski.sat B z x := by
  unfold ageSentence
  induction z using Nat.strong_induction_on generalizing x with
  | h z ih =>
    cases z with
    | zero =>
      rw [ageTree,Tarski.sat]
      simp [ageSentenceLeaf,ageOrdCode_sat,ageMixedEval_nat]
    | succ k =>
      have d := Nat.lt_succ_of_le (Nat.unpair_right_le k)
      have l := (Nat.unpair_left_le _).trans_lt d
      have r := (Nat.unpair_right_le _).trans_lt d
      rw [ageTree_succ,Tarski.sat_succ]
      unfold ageNode
      split
      · exact (ageIndexSat_neg (ageMixedAtom B x) _ xs).trans
          (not_congr (ih _ d x))
      · split
        · rw [ageMixedSat_and]
          exact and_congr (ih _ l x) (ih _ r x)
        · split
          · rw [ageMixedSat_valueEx]
            exact exists_congr fun y => ih _ d (Nat.pair y x)
          · simp [ageSentenceLeaf,ageAtomCode_sat]

def ageAtZeroLift (p : AgeAffine) : AgeMixed :=
  (((0,0),[],[]),p)

theorem ageAtZeroLift_computable : Computable ageAtZeroLift :=
  (const (((0,0),[],[]) : AgeAffine)).pair Computable.id

theorem ageAtZeroLift_eval (B : ℕ) (p : AgeAffine) (xs : List ℕ) :
    ageMixedEval B (ageAtZeroLift p) 0 xs = ageAffineEval B p xs := by
  simp [ageAtZeroLift,ageMixedEval,ageLinear,ageDiff,ageDot]

theorem ageAtZero_add_eval (B : ℕ) (p q : AgeAffine) (xs : List ℕ) :
    ageAffineEval B (ageAffineAdd p q) xs =
      ageAffineEval B p xs + ageAffineEval B q xs := by
  rw [← ageAtZeroLift_eval B (ageAffineAdd p q) xs]
  change ageMixedEval B (ageMixedAdd (ageAtZeroLift p) (ageAtZeroLift q)) 0 xs = _
  rw [ageMixedEval_add,ageAtZeroLift_eval,ageAtZeroLift_eval]

theorem ageAtZero_sum_eq (p q : AgeAffine) :
    (ageMixedAdd (ageAtZeroLift p) (ageAtZeroLift q)).2 = ageAffineAdd p q :=
  rfl

theorem ageAtZero_sum_with {X : Type} [Primcodable X] {p q : X → AgeAffine}
    (hp : Computable p) (hq : Computable q) :
    Computable (fun x => ageAffineAdd (p x) (q x)) := by
  have hm := ageMixedAdd_computable (ageAtZeroLift_computable.comp hp)
    (ageAtZeroLift_computable.comp hq)
  exact (snd.comp hm).of_eq fun x => ageAtZero_sum_eq (p x) (q x)

theorem ageAtZero_sum_computable : Computable₂ ageAffineAdd := by
  apply Computable₂.mk
  exact ageAtZero_sum_with fst snd

def ageAtZeroRow (p : ℕ × AgeMixed) : AgeRow :=
  (p.1,ageAffineAdd (p.2.1.1,[],[]) p.2.2)

theorem ageAtZeroRow_computable : Computable ageAtZeroRow := by
  have hk : Computable (fun p : ℕ × AgeMixed => p.2.1.1) :=
    fst.comp (fst.comp snd)
  have ha : Computable (fun p : ℕ × AgeMixed =>
      ((p.2.1.1,[],[]) : AgeAffine)) :=
    hk.pair (const (([] : AgeCoeffs),([] : AgeCoeffs)))
  have hb : Computable (fun p : ℕ × AgeMixed => p.2.2) :=
    snd.comp snd
  exact fst.pair (ageAtZero_sum_with ha hb)

def ageAtZero (i : ℕ) : AgeRow :=
  ageAtZeroRow (ageReadTest i)

theorem ageAtZero_computable : Computable ageAtZero :=
  ageAtZeroRow_computable.comp ageReadTest_computable

theorem ageAtZero_eval (B : ℕ) (p : AgeMixed) (xs : List ℕ) :
    ageMixedEval B p 0 xs =
      ageAffineEval B (ageAffineAdd (p.1.1,[],[]) p.2) xs := by
  have hz (i : ℕ) : Tarski.lookup 0 i = 0 := by
    induction i with
    | zero => exact Tarski.lookup_pair_zero 0 0
    | succ i ih => exact (Tarski.lookup_pair_succ 0 0 i).trans ih
  have hd (L : AgeCoeffs) : ageDot L (Tarski.lookup 0) = 0 := by
    induction L with
    | nil => rfl
    | cons v L ih => rw [ageDot_cons,hz,ih,mul_zero,zero_add]
  rw [ageAtZero_add_eval]
  simp only [ageMixedEval,ageLinear,hd]
  simp [ageAffineEval,ageLinear,ageDot]

theorem ageAtZero_spec (B : ℕ) :
    (fun i => ageRowSat B (ageAtZero i)) = ageMixedAtom B 0 := by
  funext i xs
  unfold ageAtZero ageMixedAtom
  generalize ageReadTest i = p
  by_cases h : p.1 = 0 <;>
    simp [ageAtZeroRow,ageRowSat,ageTestSat,ageAtZero_eval,h]

theorem tt_upper (B : ℕ) (hB : 2 ≤ B) :
    FixedQuery.Tarski.TTInf (fun z => FixedQuery.Tarski.sat B z 0) := by
  obtain ⟨q,hq,f,hf,h⟩ := ageRow_ttInf hB ageAtZero_computable
  rw [ageAtZero_spec B] at h
  refine ⟨fun z => q (ageSentence z),hq.comp ageSentence_computable,
    fun z => f (ageSentence z),?_,?_⟩
  · apply Computable₂.mk
    exact hf.comp (ageSentence_computable.comp fst) snd
  · intro z
    exact (ageSentence_sat B z 0 []).symm.trans (h (ageSentence z))

end
end FixedQuery.Astra
