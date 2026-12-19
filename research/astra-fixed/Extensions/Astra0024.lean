import Extensions.Astra0023

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def ageDepthList (b : ℕ) (f : ℕ → ℕ) : List ℕ :=
  (List.range (b+1)).map f

theorem ageDepthList_get {b j : ℕ} (f : ℕ → ℕ) (h : j ≤ b) :
    (ageDepthList b f).getD j 0 = f j :=
  ageRangeLookup f 0 (Nat.lt_succ_of_le h)

variable {X : Type} [Primcodable X]

theorem ageDepthList_computable {b : X → ℕ} {f : X → ℕ → ℕ}
    (hb : Computable b) (hf : Computable₂ f) :
    Computable (fun x => ageDepthList (b x) (f x)) :=
  ageListMap_computable 0
    (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp hb)) hf

def ageDepthTree (b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → List ℕ :=
  ageTree (fun i => ageDepthList b (f i))
    (fun L => ageDepthList b (fun j => ageCodeNeg (L.getD j 0)))
    (fun L R => ageDepthList b (fun j => ageCodeAnd (L.getD j 0) (R.getD j 0)))
    (fun L => ageDepthList b (fun j => ageCodeEx (L.getD (j+1) 0)))

theorem ageDepthTree_computable {b : X → ℕ} {f : X → ℕ → ℕ → ℕ}
    (hb : Computable b) (hf : Computable₂ (fun p : X × ℕ => f p.1 p.2)) :
    Computable₂ (fun x => ageDepthTree (b x) (f x)) := by
  unfold ageDepthTree
  refine ageTree_with [] ?_ ?_ ?_ ?_
  · apply Computable₂.mk
    exact ageDepthList_computable (hb.comp fst) hf
  · apply Computable₂.mk
    refine ageDepthList_computable (hb.comp fst) ?_
    apply Computable₂.mk
    exact ageCodeNeg_computable.comp
      ((Primrec.list_getD 0).to_comp.comp (snd.comp fst) snd)
  · apply Computable₂.mk
    refine ageDepthList_computable (hb.comp fst) ?_
    apply Computable₂.mk
    exact ageCodeAnd_computable.comp
      ((Primrec.list_getD 0).to_comp.comp (fst.comp (snd.comp fst)) snd)
      ((Primrec.list_getD 0).to_comp.comp (snd.comp (snd.comp fst)) snd)
  · apply Computable₂.mk
    refine ageDepthList_computable (hb.comp fst) ?_
    apply Computable₂.mk
    exact ageCodeEx_computable.comp
      ((Primrec.list_getD 0).to_comp.comp (snd.comp fst) (Primrec.succ.to_comp.comp snd))

theorem ageDepthTree_spec (b : ℕ) (f : ℕ → ℕ → ℕ)
    (a c : ℕ → List ℕ → Prop) (xs ys : List ℕ)
    (ha : ∀ i (us : List ℕ),
      ageIndexSat a (f i us.length) (us ++ xs) ↔ c i (us ++ ys))
    (z : ℕ) (us : List ℕ) (hz : us.length + z ≤ b) :
    ageIndexSat a ((ageDepthTree b f z).getD us.length 0) (us ++ xs) ↔
      ageIndexSat c z (us ++ ys) := by
  unfold ageDepthTree
  induction z using Nat.strong_induction_on generalizing us with
  | h z ih =>
    have hu : us.length ≤ b := by omega
    cases z with
    | zero =>
      rw [ageTree,ageDepthList_get _ hu]
      conv_rhs => unfold ageIndexSat; rw [ageTree]
      exact ha 0 us
    | succ k =>
      have d := Nat.lt_succ_of_le (Nat.unpair_right_le k)
      have l := (Nat.unpair_left_le _).trans_lt d
      have r := (Nat.unpair_right_le _).trans_lt d
      rw [ageTree_succ]
      conv_rhs => unfold ageIndexSat; rw [ageTree_succ]
      unfold ageNode
      split
      · rw [ageDepthList_get _ hu,ageIndexSat_neg]
        exact not_congr (ih _ d us (by omega))
      · split
        · rw [ageDepthList_get _ hu,ageIndexSat_and]
          exact and_congr (ih _ l us (by omega)) (ih _ r us (by omega))
        · split
          · rw [ageDepthList_get _ hu,ageIndexSat_ex]
            apply exists_congr
            intro i
            exact ih _ d (i :: us) (by rw [List.length_cons]; omega)
          · rw [ageDepthList_get _ hu]
            exact ha (k+1) us

def ageReadTest (i : ℕ) : AgeTest :=
  ageDecode default (i-1).unpair.2

def ageCodeTest (p : AgeTest) : ℕ :=
  ageCodeLeaf (Encodable.encode p)

theorem ageReadTest_computable : Computable ageReadTest :=
  ageDecode_computable (const default)
    (snd.comp (unpair.comp (Primrec.nat_sub.to_comp.comp Computable.id (const 1))))

theorem ageCodeTest_computable : Computable ageCodeTest :=
  ageCodeLeaf_computable.comp Computable.encode

theorem ageReadTest_code (p : AgeTest) :
    ageReadTest (ageCodeTest p) = p := by
  simp [ageReadTest,ageCodeTest,ageCodeLeaf,ageDecode_encode]

def ageMixedAtom (B x i : ℕ) : List ℕ → Prop :=
  ageTestSat B (ageReadTest i) x

def ageMixedSat (B x : ℕ) : ℕ → List ℕ → Prop :=
  ageIndexSat (ageMixedAtom B x)

theorem ageMixedSat_test (B x : ℕ) (p : AgeTest) (xs : List ℕ) :
    ageMixedSat B x (ageCodeTest p) xs ↔ ageTestSat B p x xs := by
  unfold ageMixedSat ageCodeTest
  rw [ageIndexSat_leaf]
  change ageTestSat B (ageReadTest (ageCodeTest p)) x xs ↔ _
  rw [ageReadTest_code]

def ageSubLeaf (d : ℕ) (N : AgeMixed) (i j : ℕ) : ℕ :=
  ageCodeTest (ageClearTest d (ageMixedLift j N) (ageReadTest i))

def ageSubCode (d : ℕ) (N : AgeMixed) (z : ℕ) : ℕ :=
  (ageDepthTree z (ageSubLeaf d N) z).getD 0 0

theorem ageSubCode_computable {d z : X → ℕ} {N : X → AgeMixed}
    (hd : Computable d) (hN : Computable N) (hz : Computable z) :
    Computable (fun x => ageSubCode (d x) (N x) (z x)) := by
  have hf : Computable₂ (fun p : X × ℕ => ageSubLeaf (d p.1) (N p.1) p.2) := by
    apply Computable₂.mk
    exact ageCodeTest_computable.comp (ageClearTest_computable
      (hd.comp (fst.comp fst))
      (ageMixedLift_computable snd (hN.comp (fst.comp fst)))
      (ageReadTest_computable.comp (snd.comp fst)))
  have ht := ageDepthTree_computable (f := fun x => ageSubLeaf (d x) (N x)) hz hf
  exact (Primrec.list_getD 0).to_comp.comp (ht.comp Computable.id hz) (const 0)

theorem ageMixedSat_sub (B x z : ℕ) (xs : List ℕ) {d y : ℕ} (hd : 0 < d)
    {N : AgeMixed} (h : ageMixedEval B N x xs = (d : ℤ) * y) :
    ageMixedSat B x (ageSubCode d N z) xs ↔
      ageMixedSat B (Nat.pair y x) z xs := by
  refine ageDepthTree_spec z (ageSubLeaf d N) (ageMixedAtom B x)
    (ageMixedAtom B (Nat.pair y x)) xs xs ?_ z [] (by simp)
  intro i us
  exact (ageMixedSat_test B x _ (us ++ xs)).trans
    (ageTestSat_clear_lift B x us xs hd h (ageReadTest i))

end
end FixedQuery.Astra
