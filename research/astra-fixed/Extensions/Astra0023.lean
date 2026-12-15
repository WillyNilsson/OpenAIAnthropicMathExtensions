import Extensions.Astra0022

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {X Y : Type} [Primcodable X] [Primcodable Y]

theorem ageByTableWith (d : Y) {f : X → ℕ → Y}
    {step : X × ℕ → List Y → Y}
    (h₀ : Computable (fun x => f x 0)) (hs : Computable₂ step)
    (he : ∀ x k, f x (k+1) = step (x,k) ((List.range (k+1)).map (f x))) :
    Computable₂ f := by
  let grow (p : X × ℕ) (q : ℕ × List Y) :=
    q.2 ++ [step (p.1,q.1) q.2]
  have hg : Computable₂ grow := by
    apply Computable₂.mk
    exact Primrec.list_append.to_comp.comp (snd.comp snd)
      (Primrec.list_cons.to_comp.comp
        (hs.comp ((fst.comp fst).pair (fst.comp snd)) (snd.comp snd)) (const []))
  have hinit : Computable (fun p : X × ℕ => [f p.1 0]) :=
    Primrec.list_cons.to_comp.comp (h₀.comp fst) (const [])
  have ht' (p : X × ℕ) (n : ℕ) :
      Nat.rec (motive := fun _ => List Y) [f p.1 0]
        (fun k L => grow p (k,L)) n =
        (List.range (n+1)).map (f p.1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.map_cons,List.map_nil,he p.1 n]
      exact congrArg (fun L => grow p (n,L)) ih
  have ht : Computable (fun p : X × ℕ =>
      (List.range (p.2+1)).map (f p.1)) :=
    (Computable.nat_rec snd hinit hg).of_eq fun p => ht' p p.2
  apply Computable₂.mk
  exact ((Primrec.list_getD d).to_comp.comp ht snd).of_eq
    fun p => ageRangeLookup (f p.1) d (Nat.lt_succ_self p.2)

theorem ageTree_with (d : Y) {a : X → ℕ → Y} {n e : X → Y → Y}
    {m : X → Y → Y → Y}
    (ha : Computable₂ a) (hn : Computable₂ n)
    (hm : Computable₂ (fun x (p : Y × Y) => m x p.1 p.2))
    (he : Computable₂ e) :
    Computable₂ (fun x => ageTree (a x) (n x) (m x) (e x)) := by
  let step (p : X × ℕ) (L : List Y) :=
    ageNode (a p.1) (n p.1) (m p.1) (e p.1) p.2
      (L.getD p.2.unpair.2 d)
      (L.getD p.2.unpair.2.unpair.1 d)
      (L.getD p.2.unpair.2.unpair.2 d)
  have hs : Computable₂ step := by
    apply Computable₂.mk
    have hx : Computable (fun p : (X × ℕ) × List Y => p.1.1) :=
      fst.comp fst
    have hk : Computable (fun p : (X × ℕ) × List Y => p.1.2) :=
      snd.comp fst
    have ht := fst.comp (unpair.comp hk)
    have hd := snd.comp (unpair.comp hk)
    have get := (Primrec.list_getD d).to_comp
    have hp := get.comp snd hd
    have hl := get.comp snd (fst.comp (unpair.comp hd))
    have hr := get.comp snd (snd.comp (unpair.comp hd))
    have test (i : ℕ) := Primrec.eq.decide.to_comp.comp ht (const i)
    refine (Computable.cond (test 4) (hn.comp hx hp)
      (Computable.cond (test 5) (hm.comp hx (hl.pair hr))
        (Computable.cond (test 6) (he.comp hx hp)
          (ha.comp hx (Primrec.succ.to_comp.comp hk))))).of_eq fun p => ?_
    by_cases h₄ : p.1.2.unpair.1 = 4
    · simp [step,ageNode,h₄]
    by_cases h₅ : p.1.2.unpair.1 = 5
    · simp [step,ageNode,h₅]
    by_cases h₆ : p.1.2.unpair.1 = 6 <;> simp [step,ageNode,h₄,h₅,h₆]
  refine ageByTableWith d ?_ hs ?_
  · exact (ha.comp Computable.id (const 0)).of_eq fun x => by
      change a x 0 = ageTree (a x) (n x) (m x) (e x) 0
      rw [ageTree]
  intro x k
  have h := Nat.lt_succ_of_le (Nat.unpair_right_le k)
  have l := (Nat.unpair_left_le _).trans_lt h
  have r := (Nat.unpair_right_le _).trans_lt h
  unfold step
  rw [ageRangeLookup _ _ h,ageRangeLookup _ _ l,ageRangeLookup _ _ r]
  exact ageTree_succ (a x) (n x) (m x) (e x) k

def ageCodeLeaf (i : ℕ) := Nat.pair 0 i + 1

def ageCodeNeg (p : ℕ) := Nat.pair 4 p + 1

def ageCodeAnd (p q : ℕ) := Nat.pair 5 (Nat.pair p q) + 1

def ageCodeEx (p : ℕ) := Nat.pair 6 p + 1

def ageCodeOr (p q : ℕ) :=
  ageCodeNeg (ageCodeAnd (ageCodeNeg p) (ageCodeNeg q))

theorem ageCodeLeaf_computable : Computable ageCodeLeaf :=
  (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0) .id)).to_comp

theorem ageCodeNeg_computable : Computable ageCodeNeg :=
  (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 4) .id)).to_comp

theorem ageCodeAnd_computable : Computable₂ ageCodeAnd :=
  (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 5) Primrec₂.natPair)).to_comp

theorem ageCodeEx_computable : Computable ageCodeEx :=
  (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 6) .id)).to_comp

theorem ageCodeOr_computable : Computable₂ ageCodeOr :=
  ageCodeNeg_computable.comp (ageCodeAnd_computable.comp
    (ageCodeNeg_computable.comp fst) (ageCodeNeg_computable.comp snd))

variable (a : ℕ → List ℕ → Prop) (p q : ℕ) (xs : List ℕ)

theorem ageIndexSat_leaf :
    ageIndexSat a (ageCodeLeaf p) xs ↔ a (ageCodeLeaf p) xs := by
  simp [ageIndexSat,ageCodeLeaf,ageTree_succ,ageNode]

theorem ageIndexSat_neg :
    ageIndexSat a (ageCodeNeg p) xs ↔ ¬ ageIndexSat a p xs := by
  simp [ageIndexSat,ageCodeNeg,ageTree_succ,ageNode]

theorem ageIndexSat_and :
    ageIndexSat a (ageCodeAnd p q) xs ↔
      ageIndexSat a p xs ∧ ageIndexSat a q xs := by
  simp [ageIndexSat,ageCodeAnd,ageTree_succ,ageNode]

theorem ageIndexSat_ex :
    ageIndexSat a (ageCodeEx p) xs ↔ ∃ k, ageIndexSat a p (k :: xs) := by
  simp [ageIndexSat,ageCodeEx,ageTree_succ,ageNode]

theorem ageIndexSat_or :
    ageIndexSat a (ageCodeOr p q) xs ↔
      ageIndexSat a p xs ∨ ageIndexSat a q xs := by
  simp [ageCodeOr,ageIndexSat_neg,ageIndexSat_and,Classical.or_iff_not_imp_left]

end
end FixedQuery.Astra
