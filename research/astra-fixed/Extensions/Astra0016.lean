import Extensions.Astra0015

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {Y Z : Type}

theorem ageRangeLookup (f : ℕ → Y) (d : Y) {i n : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD,hi]

theorem ageByTable [Primcodable Y] {f : ℕ → Y} {step : ℕ → List Y → Y}
    (hs : Computable₂ step)
    (he : ∀ k, f (k+1) = step k ((List.range (k+1)).map f)) :
    Computable f := by
  let grow (_ : ℕ) (p : ℕ × List Y) := p.2 ++ [step p.1 p.2]
  have hg : Computable₂ grow := by
    apply Computable₂.mk
    exact Primrec.list_append.to_comp.comp (snd.comp snd)
      (Primrec.list_cons.to_comp.comp
        (hs.comp (fst.comp snd) (snd.comp snd)) (const []))
  have ht' (n : ℕ) :
      Nat.rec (motive := fun _ => List Y) [f 0]
        (fun k L => grow 0 (k,L)) n = (List.range (n+1)).map f := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.map_cons,List.map_nil,he n]
      exact congrArg (fun L => grow 0 (n,L)) ih
  have ht : Computable (fun n => (List.range (n+1)).map f) :=
    (Computable.nat_rec Computable.id (const [f 0]) hg).of_eq ht'
  refine ((Primrec.list_getD (f 0)).to_comp.comp ht Computable.id).of_eq
    fun n => ageRangeLookup f _ (Nat.lt_succ_self n)

def ageNode (a : ℕ → Y) (neg : Y → Y) (meet : Y → Y → Y)
    (bind : Y → Y) (k : ℕ) (p l r : Y) : Y :=
  if k.unpair.1 = 4 then neg p
  else if k.unpair.1 = 5 then meet l r
  else if k.unpair.1 = 6 then bind p
  else a (k+1)

def ageTree (a : ℕ → Y) (neg : Y → Y) (meet : Y → Y → Y)
    (bind : Y → Y) (z : ℕ) : Y :=
  match z with
  | 0 => a 0
  | k+1 =>
    ageNode a neg meet bind k
      (ageTree a neg meet bind k.unpair.2)
      (ageTree a neg meet bind k.unpair.2.unpair.1)
      (ageTree a neg meet bind k.unpair.2.unpair.2)
  termination_by z
  decreasing_by
    all_goals
      have h := Nat.unpair_right_le k
      have hl := Nat.unpair_left_le k.unpair.2
      have hr := Nat.unpair_right_le k.unpair.2
      omega

theorem ageTree_succ (a : ℕ → Y) (n : Y → Y) (m : Y → Y → Y)
    (e : Y → Y) (k : ℕ) :
    ageTree a n m e (k+1) =
      ageNode a n m e k (ageTree a n m e k.unpair.2)
        (ageTree a n m e k.unpair.2.unpair.1)
        (ageTree a n m e k.unpair.2.unpair.2) := by
  rw [ageTree]

theorem ageTree_sim {a : ℕ → Y} {b : ℕ → Z}
    {n : Y → Y} {m : Y → Y → Y} {e : Y → Y}
    {n' : Z → Z} {m' : Z → Z → Z} {e' : Z → Z}
    (R : Y → Z → Prop) (ha : ∀ i, R (a i) (b i))
    (hn : ∀ x y, R x y → R (n x) (n' y))
    (hm : ∀ x y u v, R x y → R u v → R (m x u) (m' y v))
    (he : ∀ x y, R x y → R (e x) (e' y)) (z : ℕ) :
    R (ageTree a n m e z) (ageTree b n' m' e' z) := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    cases z with
    | zero => simpa only [ageTree] using ha 0
    | succ k =>
      have d := Nat.lt_succ_of_le (Nat.unpair_right_le k)
      have l := (Nat.unpair_left_le _).trans_lt d
      have r := (Nat.unpair_right_le _).trans_lt d
      rw [ageTree_succ a n m e k,ageTree_succ b n' m' e' k]
      unfold ageNode
      split
      · exact hn _ _ (ih _ d)
      · split
        · exact hm _ _ _ _ (ih _ l) (ih _ r)
        · split
          · exact he _ _ (ih _ d)
          · exact ha _

theorem ageTree_computable [Primcodable Y] {a : ℕ → Y}
    {n : Y → Y} {m : Y → Y → Y} {e : Y → Y}
    (ha : Computable a) (hn : Computable n) (hm : Computable₂ m)
    (he : Computable e) : Computable (ageTree a n m e) := by
  let step (k : ℕ) (L : List Y) :=
    ageNode a n m e k (L.getD k.unpair.2 (a 0))
      (L.getD k.unpair.2.unpair.1 (a 0)) (L.getD k.unpair.2.unpair.2 (a 0))
  have hs : Computable₂ step := by
    apply Computable₂.mk
    have ht : Computable (fun p : ℕ × List Y => p.1.unpair.1) :=
      fst.comp (unpair.comp fst)
    have hd : Computable (fun p : ℕ × List Y => p.1.unpair.2) :=
      snd.comp (unpair.comp fst)
    have get := (Primrec.list_getD (a 0)).to_comp
    have hp := get.comp snd hd
    have hl := get.comp snd (fst.comp (unpair.comp hd))
    have hr := get.comp snd (snd.comp (unpair.comp hd))
    have test (i : ℕ) := Primrec.eq.decide.to_comp.comp ht (const i)
    refine (Computable.cond (test 4) (hn.comp hp)
      (Computable.cond (test 5) (hm.comp hl hr)
        (Computable.cond (test 6) (he.comp hp)
          (ha.comp (Primrec.succ.to_comp.comp fst))))).of_eq fun p => ?_
    by_cases h₄ : p.1.unpair.1 = 4
    · simp [step,ageNode,h₄]
    by_cases h₅ : p.1.unpair.1 = 5
    · simp [step,ageNode,h₅]
    by_cases h₆ : p.1.unpair.1 = 6 <;> simp [step,ageNode,h₄,h₅,h₆]
  apply ageByTable hs
  intro k
  have d := Nat.lt_succ_of_le (Nat.unpair_right_le k)
  have l := (Nat.unpair_left_le _).trans_lt d
  have r := (Nat.unpair_right_le _).trans_lt d
  unfold step
  rw [ageRangeLookup _ _ d,ageRangeLookup _ _ l,ageRangeLookup _ _ r]
  exact ageTree_succ a n m e k

theorem ageTree_effective {A : ℕ → AgeReader ℕ} (h : AgeEffective A) :
    AgeEffective (ageTree A AgeReader.neg AgeReader.meet AgeReader.bindMark) := by
  obtain ⟨a,ha,sa⟩ := ageEffective_iff_programs.mp h
  obtain ⟨n,hn,sn⟩ := ageNeg_specialize
  obtain ⟨m,hm,sm⟩ := ageMeet_specialize
  obtain ⟨e,he,se⟩ := ageBind_specialize
  exact ageEffective_iff_programs.mpr
    ⟨ageTree a n m e,ageTree_computable ha hn hm he,
      ageTree_sim AgePresents sa sn (fun x y u v => sm x u y v) se⟩

def ageIndexSat (a : ℕ → List ℕ → Prop) : ℕ → List ℕ → Prop :=
  ageTree a (fun p xs => ¬ p xs) (fun p q xs => p xs ∧ q xs)
    (fun p xs => ∃ k, p (k :: xs))

theorem ageIndex_ttInf {A : ℕ → AgeReader ℕ} {a : ℕ → List ℕ → Prop}
    (h : AgeEffective A) (hb : ∀ z, (A z).Bounded)
    (ha : ∀ z xs, a z xs ↔ (A z).Accepts (ageMarks xs)) :
    Tarski.TTInf (fun z => ageIndexSat a z []) := by
  let R (D : AgeReader ℕ) (p : List ℕ → Prop) :=
    D.Bounded ∧ ∀ xs, p xs ↔ D.Accepts (ageMarks xs)
  have sem (z : ℕ) : R (ageTree A AgeReader.neg AgeReader.meet
      AgeReader.bindMark z) (ageIndexSat a z) := by
    unfold ageIndexSat
    refine ageTree_sim R (fun i => ⟨hb i,ha i⟩) ?_ ?_ ?_ z
    · intro D p hp
      exact ⟨hp.1.neg,fun xs =>
        (not_congr (hp.2 xs)).trans (D.neg_iff _).symm⟩
    · intro D p E q hp hq
      exact ⟨hp.1.meet hq.1,fun xs =>
        (and_congr (hp.2 xs) (hq.2 xs)).trans (D.meet_iff E _).symm⟩
    · intro D p hp
      exact ⟨hp.1.bindMark,fun xs =>
        (exists_congr fun k => hp.2 (k :: xs)).trans
          (AgeReader.bindMark_iff hp.1 xs).symm⟩
  exact (ageTree_effective h).ttInf
    (w := fun _ => ageMarks []) (const []) (fun z => (sem z).2 [])

end
end FixedQuery.Astra
