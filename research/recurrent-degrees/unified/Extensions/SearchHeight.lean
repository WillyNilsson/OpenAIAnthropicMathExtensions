import Extensions.Projection

/-! Extend the bounded evaluator to a general computable predicate.
The only logical input is a witness height for each fixed formula.
An unsuccessful height is detected by one finite computation. -/
namespace Extensions.SearchHeight
open FixedQuery Jump Pooling Substitution Towers Computable BoundedEval
open scoped Classical

variable (P : ℕ → Prop) (hp : Computable (fun x => decide (P x)))

def Bound : Prop := ∀ d, ∃ k, ∀ x, (∃ y, holds (single P) d (Nat.pair y x)) →
  ∃ y ≤ tower k x, holds (single P) d (Nat.pair y x)

def Enough (z k : ℕ) := ∀ d ≤ z, ∀ x, (∃ y, holds (single P) d (Nat.pair y x)) →
  ∃ y ≤ tower k x, holds (single P) d (Nat.pair y x)

theorem sufficient (a : Bound P) (z : ℕ) : ∃ k, Enough P z k := by
  obtain ⟨f,h⟩ := Classical.axiomOfChoice (a)
  obtain ⟨k,g⟩ := (Set.finite_range (fun i : Fin (z+1) => f i)).bddAbove
  refine ⟨k,fun d l x e => ?_⟩
  obtain ⟨y,r,w⟩ := h d x e
  have le : f d ≤ k := g (Set.mem_range_self (⟨d,Nat.lt_succ_of_le l⟩ : Fin (z+1)))
  exact ⟨y,r.trans (heights x le),w⟩

noncomputable def trials (k n d x : ℕ) :=
  someBit (tower k x) fun y => Unary.run P k n (Nat.pair d (Nat.pair y x))

def Good (z k : ℕ) := ∀ n ≤ z, ∀ d < n, ∀ x y,
  Unary.run P k n (Nat.pair d (Nat.pair y x)) = true → trials P k n d x = true

theorem correct {z k : ℕ} (a : Enough P z k ∨ Good P z k)
    (n : ℕ) (hn : n ≤ z+1) (j : ℕ) (hj : j < n) (x : ℕ) :
    Unary.run P k n (Nat.pair j x) = true ↔ holds (single P) j x := by
  induction n generalizing j x with
  | zero => omega
  | succ n ih =>
    have h := ih (by omega)
    cases j with
    | zero => simp [Unary.run,Unary.branch,holds]
    | succ i =>
      have d := Nat.unpair_right_le i
      have l := Nat.unpair_left_le i.unpair.2
      have r := Nat.unpair_right_le i.unpair.2
      have hd : i.unpair.2 < n := by omega
      rw [Unary.run,holds]
      simp only [Unary.branch,layer,Nat.unpair_pair,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      split_ifs
      · rw [← h _ hd]; simp
      · simp [h i.unpair.2.unpair.1 (by omega),h i.unpair.2.unpair.2 (by omega)]
      · change trials P k n i.unpair.2 x = true ↔ _
        constructor
        · intro e
          rw [trials,someBit,decide_eq_true_eq] at e
          obtain ⟨y,_,f⟩ := e
          exact ⟨y,(h _ hd _).mp f⟩
        · intro e
          rcases a with b|b
          · obtain ⟨y,sm,f⟩ := b _ (by omega) _ e
            rw [trials,someBit,decide_eq_true_eq]
            exact ⟨y,sm,(h _ hd _).mpr f⟩
          · obtain ⟨y,f⟩ := e
            exact b n (by omega) _ hd x y ((h _ hd _).mpr f)
      · exact by simp

theorem exists_good (a : Bound P) (z : ℕ) : ∃ k, Good P z k := by
  obtain ⟨k,h⟩ := sufficient P a z
  refine ⟨k,fun n l d b x y e => ?_⟩
  have c := correct P (Or.inl h) n (by omega) d b
  obtain ⟨w,p,g⟩ := h d (by omega) x ⟨y,(c _).mp e⟩
  rw [trials,someBit,decide_eq_true_eq]
  exact ⟨w,p,(c _).mpr g⟩

noncomputable def miss (p : ℕ × ℕ) (i : ℕ) : Bool :=
  let n := i.unpair.1
  let d := i.unpair.2.unpair.1
  let x := i.unpair.2.unpair.2.unpair.1
  let y := i.unpair.2.unpair.2.unpair.2
  decide (n ≤ p.1) && decide (d+1 ≤ n) &&
    Unary.run P p.2 n (Nat.pair d (Nat.pair y x)) && !(trials P p.2 n d x)

include hp in
theorem miss_c : Computable₂ (miss P) := by
  have k : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.2) := snd.comp fst
  have u : Computable (fun p : (ℕ × ℕ) × ℕ => p.2.unpair) := unpair.comp snd
  have n := fst.comp u
  have v := unpair.comp (snd.comp u)
  have d := fst.comp v
  have w := unpair.comp (snd.comp v)
  have x := fst.comp w
  have y := snd.comp w
  have pairing := Primrec₂.natPair.to_comp
  have le := Primrec.nat_le.decide.to_comp
  have andC := Primrec.and.to_comp
  apply Computable₂.mk
  apply andC.comp (andC.comp (andC.comp (le.comp n (fst.comp fst))
    (le.comp (Primrec.succ.to_comp.comp d) n)) (Unary.run_c P hp k n (pairing.comp d (pairing.comp y x))))
  apply Primrec.not.to_comp.comp
  apply someBit_c (tower_c.comp k x)
  apply Computable₂.mk
  exact Unary.run_c P hp (k.comp fst) (n.comp fst) (pairing.comp (d.comp fst) (pairing.comp snd (x.comp fst)))

theorem no_miss (z k : ℕ) : ¬ (∃ i, miss P (z,k) i = true) ↔ Good P z k := by
  constructor
  · intro h n hn d hd x y f
    by_contra no
    apply h
    exact ⟨Nat.pair n (Nat.pair d (Nat.pair x y)),by simp [miss,hn,Nat.succ_le_of_lt hd,f,no]⟩
  · rintro a ⟨i,f⟩
    simp only [miss,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at f
    exact Bool.false_ne_true (f.2.symm.trans (a _ f.1.1.1 _ f.1.1.2 _ _ f.1.2))

variable {O : Set (ℕ →. ℕ)}

private theorem liftC {f : ℕ → ℕ} (h : Computable f) :
    Nat.RecursiveIn O (fun i => Part.some (f i)) := RecursiveIn.iff_nat.mp h.computableIn

include hp in
theorem select (a : Bound P) (ho : Nat.RecursiveIn O haltOracle) :
    ∃ k : ℕ → ℕ, Nat.RecursiveIn O (fun z => Part.some (k z)) ∧ ∀ z, Good P z (k z) := by
  obtain ⟨ask,ha,e⟩ := Batch.questions (miss_c P hp)
  let k := fun z => Nat.find (exists_good P a z)
  have spec (z : ℕ) : Good P z (k z) := Nat.find_spec (exists_good P a z)
  have eq (z i : ℕ) : ¬halts (ask (z,i)) ↔ Good P z i := (not_congr (e _)).trans (no_miss P _ _)
  have check : Nat.RecursiveIn O (fun i => Part.some (if Good P i.unpair.1 i.unpair.2 then 0 else 1)) := by
    apply ((liftC (Primrec.nat_sub.to_comp.comp (const 1) Computable.id)).comp
      (ho.comp (liftC (ha.comp unpair)))).of_eq
    intro i
    by_cases h : halts (ask i.unpair)
    · have no := mt (eq i.unpair.1 i.unpair.2).mpr (not_not.mpr h)
      simp [haltOracle,h,no]
    · have g := (eq i.unpair.1 i.unpair.2).mp h
      simp [haltOracle,h,g]
  refine ⟨k,?_,spec⟩
  apply check.rfind.of_eq_tot
  intro z
  apply Nat.mem_rfind.mpr
  constructor
  · simp [spec]
  · intro i hi
    have no : ¬ Good P z i := Nat.find_min (exists_good P a z) hi
    simp [no]

include hp in
theorem compiler (a : Bound P) (ho : Nat.RecursiveIn O haltOracle) :
    Compiles O (holds (single P)) := by
  obtain ⟨k,hk,h⟩ := select P hp a ho
  let f (z x : ℕ) := cond (Unary.run P z.unpair.2 (z.unpair.1+1) (Nat.pair z.unpair.1 x)) 1 0
  have hf : Computable₂ f := by
    apply Computable₂.mk
    have z : Computable (fun p : ℕ × ℕ => p.1.unpair) := unpair.comp fst
    exact (Unary.run_c P hp (snd.comp z) (Primrec.succ.to_comp.comp (fst.comp z))
      (Primrec₂.natPair.to_comp.comp (fst.comp z) snd)).cond (const 1) (const 0)
  obtain ⟨make,hc,he⟩ := Runs.specialize_program (f := fun z x => Part.some (f z x))
    (show Computable (fun p : ℕ × ℕ => f p.1 p.2) from hf).partrec.to₂
  refine ⟨fun z => make (Nat.pair z (k z)),?_,fun z => ⟨?_,?_⟩⟩
  · apply ((liftC (Computable.encode.comp hc)).comp ((liftC Computable.id).pair hk)).of_eq
    intro z; simp [Seq.seq]
  · intro x; rw [he]; trivial
  · intro x
    rw [he,Part.mem_some_iff,← correct P (Or.inr (h z)) (z+1) le_rfl z (by omega) x]
    simp only [f,Nat.unpair_pair]
    cases Unary.run P (k z) (z+1) (Nat.pair z x) <;> decide

end Extensions.SearchHeight
