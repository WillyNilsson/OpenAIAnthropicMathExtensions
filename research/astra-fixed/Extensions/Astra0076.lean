import Extensions.Astra0075

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {O : Set (ℕ →. ℕ)}

theorem sparseOraclePost {g : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (hg : Nat.RecursiveIn O (fun x => Part.some (g x)))
    (hf : Computable₂ f) :
    Nat.RecursiveIn O (fun x => Part.some (f x (g x))) := by
  have hi : Nat.RecursiveIn O (fun x => Part.some x) :=
    RecursiveIn.iff_nat.mp
      (show Computable (fun x : ℕ => x) from Computable.id).computableIn
  have hc : Computable fun p : ℕ => f p.unpair.1 p.unpair.2 :=
    hf.comp (fst.comp unpair) (snd.comp unpair)
  have hr : Nat.RecursiveIn O
      (fun p => Part.some (f p.unpair.1 p.unpair.2)) :=
    RecursiveIn.iff_nat.mp hc.computableIn
  exact (hr.comp (hi.pair hg)).of_eq fun x => by simp [Seq.seq]

theorem sparseOracleSearch {g : ℕ → ℕ} {test : ℕ → ℕ → Bool}
    (hg : Nat.RecursiveIn O (fun p => Part.some (g p)))
    (ht : Computable₂ test)
    (hex : ∀ x, ∃ n, test (Nat.pair x n) (g (Nat.pair x n)) = true) :
    ∃ n : ℕ → ℕ, Nat.RecursiveIn O (fun x => Part.some (n x)) ∧
      ∀ x, test (Nat.pair x (n x)) (g (Nat.pair x (n x))) = true := by
  let code (p y : ℕ) := cond (test p y) (0 : ℕ) 1
  have hc : Computable₂ code :=
    Computable.cond ht (const 0) (const 1)
  refine ⟨fun x => Nat.find (hex x),?_,fun x => Nat.find_spec (hex x)⟩
  apply (Nat.RecursiveIn.rfind (sparseOraclePost hg hc)).of_eq
  intro x
  apply Part.eq_some_iff.mpr
  apply Nat.mem_rfind.mpr
  constructor
  · simp [code,Nat.find_spec (hex x)]
  · intro i hi
    have miss : test (Nat.pair x i) (g (Nat.pair x i)) = false := by
      rw [← Bool.not_eq_true]
      exact Nat.find_min (hex x) hi
    simp [code,miss]

variable {A Q : Type} [Primcodable A] [Primcodable Q]
  [DecidableEq A] [DecidableEq Q]

theorem sparseBound_relative (d : A) (δ : ℕ → A → Q → Q) (q : ℕ → Q)
    {w : ℕ → ℕ → A} {read : ℕ → List A} {g : ℕ → ℕ}
    (hv : Computable₂ fun x => Runs.state (δ x) (q x) (w x))
    (hw : Computable₂ w) (hr : Computable read)
    (hg : Nat.RecursiveIn O (fun p => Part.some (g p)))
    (forecast : ∀ x, SparseForecast (w x) (fun s => read (g (Nat.pair x s))))
    (finite : ∀ x, Set.Finite (Set.range (Runs.state (δ x) (q x) (w x)))) :
    ∃ b : ℕ → ℕ, Nat.RecursiveIn O (fun x => Part.some (b x)) ∧
      ∀ x i, ∃ j < b x,
        Runs.state (δ x) (q x) (w x) j = Runs.state (δ x) (q x) (w x) i ∧
          w x j = w x i := by
  let v (x : ℕ) := Runs.state (δ x) (q x) (w x)
  let key (p : ℕ) := Nat.pair p.unpair.1 p.unpair.2.unpair.1
  have hk : Computable key :=
    Primrec₂.natPair.to_comp.comp (fst.comp unpair)
      (fst.comp (unpair.comp (snd.comp unpair)))
  have hk' : Nat.RecursiveIn O (fun p => Part.some (key p)) :=
    RecursiveIn.iff_nat.mp hk.computableIn
  have hlook : Nat.RecursiveIn O (fun p => Part.some (g (key p))) :=
    (hg.comp hk').of_eq fun _ => by simp
  let test (p y : ℕ) :=
    sparseTourCheck d (v p.unpair.1) (w p.unpair.1) (read y)
      p.unpair.2.unpair.1 p.unpair.2.unpair.2
  have ht : Computable₂ test := by
    apply Computable₂.mk
    have hx : Computable fun p : ℕ × ℕ => p.1.unpair.1 :=
      fst.comp (unpair.comp fst)
    have hn : Computable fun p : ℕ × ℕ => p.1.unpair.2.unpair :=
      unpair.comp (snd.comp (unpair.comp fst))
    exact sparseTourCheck_comp d
      (v := fun p : ℕ × ℕ => v p.1.unpair.1)
      (w := fun p : ℕ × ℕ => w p.1.unpair.1)
      (hv.comp (hx.comp fst) snd) (hw.comp (hx.comp fst) snd)
      (hr.comp snd) (fst.comp hn) (snd.comp hn)
  have hex (x : ℕ) : ∃ n, test (Nat.pair x n) (g (key (Nat.pair x n))) = true := by
    obtain ⟨s,t,cert⟩ := sparseFiniteTour (δ x) (q x) (w x)
      (fun s => read (g (Nat.pair x s))) (forecast x) (finite x)
    refine ⟨Nat.pair s t,?_⟩
    simpa only [test,key,Nat.unpair_pair] using
      (sparseTourCheck_iff d (v x) (w x) (read (g (Nat.pair x s))) s t).mpr cert
  obtain ⟨n,hn,ok⟩ := sparseOracleSearch hlook ht hex
  refine ⟨fun x => (n x).unpair.2,
    sparseOraclePost (f := fun _ m => m.unpair.2) hn (snd.comp (unpair.comp snd)),?_⟩
  intro x i
  have hc := ok x
  simp only [test,key,Nat.unpair_pair] at hc
  have tour := (sparseTourCheck_iff d (v x) (w x)
    (read (g (Nat.pair x (n x).unpair.1))) (n x).unpair.1 (n x).unpair.2).mp hc
  by_cases hi : i < (n x).unpair.1
  · exact ⟨i,hi.trans tour.lt,rfl,rfl⟩
  obtain ⟨j,_,hj,eq,ha⟩ :=
    tour.replay ((forecast x).1 _) i (Nat.le_of_not_gt hi)
  exact ⟨j,hj,eq,ha⟩

theorem sparseHit_relative (d : A) (δ : ℕ → A → Q → Q) (q : ℕ → Q)
    {w : ℕ → ℕ → A} {read : ℕ → List A} {g : ℕ → ℕ}
    {hit : ℕ × A → Q → Bool}
    (hv : Computable₂ fun x => Runs.state (δ x) (q x) (w x))
    (hw : Computable₂ w) (hr : Computable read)
    (hg : Nat.RecursiveIn O (fun p => Part.some (g p)))
    (hh : Computable₂ hit)
    (forecast : ∀ x, SparseForecast (w x) (fun s => read (g (Nat.pair x s))))
    (finite : ∀ x, Set.Finite (Set.range (Runs.state (δ x) (q x) (w x)))) :
    Nat.RecursiveIn O (fun x => Part.some
      (if ∃ i, hit (x,w x i) (Runs.state (δ x) (q x) (w x) i) = true then 0 else 1)) := by
  obtain ⟨b,hb,cover⟩ := sparseBound_relative d δ q hv hw hr hg forecast finite
  let P (x i : ℕ) := hit (x,w x i) (Runs.state (δ x) (q x) (w x) i)
  have hc : Computable₂ P := hh.comp (fst.pair hw) hv
  let answer (x t : ℕ) := cond (sparseAny 0 t (P x)) (0 : ℕ) 1
  have ha : Computable₂ answer := by
    apply Computable₂.mk
    exact Computable.cond (sparseAny_comp (f := fun p : ℕ × ℕ => P p.1)
      (const 0) snd (hc.comp (fst.comp fst) snd)) (const 0) (const 1)
  apply (sparseOraclePost hb ha).of_eq
  intro x
  have eq : sparseAny 0 (b x) (P x) = true ↔ ∃ i, P x i = true := by
    rw [sparseAny_iff]
    constructor
    · rintro ⟨j,_,_,hj⟩
      exact ⟨j,hj⟩
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj,he,hw'⟩ := cover x i
      refine ⟨j,Nat.zero_le _,hj,?_⟩
      unfold P
      rw [he,hw']
      exact hi
  change Part.some (answer x (b x)) =
    Part.some (if ∃ i, P x i = true then 0 else 1)
  by_cases h : ∃ i, P x i = true
  · simp [answer,h,eq.mpr h]
  · have miss : sparseAny 0 (b x) (P x) = false := by
      rw [← Bool.not_eq_true]
      exact mt eq.mp h
    simp [answer,h,miss]

end
end FixedQuery.Astra
