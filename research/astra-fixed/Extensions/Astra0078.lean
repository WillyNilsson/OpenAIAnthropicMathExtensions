import Extensions.Astra0077

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {A X : Type}

def echoTally (b : ℕ) (f : ℕ → Bool) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i k => k + cond (f i) 1 0) b

theorem echoTally_step (b : ℕ) (f : ℕ → Bool) :
    echoTally (b+1) f = echoTally b f + cond (f b) 1 0 := rfl

theorem echoTally_bound (b : ℕ) (f : ℕ → Bool) : echoTally b f ≤ b := by
  induction b with
  | zero => exact le_rfl
  | succ b ih =>
    rw [echoTally_step]
    cases f b <;> simp only [cond_true,cond_false] <;> omega

theorem echoTally_order (b : ℕ) {f g : ℕ → Bool}
    (h : ∀ i, f i = true → g i = true) :
    echoTally b f ≤ echoTally b g ∧
      (echoTally b g ≤ echoTally b f → ∀ i < b, g i = true → f i = true) := by
  induction b with
  | zero => exact ⟨le_rfl,fun _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ b ih =>
    have last : cond (f b) (1 : ℕ) 0 ≤ cond (g b) 1 0 := by
      cases e : f b with
      | false => exact Nat.zero_le _
      | true => rw [h b e]
    rw [echoTally_step,echoTally_step]
    refine ⟨Nat.add_le_add ih.1 last,?_⟩
    intro rev i hi hg
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | he
    · exact ih.2 (by omega) i hi hg
    · subst i
      have back : cond (g b) (1 : ℕ) 0 ≤ cond (f b) 1 0 := by omega
      by_contra miss
      have hf : f b = false := by
        rw [← Bool.not_eq_true]
        exact miss
      simp [hg,hf] at back

theorem echoTally_comp [Primcodable X] {b : X → ℕ} {f : X → ℕ → Bool}
    (hb : Computable b) (hf : Computable₂ f) :
    Computable fun x => echoTally (b x) (f x) := by
  let step (x : X) (p : ℕ × ℕ) := p.2 + cond (f x p.1) 1 0
  have hs : Computable₂ step :=
    Primrec.nat_add.to_comp.comp (snd.comp snd)
      (Computable.cond (hf.comp fst (fst.comp snd)) (const 1) (const 0))
  exact Computable.nat_rec hb (const 0) hs

def echoJoins (δ : A → ℕ → ℕ) (q : ℕ) (w : ℕ → A) (i r : ℕ) : Bool :=
  decide (Runs.state δ r w i = Runs.state δ q w i)

def echoScore (δ : A → ℕ → ℕ) (q : ℕ) (w : ℕ → A) (b i : ℕ) : ℕ :=
  echoTally b (echoJoins δ q w i)

theorem echoJoins_mono (δ : A → ℕ → ℕ) (q : ℕ) (w : ℕ → A)
    {i k : ℕ} (hik : i ≤ k) (r : ℕ) :
    echoJoins δ q w i r = true → echoJoins δ q w k r = true := by
  simp only [echoJoins,decide_eq_true_iff]
  intro h
  induction k, hik using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [Runs.state_next,Runs.state_next,ih]

theorem echoScore_comp [Primcodable X] [Primcodable A]
    {w : X → ℕ → A} {q b : X → ℕ} {δ : X × A → ℕ → ℕ}
    (hw : Computable₂ w) (hq : Computable q) (hb : Computable b)
    (hd : Computable₂ δ) :
    Computable₂ fun x => echoScore (fun a => δ (x,a)) (q x) (w x) (b x) := by
  have hv : Computable₂ (fun p : X × ℕ =>
      Runs.state (fun a => δ (p.1,a)) p.2 (w p.1)) :=
    Runs.uniform_state_computable
      (trans := fun z : (X × ℕ) × A => δ (z.1.1,z.2))
      (hw.comp (fst.comp fst) snd) snd
      (hd.comp ((fst.comp (fst.comp fst)).pair (snd.comp fst)) snd)
  apply Computable₂.mk
  refine echoTally_comp (f := fun p : X × ℕ =>
    echoJoins (fun a => δ (p.1,a)) (q p.1) (w p.1) p.2) (hb.comp fst) ?_
  apply Computable₂.mk
  exact Primrec.eq.decide.to_comp.comp
    (hv.comp ((fst.comp fst).pair snd) (snd.comp fst))
    ((Runs.uniform_state_computable hw hq hd).comp (fst.comp fst) (snd.comp fst))

theorem echoScore_return (δ : A → ℕ → ℕ) (q : ℕ) {w : ℕ → A}
    (hw : EchoWord w) {b : ℕ} (bound : ∀ i, Runs.state δ q w i < b)
    {i : ℕ} (peak : ∀ k, echoScore δ q w b k ≤ echoScore δ q w b i)
    (N : ℕ) :
    ∃ t ≥ N, w (t+i) = w i ∧ Runs.state δ q w (t+i) = Runs.state δ q w i := by
  let c (k : ℕ) : Fin b := ⟨Runs.state δ q w k,bound k⟩
  obtain ⟨k,hk,t,ht,copy,eq⟩ := echoColor hw c (i+1) N
  have hit : echoJoins δ q w k (Runs.state δ q w t) = true := by
    rw [echoJoins,decide_eq_true_iff]
    exact (copy.run δ q k le_rfl).symm.trans (congrArg Fin.val eq)
  have hi : i ≤ k := by omega
  have back := (echoTally_order b (echoJoins_mono δ q w hi)).2
    (peak k) _ (bound t) hit
  refine ⟨t,ht,copy i hk,?_⟩
  rw [copy.run δ q i hi]
  exact decide_eq_true_iff.mp back

theorem echoScore_spec (δ : A → ℕ → ℕ) (q : ℕ) {w : ℕ → A}
    (hw : EchoWord w) {b : ℕ} (bound : ∀ i, Runs.state δ q w i < b) :
    ∃ m ≤ b, (∃ j, echoScore δ q w b j = m) ∧
      (∀ i, echoScore δ q w b i ≤ m) ∧
      ∀ seen : A → ℕ → Prop,
        (∀ N, ∃ i ≥ N, seen (w i) (Runs.state δ q w i)) ↔
          ∃ i, m ≤ echoScore δ q w b i ∧ seen (w i) (Runs.state δ q w i) := by
  let P (m : ℕ) := ∃ j, echoScore δ q w b j = m
  have small (i : ℕ) : echoScore δ q w b i ≤ b :=
    echoTally_bound b _
  obtain ⟨j,hj⟩ := Nat.findGreatest_spec (P := P) (small 0) ⟨0,rfl⟩
  have peak (i : ℕ) : echoScore δ q w b i ≤ echoScore δ q w b j := by
    rw [hj]
    exact Nat.le_findGreatest (P := P) (small i) ⟨i,rfl⟩
  refine ⟨_,small j,⟨j,rfl⟩,peak,fun seen => ?_⟩
  constructor
  · intro often
    obtain ⟨i,hi,hit⟩ := often j
    exact ⟨i,(echoTally_order b (echoJoins_mono δ q w hi)).1,hit⟩
  · rintro ⟨i,hi,hit⟩ N
    obtain ⟨t,ht,letter,state⟩ :=
      echoScore_return δ q hw bound (i := i) (fun k => (peak k).trans hi) N
    exact ⟨t+i,by omega,by rw [letter,state]; exact hit⟩

end
end FixedQuery.Astra
