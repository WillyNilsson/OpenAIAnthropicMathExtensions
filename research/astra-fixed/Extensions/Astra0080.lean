import Extensions.Astra0079

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {A C : Type}

theorem EchoCopy.shorten {w : ℕ → A} {t k l : ℕ}
    (h : EchoCopy w t l) (hk : k ≤ l) : EchoCopy w t k :=
  fun i hi => h i (hi.trans_le hk)

theorem echoMarked_align {w : ℕ → A} {p : ℕ → ℕ}
    (hp : StrictMono p) (mark : A → Prop)
    (marks : ∀ u, mark (w u) ↔ ∃ i, p i = u)
    (t j : ℕ) (start : p j = t + p 0) (i : ℕ)
    (copy : EchoCopy w t (p i+1)) :
    p (j+i) = t + p i := by
  induction i with
  | zero => exact start
  | succ i ih =>
    change EchoCopy w t (p (i+1)+1) at copy
    have inc : p i < p (i+1) := hp (Nat.lt_succ_self i)
    have prev := ih (copy.shorten (Nat.add_le_add_right inc.le 1))
    have atEnd : mark (w (t+p (i+1))) := by
      rw [copy _ (by omega)]
      exact (marks _).mpr ⟨i+1,rfl⟩
    obtain ⟨m,hm⟩ := (marks _).mp atEnd
    have lower : j+i < m := hp.lt_iff_lt.mp (by omega)
    have next : j+(i+1) ≤ m := by omega
    rcases eq_or_lt_of_le next with he | he
    · rw [he,hm]
    · have less := hp he
      have more := hp (show j+i < j+(i+1) by omega)
      let u := p (j+(i+1)) - t
      have hu : t+u = p (j+(i+1)) := by unfold u; omega
      have hmark : mark (w u) := by
        rw [← copy u (by omega),hu]
        exact (marks _).mpr ⟨j+(i+1),rfl⟩
      obtain ⟨r,hr⟩ := (marks _).mp hmark
      have lo : i < r := hp.lt_iff_lt.mp (by omega)
      have hi : r < i+1 := hp.lt_iff_lt.mp (by omega)
      omega

theorem EchoWord.select {w : ℕ → A} (hw : EchoWord w)
    {p : ℕ → ℕ} (hp : StrictMono p) (mark : A → Prop)
    (marks : ∀ u, mark (w u) ↔ ∃ i, p i = u)
    {v : ℕ → C}
    (locality : ∀ i, ∃ l, ∀ t j, EchoCopy w t l →
      p j = t + p i → v j = v i) :
    EchoWord v := by
  have transfer (k : ℕ) : ∃ l, ∀ t j, EchoCopy w t l →
      p j = t + p 0 → EchoCopy v j k := by
    induction k with
    | zero =>
      exact ⟨0,fun _ _ _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ k ih =>
      obtain ⟨l,old⟩ := ih
      obtain ⟨r,last⟩ := locality k
      refine ⟨l+r+p k+1,?_⟩
      intro t j copy start i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact old t j (copy.shorten (by omega)) start i h
      · subst i
        exact last t (j+k) (copy.shorten (by omega))
          (echoMarked_align hp mark marks t j start k (copy.shorten (by omega)))
  intro k N
  obtain ⟨l,ok⟩ := transfer k
  obtain ⟨t,ht,copy⟩ := hw (l+p 0+1) (p N)
  have first : mark (w (t+p 0)) := by
    rw [copy _ (by omega)]
    exact (marks _).mpr ⟨0,rfl⟩
  obtain ⟨j,hj⟩ := (marks _).mp first
  exact ⟨j,hp.le_iff_le.mp (by omega),ok t j (copy.shorten (by omega)) hj⟩

theorem echoState_add (δ : A → ℕ → ℕ) (q : ℕ) (w : ℕ → A)
    (s i : ℕ) :
    Runs.state δ (Runs.state δ q w s) (fun t => w (s+t)) i =
      Runs.state δ q w (s+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change Runs.state δ (Runs.state δ q w s) (fun t => w (s+t)) (i+1) =
      Runs.state δ q w ((s+i)+1)
    rw [Runs.state_next,Runs.state_next,ih]

theorem echoOften_shift (δ : A → ℕ → ℕ) (q : ℕ) (w : ℕ → A)
    (s : ℕ) (seen : A → ℕ → Prop) :
    (∀ N, ∃ i ≥ N, seen (w i) (Runs.state δ q w i)) ↔
    ∀ N, ∃ i ≥ N, seen (w (s+i))
      (Runs.state δ (Runs.state δ q w s) (fun t => w (s+t)) i) := by
  simp only [echoState_add]
  constructor
  · intro h N
    obtain ⟨i,hi,hit⟩ := h (s+N)
    exact ⟨i-s,by omega,by rw [Nat.add_sub_of_le (by omega : s ≤ i)]; exact hit⟩
  · intro h N
    obtain ⟨i,hi,hit⟩ := h N
    exact ⟨s+i,by omega,hit⟩

theorem echoTailProfile [Primcodable A] (M : OracleNumbering)
    {w : ℕ → ℕ → A} {δ : ℕ × A → ℕ → ℕ}
    {q s b n : ℕ → ℕ} {seen : (ℕ × ℕ) × A → ℕ → Bool}
    {accept : ℕ → List Bool → Bool}
    (hw : Computable₂ w) (hd : Computable₂ δ)
    (hq : Computable q) (hs : Computable s)
    (hb : Computable b) (hn : Computable n)
    (hseen : Computable₂ seen) (ha : Computable₂ accept)
    (recurs : ∀ x, EchoWord fun i => w x (s x+i))
    (bound : ∀ x i, s x ≤ i →
      Runs.state (fun a => δ (x,a)) (q x) (w x) i < b x) :
    TTProfile (fun e => decide (M.K e))
      (fun x => accept x ((List.range (n x)).map fun j =>
        decide (∀ N, ∃ i ≥ N, seen ((x,j),w x i)
          (Runs.state (fun a => δ (x,a)) (q x) (w x) i) = true)) = true)
      (fun x => (b x+1)*(n x+1)) := by
  let v (x i : ℕ) := w x (s x+i)
  let init (x : ℕ) := Runs.state (fun a => δ (x,a)) (q x) (w x) (s x)
  have hv : Computable₂ v :=
    hw.comp fst (Primrec.nat_add.to_comp.comp (hs.comp fst) snd)
  have hi : Computable init :=
    (Runs.uniform_state_computable hw hq hd).comp Computable.id hs
  have run := Runs.uniform_state_computable hv hi hd
  let hit (p : ℕ × ℕ) (i : ℕ) :=
    seen (p,v p.1 i) (Runs.state (fun a => δ (p.1,a)) (init p.1) (v p.1) i)
  have hh : Computable₂ hit :=
    hseen.comp (fst.pair (hv.comp (fst.comp fst) snd))
      (run.comp (fst.comp fst) snd)
  refine echoPeakProfile M hb hn (echoScore_comp hv hi hb hd) hh ha ?_
  intro x
  have small (i : ℕ) :
      Runs.state (fun a => δ (x,a)) (init x) (v x) i < b x := by
    unfold init v
    rw [echoState_add]
    exact bound x _ (by omega)
  obtain ⟨m,hm,attained,top,spec⟩ :=
    echoScore_spec (fun a => δ (x,a)) (init x) (recurs x) small
  refine ⟨m,hm,attained,top,?_⟩
  intro j _
  exact (echoOften_shift (fun a => δ (x,a)) (q x) (w x) (s x)
    (fun a r => seen ((x,j),a) r = true)).trans
      (spec (fun a r => seen ((x,j),a) r = true))

end
end FixedQuery.Astra
