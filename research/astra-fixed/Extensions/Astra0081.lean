import Extensions.Astra0080

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {A X : Type}

def EchoClosed (δ : A → ℕ → ℕ) (w : ℕ → A) (b : ℕ) : Prop :=
  ∀ i q, q < b → δ (w i) q < b

theorem EchoClosed.state {δ : A → ℕ → ℕ} {w : ℕ → A} {b q : ℕ}
    (h : EchoClosed δ w b) (s i : ℕ) (hq : q < b) :
    Runs.state δ q (fun j => w (s+j)) i < b := by
  induction i with
  | zero => exact hq
  | succ i ih =>
    rw [Runs.state_next]
    exact h (s+i) _ ih

def echoImage (δ : A → ℕ → ℕ) (w : ℕ → A) (b i : ℕ) : Finset ℕ :=
  (Finset.range b).image fun q => Runs.state δ q w i

theorem echoImage_mem (δ : A → ℕ → ℕ) (w : ℕ → A) (b i r : ℕ) :
    r ∈ echoImage δ w b i ↔ ∃ q < b, Runs.state δ q w i = r := by
  simp [echoImage]

theorem echoSyncCut (δ : A → ℕ → ℕ) (w : ℕ → A) (b : ℕ)
    (closed : EchoClosed δ w b) :
    ∃ n, ∀ t, EchoCopy w t n → ∀ s ≤ t, ∀ q < b, ∃ r < b,
      Runs.state δ q (fun i => w (s+i)) (t-s+n) =
        Runs.state δ r w (t+n) := by
  let P (m : ℕ) := ∃ i, (echoImage δ w b i).card = m
  have hex : ∃ m, P m := ⟨_,0,rfl⟩
  obtain ⟨n,hn⟩ := Nat.find_spec hex
  refine ⟨n,?_⟩
  intro t copy s hs q hq
  have sub : echoImage δ w b (t+n) ⊆ echoImage δ w b n := by
    intro y hy
    obtain ⟨r,hr,he⟩ := (echoImage_mem δ w b (t+n) y).mp hy
    apply (echoImage_mem δ w b n y).mpr
    refine ⟨Runs.state δ r w t,?_,?_⟩
    · simpa only [Nat.zero_add] using closed.state 0 t hr
    · rw [← copy.run δ r n le_rfl]
      exact he
  have same : echoImage δ w b (t+n) = echoImage δ w b n := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [hn]
    exact Nat.find_min' hex ⟨t+n,rfl⟩
  let a := Runs.state δ q (fun i => w (s+i)) (t-s)
  have read (i : ℕ) (hi : i ≤ n) :
      Runs.state δ a (fun j => w (t+j)) i = Runs.state δ a w i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Runs.state_next,Runs.state_next,copy i hi,ih (by omega)]
  have align : (fun i => w (s+(t-s+i))) = fun i => w (t+i) := by
    funext i
    rw [← Nat.add_assoc,Nat.add_sub_of_le hs]
  have mem : Runs.state δ q (fun i => w (s+i)) (t-s+n) ∈
      echoImage δ w b n := by
    rw [← echoState_add δ q (fun i => w (s+i)) (t-s) n,align]
    change Runs.state δ a (fun i => w (t+i)) n ∈ _
    rw [read n le_rfl]
    exact (echoImage_mem δ w b n _).mpr ⟨a,closed.state s (t-s) hq,rfl⟩
  rw [← same] at mem
  obtain ⟨r,hr,he⟩ := (echoImage_mem δ w b (t+n) _).mp mem
  exact ⟨r,hr,he.symm⟩

theorem echoSync_uniform [Primcodable X] [Primcodable A]
    {w : X → ℕ → A} {δ : X × A → ℕ → ℕ} {b s q : X → ℕ}
    (hw : Computable₂ w) (hd : Computable₂ δ)
    (hb : Computable b) (hs : Computable s) (hq : Computable q)
    (recurs : ∀ x, EchoWord (w x))
    (closed : ∀ x, EchoClosed (fun a => δ (x,a)) (w x) (b x))
    (small : ∀ x, q x < b x) :
    ∃ r : X → ℕ, Computable r ∧ ∀ x, r x < b x ∧
      ∀ seen : A → ℕ → Prop,
        (∀ N, ∃ i ≥ N, seen (w x (s x+i))
          (Runs.state (fun a => δ (x,a)) (q x) (fun j => w x (s x+j)) i)) ↔
        ∀ N, ∃ i ≥ N, seen (w x i)
          (Runs.state (fun a => δ (x,a)) (r x) (w x) i) := by
  let v (x : X) (i : ℕ) := w x (s x+i)
  have hv : Computable₂ v :=
    hw.comp fst (Primrec.nat_add.to_comp.comp (hs.comp fst) snd)
  have hSuffix := Runs.uniform_state_computable hv hq hd
  have hOrigin : Computable₂ (fun p : X × ℕ =>
      Runs.state (fun a => δ (p.1,a)) p.2.unpair.2 (w p.1)) :=
    Runs.uniform_state_computable
      (trans := fun z : (X × ℕ) × A => δ (z.1.1,z.2))
      (hw.comp (fst.comp fst) snd) (snd.comp (unpair.comp snd))
      (hd.comp ((fst.comp (fst.comp fst)).pair (snd.comp fst)) snd)
  let test (x : X) (k : ℕ) :=
    decide (Nat.succ k.unpair.2 ≤ b x) &&
      decide (Runs.state (fun a => δ (x,a)) (q x) (v x) k.unpair.1 =
        Runs.state (fun a => δ (x,a)) k.unpair.2 (w x) (s x+k.unpair.1))
  have ht : Computable₂ test := by
    apply Computable₂.mk
    have delay : Computable fun p : X × ℕ => p.2.unpair.1 :=
      fst.comp (unpair.comp snd)
    exact Primrec.and.to_comp.comp
      (Primrec.nat_le.decide.to_comp.comp
        (Primrec.succ.to_comp.comp (snd.comp (unpair.comp snd))) (hb.comp fst))
      (Primrec.eq.decide.to_comp.comp (hSuffix.comp fst delay)
        (hOrigin.comp Computable.id (Primrec.nat_add.to_comp.comp (hs.comp fst) delay)))
  have hex (x : X) : ∃ k, test x k = true := by
    obtain ⟨n,cut⟩ := echoSyncCut _ _ _ (closed x)
    obtain ⟨t,ht',copy⟩ := recurs x n (s x)
    obtain ⟨r,hr,eq⟩ := cut t copy (s x) ht' (q x) (small x)
    refine ⟨Nat.pair (t-s x+n) r,?_⟩
    simp only [test,Nat.unpair_pair,Bool.and_eq_true,decide_eq_true_iff]
    rw [show s x+(t-s x+n) = t+n by omega]
    exact ⟨hr,eq⟩
  let run (x : X) := Nat.rfindOpt fun k => cond (test x k) (some k) none
  have hr : Partrec run :=
    Partrec.rfindOpt (f := fun x k => cond (test x k) (some k) none)
      (Computable.cond ht (option_some.comp snd) (const none))
  have good (x : X) : ∃ k, k ∈ run x ∧ test x k = true := by
    obtain ⟨j,hj⟩ := hex x
    have dom : (run x).Dom := Nat.rfindOpt_dom.mpr ⟨j,j,by simp [hj]⟩
    obtain ⟨k,hk⟩ := Part.dom_iff_mem.mp dom
    refine ⟨k,hk,?_⟩
    obtain ⟨i,hi⟩ := Nat.rfindOpt_spec hk
    change k ∈ cond (test x i) (some i) none at hi
    cases e : test x i with
    | false => simp [e] at hi
    | true =>
      rw [e,cond_true,Option.mem_def] at hi
      rw [← Option.some.inj hi]
      exact e
  choose k hk ok using good
  have hc : Computable k := hr.of_eq_tot hk
  refine ⟨fun x => (k x).unpair.2,snd.comp (unpair.comp hc),?_⟩
  intro x
  have hit := ok x
  simp only [test,Bool.and_eq_true,decide_eq_true_iff] at hit
  refine ⟨hit.1,?_⟩
  intro seen
  rw [echoOften_shift (fun a => δ (x,a)) (q x) (v x) (k x).unpair.1 seen,
    echoOften_shift (fun a => δ (x,a)) (k x).unpair.2 (w x)
      (s x+(k x).unpair.1) seen]
  rw [hit.2]
  simp only [v,Nat.add_assoc]

end
end FixedQuery.Astra
