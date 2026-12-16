import Extensions.Astra0074

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {A Q X : Type}

def SparseForecast (w : ℕ → A) (L : ℕ → List A) : Prop :=
  (∀ s i, s ≤ i → w i ∈ L s) ∧
  ∃ D : A → Prop, Set.Finite {a | D a} ∧ SparseRich w D ∧
    ∃ k, ∀ s ≥ k, ∀ a ∈ L s, D a

theorem sparseFiniteTour (δ : A → Q → Q) (q : Q) (w : ℕ → A)
    (L : ℕ → List A) (forecast : SparseForecast w L)
    (finite : Set.Finite (Set.range (Runs.state δ q w))) :
    ∃ s t, SparseTour (Runs.state δ q w) w (fun a => a ∈ L s) s t := by
  let v := Runs.state δ q w
  let S := Set.range v
  let : Fintype S := finite.fintype
  let r : S := ⟨v 0,0,rfl⟩
  let step (a : A) (p : S) : S :=
    if h : δ a p.val ∈ S then ⟨δ a p.val,h⟩ else r
  have proj (i : ℕ) : (Runs.state step r w i).val = v i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e : δ (w i) (Runs.state step r w i).val = v (i+1) :=
        (congrArg (δ (w i)) ih).trans (Runs.state_next δ q w i).symm
      have mem : δ (w i) (Runs.state step r w i).val ∈ S := ⟨i+1,e.symm⟩
      rw [Runs.state_next]
      simpa only [step,dif_pos mem] using e
  have eq (i j : ℕ) (h : Runs.state step r w i = Runs.state step r w j) :
      v i = v j := by
    rw [← proj i,← proj j,h]
  obtain ⟨safe,D,fin,rich,stable⟩ := forecast
  obtain ⟨s,_,t,ht,_⟩ :=
    (sparseTour_negative step r w D (fun s a => a ∈ L s)
      fin rich safe stable (fun _ _ => False) 0).mp (fun _ h => h)
  refine ⟨s,t,ht.lt,eq t s ht.back,?_⟩
  intro i hi hit a ha
  obtain ⟨j,hj,hjt,he,hw⟩ := ht.cover i hi hit a ha
  exact ⟨j,hj,hjt,eq j i he,hw⟩

variable [DecidableEq A] [DecidableEq Q]

def sparseBound (d : A) (v : ℕ → Q) (w : ℕ → A)
    (L : ℕ → List A) : Part ℕ :=
  Nat.rfindOpt fun n =>
    cond (sparseTourCheck d v w (L n.unpair.1) n.unpair.1 n.unpair.2)
      (some n.unpair.2) none

theorem sparseBound_partrec [Primcodable X] [Primcodable A] [Primcodable Q]
    (d : A) {v : X → ℕ → Q} {w : X → ℕ → A} {L : X → ℕ → List A}
    (hv : Computable₂ v) (hw : Computable₂ w) (hL : Computable₂ L) :
    Partrec fun x => sparseBound d (v x) (w x) (L x) := by
  have hs : Computable fun p : X × ℕ => p.2.unpair.1 :=
    fst.comp (unpair.comp snd)
  have ht : Computable fun p : X × ℕ => p.2.unpair.2 :=
    snd.comp (unpair.comp snd)
  let test (x : X) (n : ℕ) :=
    sparseTourCheck d (v x) (w x) (L x n.unpair.1) n.unpair.1 n.unpair.2
  have hc : Computable₂ test := by
    apply Computable₂.mk
    exact sparseTourCheck_comp d
      (v := fun p : X × ℕ => v p.1) (w := fun p : X × ℕ => w p.1)
      (hv.comp (fst.comp fst) snd) (hw.comp (fst.comp fst) snd)
      (hL.comp fst hs) hs ht
  exact Partrec.rfindOpt
    (f := fun x n => cond (test x n) (some n.unpair.2) none)
    (Computable.cond hc (option_some.comp ht) (const none))

theorem sparseBound_spec (d : A) (δ : A → Q → Q) (q : Q)
    (w : ℕ → A) (L : ℕ → List A) (forecast : SparseForecast w L)
    (finite : Set.Finite (Set.range (Runs.state δ q w))) :
    ∃ b, b ∈ sparseBound d (Runs.state δ q w) w L ∧
      ∀ i, ∃ j < b, Runs.state δ q w j = Runs.state δ q w i ∧ w j = w i := by
  let v := Runs.state δ q w
  obtain ⟨s,t,cert⟩ := sparseFiniteTour δ q w L forecast finite
  have hc := (sparseTourCheck_iff d v w (L s) s t).mpr cert
  have dom : (sparseBound d v w L).Dom := by
    refine Nat.rfindOpt_dom.mpr ⟨Nat.pair s t,t,?_⟩
    simp [hc]
  obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp dom
  refine ⟨b,hb,?_⟩
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec hb
  change b ∈ cond (sparseTourCheck d v w (L n.unpair.1) n.unpair.1 n.unpair.2)
    (some n.unpair.2) none at hn
  cases he : sparseTourCheck d v w (L n.unpair.1) n.unpair.1 n.unpair.2 with
  | false => simp [he] at hn
  | true =>
    rw [he,cond_true,Option.mem_def] at hn
    rw [← Option.some.inj hn]
    have tour := (sparseTourCheck_iff d v w _ _ _).mp he
    intro i
    by_cases hi : i < n.unpair.1
    · exact ⟨i,hi.trans tour.lt,rfl,rfl⟩
    obtain ⟨j,_,hj,eq,hw⟩ :=
      tour.replay (forecast.1 _) i (Nat.le_of_not_gt hi)
    exact ⟨j,hj,eq,hw⟩

variable [Primcodable X] [Primcodable A] [Primcodable Q]

theorem sparseBound_uniform (d : A) (δ : X → A → Q → Q) (q : X → Q)
    {w : X → ℕ → A} {L : X → ℕ → List A}
    (hv : Computable₂ fun x => Runs.state (δ x) (q x) (w x))
    (hw : Computable₂ w) (hL : Computable₂ L)
    (forecast : ∀ x, SparseForecast (w x) (L x))
    (finite : ∀ x, Set.Finite (Set.range (Runs.state (δ x) (q x) (w x)))) :
    ∃ b : X → ℕ, Computable b ∧ ∀ x i, ∃ j < b x,
      Runs.state (δ x) (q x) (w x) j = Runs.state (δ x) (q x) (w x) i ∧
        w x j = w x i := by
  choose b hb cover using fun x =>
    sparseBound_spec d (δ x) (q x) (w x) (L x) (forecast x) (finite x)
  exact ⟨b,(sparseBound_partrec d hv hw hL).of_eq_tot hb,cover⟩

theorem sparseHit_computable (d : A) (δ : X → A → Q → Q) (q : X → Q)
    {w : X → ℕ → A} {L : X → ℕ → List A} {hit : X × A → Q → Bool}
    (hv : Computable₂ fun x => Runs.state (δ x) (q x) (w x))
    (hw : Computable₂ w) (hL : Computable₂ L) (hh : Computable₂ hit)
    (forecast : ∀ x, SparseForecast (w x) (L x))
    (finite : ∀ x, Set.Finite (Set.range (Runs.state (δ x) (q x) (w x)))) :
    ComputablePred fun x => ∃ i,
      hit (x,w x i) (Runs.state (δ x) (q x) (w x) i) = true := by
  obtain ⟨b,hb,cover⟩ := sparseBound_uniform d δ q hv hw hL forecast finite
  have hc : Computable₂ fun x i =>
      hit (x,w x i) (Runs.state (δ x) (q x) (w x) i) :=
    hh.comp (fst.pair hw) hv
  refine ComputablePred.computable_iff.mpr
    ⟨_,sparseAny_comp (const 0) hb hc,funext fun x => propext ?_⟩
  rw [sparseAny_iff]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj,eq,ha⟩ := cover x i
    exact ⟨j,Nat.zero_le _,hj,by rw [eq,ha]; exact hi⟩
  · rintro ⟨j,_,_,hj⟩
    exact ⟨j,hj⟩

end
end FixedQuery.Astra
