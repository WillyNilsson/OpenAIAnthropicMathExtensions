import Extensions.Astra0073

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {A Q X : Type}

def sparseAllN (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => b && f i) n

theorem sparseAllN_iff (n : ℕ) (f : ℕ → Bool) :
    sparseAllN n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [sparseAllN]
  | succ n ih =>
    change (sparseAllN n f && f n) = true ↔ _
    rw [Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,e⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h i hi
      · exact e
    · exact fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩

theorem sparseAllN_comp [Primcodable X] {n : X → ℕ} {f : X → ℕ → Bool}
    (hn : Computable n) (hf : Computable₂ f) :
    Computable fun x => sparseAllN (n x) (f x) := by
  let step (x : X) (p : ℕ × Bool) := p.2 && f x p.1
  have hs : Computable₂ step :=
    Primrec.and.to_comp.comp (snd.comp snd) (hf.comp fst (fst.comp snd))
  exact Computable.nat_rec hn (const true) hs

def sparseOver (d : A) (l : List A) (f : A → Bool) : Bool :=
  sparseAllN l.length fun i => f (l.getD i d)

theorem sparseOver_iff (d : A) (l : List A) (f : A → Bool) :
    sparseOver d l f = true ↔ ∀ a ∈ l, f a = true := by
  rw [sparseOver,sparseAllN_iff]
  constructor
  · intro h a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
    simpa [List.getD_eq_getElem?_getD,hi] using h i hi
  · intro h i hi
    simpa [List.getD_eq_getElem?_getD,hi] using h l[i] (List.getElem_mem hi)

theorem sparseOver_comp [Primcodable X] [Primcodable A] (d : A)
    {l : X → List A} {f : X → A → Bool}
    (hl : Computable l) (hf : Computable₂ f) :
    Computable fun x => sparseOver d (l x) (f x) :=
  sparseAllN_comp (list_length.comp hl)
    (hf.comp fst ((Primrec.list_getD d).to_comp.comp (hl.comp fst) snd))

def sparseInterval (s t : ℕ) (f : ℕ → Bool) : Bool :=
  sparseAllN t fun i => cond (decide (s ≤ i)) (f i) true

theorem sparseInterval_iff (s t : ℕ) (f : ℕ → Bool) :
    sparseInterval s t f = true ↔ ∀ i, s ≤ i → i < t → f i = true := by
  rw [sparseInterval,sparseAllN_iff]
  constructor
  · intro h i hi ht
    simpa [hi] using h i ht
  · intro h i hi
    by_cases hs : s ≤ i
    · simp [hs,h i hs hi]
    · simp [hs]

theorem sparseInterval_comp [Primcodable X] {s t : X → ℕ}
    {f : X → ℕ → Bool} (hs : Computable s) (ht : Computable t)
    (hf : Computable₂ f) :
    Computable fun x => sparseInterval (s x) (t x) (f x) :=
  sparseAllN_comp ht (Computable.cond
    (Primrec.nat_le.decide.to_comp.comp (hs.comp fst) snd) hf (const true))

def sparseAny (s t : ℕ) (f : ℕ → Bool) : Bool :=
  !(sparseInterval s t fun i => !(f i))

theorem sparseAny_iff (s t : ℕ) (f : ℕ → Bool) :
    sparseAny s t f = true ↔ ∃ i, s ≤ i ∧ i < t ∧ f i = true := by
  simp only [sparseAny,Bool.not_eq_true',← Bool.not_eq_true,sparseInterval_iff]
  constructor
  · intro h
    by_contra hn
    exact h (fun i hi ht he => hn ⟨i,hi,ht,he⟩)
  · rintro ⟨i,hi,ht,he⟩ h
    exact h i hi ht he

theorem sparseAny_comp [Primcodable X] {s t : X → ℕ}
    {f : X → ℕ → Bool} (hs : Computable s) (ht : Computable t)
    (hf : Computable₂ f) :
    Computable fun x => sparseAny (s x) (t x) (f x) :=
  Primrec.not.to_comp.comp
    (sparseInterval_comp hs ht (Primrec.not.to_comp.comp hf))

variable [DecidableEq Q] [DecidableEq A]

def sparseTourCheck (d : A) (v : ℕ → Q) (w : ℕ → A)
    (l : List A) (s t : ℕ) : Bool :=
  decide (s < t) && (decide (v t = v s) &&
    sparseInterval s t fun i =>
      sparseOver d l fun a =>
        sparseAny s t fun j => decide (v j = v i) && decide (w j = a))

theorem sparseTourCheck_iff (d : A) (v : ℕ → Q) (w : ℕ → A)
    (l : List A) (s t : ℕ) :
    sparseTourCheck d v w l s t = true ↔
      SparseTour v w (fun a => a ∈ l) s t := by
  simp only [sparseTourCheck,Bool.and_eq_true,decide_eq_true_iff,
    sparseInterval_iff,sparseOver_iff,sparseAny_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.lt,h.back,h.cover⟩⟩

theorem sparseTourCheck_comp [Primcodable X] [Primcodable Q] [Primcodable A]
    (d : A) {v : X → ℕ → Q} {w : X → ℕ → A}
    {l : X → List A} {s t : X → ℕ}
    (hv : Computable₂ v) (hw : Computable₂ w) (hl : Computable l)
    (hs : Computable s) (ht : Computable t) :
    Computable fun x => sparseTourCheck d (v x) (w x) (l x) (s x) (t x) := by
  unfold sparseTourCheck
  refine Primrec.and.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp hs ht)
    (Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp (hv.comp Computable.id ht)
        (hv.comp Computable.id hs)) ?_)
  refine sparseInterval_comp hs ht ?_
  apply Computable₂.mk
  refine sparseOver_comp d (hl.comp fst) ?_
  apply Computable₂.mk
  refine sparseAny_comp ((hs.comp fst).comp fst) ((ht.comp fst).comp fst) ?_
  apply Computable₂.mk
  have hx : Computable (fun p : ((X × ℕ) × A) × ℕ => p.1.1.1) :=
    fst.comp (fst.comp fst)
  exact Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp (hv.comp hx snd)
      (hv.comp hx (snd.comp (fst.comp fst))))
    (Primrec.eq.decide.to_comp.comp (hw.comp hx snd) (snd.comp fst))

def sparseTableStep (M : List (List ℕ)) (a r : ℕ) : ℕ :=
  (M.getD a []).getD r 0

theorem sparseTableTour_comp [Primcodable X]
    {M : X → List (List ℕ)} {q s t : X → ℕ}
    {w : X → ℕ → ℕ} {l : X → List ℕ}
    (hM : Computable M) (hq : Computable q) (hw : Computable₂ w)
    (hl : Computable l) (hs : Computable s) (ht : Computable t) :
    Computable fun x => sparseTourCheck 0
      (Runs.state (sparseTableStep (M x)) (q x) (w x)) (w x)
      (l x) (s x) (t x) := by
  let trans (p : X × ℕ) := sparseTableStep (M p.1) p.2
  have hd : Computable₂ trans :=
    (Primrec.list_getD 0).to_comp.comp
      ((Primrec.list_getD ([] : List ℕ)).to_comp.comp
        (hM.comp (fst.comp fst)) (snd.comp fst)) snd
  exact sparseTourCheck_comp 0 (Runs.uniform_state_computable hw hq hd)
    hw hl hs ht

end
end FixedQuery.Astra
