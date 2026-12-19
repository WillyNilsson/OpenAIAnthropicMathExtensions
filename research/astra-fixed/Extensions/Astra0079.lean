import Extensions.Astra0078

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem echoTabulate_comp {X Y : Type} [Primcodable X] [Primcodable Y]
    {n : X → ℕ} {f : X → ℕ → Y}
    (hn : Computable n) (hf : Computable₂ f) :
    Computable fun x => (List.range (n x)).map (f x) := by
  let step (x : X) (p : ℕ × List Y) := p.2 ++ [f x p.1]
  have hs : Computable₂ step :=
    Primrec.list_append.to_comp.comp (snd.comp snd)
      (Primrec.list_cons.to_comp.comp (hf.comp fst (fst.comp snd)) (const []))
  refine (Computable.nat_rec hn (const []) hs).of_eq fun x => ?_
  have loop (k : ℕ) :
      Nat.rec (motive := fun _ => List Y) []
        (fun i a => step x (i,a)) k = (List.range k).map (f x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (Nat.rec (motive := fun _ => List Y) []
        (fun i a => step x (i,a)) k) ++ [f x k] = _
      rw [ih,List.range_succ,List.map_append]
      rfl
  exact loop (n x)

def echoPanel (r c : ℕ) (f : ℕ → ℕ → ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) []
    (fun i a => a ++ (List.range c).map (f i)) r

theorem echoPanel_succ (r c : ℕ) (f : ℕ → ℕ → ℕ) :
    echoPanel (r+1) c f = echoPanel r c f ++ (List.range c).map (f r) := rfl

theorem echoPanel_length (r c : ℕ) (f : ℕ → ℕ → ℕ) :
    (echoPanel r c f).length = r*c := by
  induction r with
  | zero => simp [echoPanel]
  | succ r ih => simp [echoPanel_succ,ih,Nat.succ_mul]

theorem echoPanel_at (r c : ℕ) (f : ℕ → ℕ → ℕ) (bit : ℕ → Bool)
    (i j : ℕ) (hi : i < r) (hj : j < c) :
    ((echoPanel r c f).map bit).getD (i*c+j) false = bit (f i j) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [echoPanel_succ,List.map_append,List.getD_eq_getElem?_getD]
    have len : ((echoPanel r c f).map bit).length = r*c := by
      rw [List.length_map,echoPanel_length]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | he
    · have hl : i*c+j < ((echoPanel r c f).map bit).length := by
        rw [len]
        calc
          _ < i*c+c := by omega
          _ = (i+1)*c := (Nat.succ_mul i c).symm
          _ ≤ r*c := Nat.mul_le_mul_right c hi
      rw [List.getElem?_append_left hl]
      simpa only [List.getD_eq_getElem?_getD] using ih hi
    · subst i
      have hr : ((echoPanel r c f).map bit).length ≤ r*c+j := by omega
      rw [List.getElem?_append_right hr,len,Nat.add_sub_cancel_left]
      have hc : j < (((List.range c).map (f r)).map bit).length := by
        simpa using hj
      rw [List.getElem?_eq_getElem hc]
      simp

theorem echoPanel_comp {X : Type} [Primcodable X] {r c : X → ℕ}
    {f : X × ℕ → ℕ → ℕ} (hr : Computable r) (hc : Computable c)
    (hf : Computable₂ f) :
    Computable fun x => echoPanel (r x) (c x) (fun i => f (x,i)) := by
  let step (x : X) (p : ℕ × List ℕ) :=
    p.2 ++ (List.range (c x)).map (f (x,p.1))
  have hs : Computable₂ step := by
    apply Computable₂.mk
    refine Primrec.list_append.to_comp.comp (snd.comp snd)
      (echoTabulate_comp (hc.comp fst) ?_)
    apply Computable₂.mk
    exact hf.comp ((fst.comp fst).pair (fst.comp (snd.comp fst))) snd
  exact Computable.nat_rec hr (const []) hs

theorem echoHaltTest (M : OracleNumbering)
    {test : (ℕ × ℕ) × ℕ → ℕ → Bool} (ht : Computable₂ test) :
    ∃ f : ℕ × ℕ → ℕ → ℕ, Computable₂ f ∧
      ∀ x i j, M.K (f (x,i) j) ↔ ∃ t, test ((x,i),j) t = true := by
  let unpack (p : ℕ) := (p.unpair.1.unpair,p.unpair.2)
  have hu : Computable unpack :=
    (unpair.comp (fst.comp unpair)).pair (snd.comp unpair)
  let run (p : ℕ) := Nat.rfindOpt fun t =>
    cond (test (unpack p) t) (some (0 : ℕ)) none
  have hr : Partrec run :=
    Partrec.rfindOpt
      (f := fun p t => cond (test (unpack p) t) (some (0 : ℕ)) none)
      (Computable.cond (ht.comp (hu.comp fst) snd) (const (some 0)) (const none))
  obtain ⟨g,hg,he⟩ := M.hardwire (fun _ => False)
    (Partrec.nat_iff.mp hr).recursiveIn
  refine ⟨fun p j => g (Nat.pair (Nat.pair p.1 p.2) j),?_,?_⟩
  · apply Computable₂.mk
    exact hg.comp (Primrec₂.natPair.to_comp.comp
      (Primrec₂.natPair.to_comp.comp (fst.comp fst) (snd.comp fst)) snd)
  · intro x i j
    let k := g (Nat.pair (Nat.pair x i) j)
    change (M.run (fun _ => False) k k).Dom ↔ _
    unfold k
    rw [he]
    simp only [run,Nat.rfindOpt_dom,unpack,Nat.unpair_pair]
    constructor
    · rintro ⟨t,y,hy⟩
      refine ⟨t,?_⟩
      cases h : test ((x,i),j) t with
      | false => simp [h] at hy
      | true => rfl
    · rintro ⟨t,h⟩
      exact ⟨t,0,by simp [h]⟩

def echoPick (r n : ℕ) (a : List Bool) : List Bool :=
  (List.range n).map fun j => sparseAllN r fun i =>
    cond (a.getD (i*(n+1)+n) false) (a.getD (i*(n+1)+j) false) true

theorem echoPick_comp {r n : ℕ → ℕ} (hr : Computable r) (hn : Computable n) :
    Computable₂ fun x => echoPick (r x) (n x) := by
  apply Computable₂.mk
  unfold echoPick
  refine echoTabulate_comp (hn.comp fst) ?_
  apply Computable₂.mk
  refine sparseAllN_comp (hr.comp (fst.comp fst)) ?_
  apply Computable₂.mk
  have hc : Computable fun p : ((ℕ × List Bool) × ℕ) × ℕ => n p.1.1.1 :=
    hn.comp (fst.comp (fst.comp fst))
  have hoff := Primrec.nat_mul.to_comp.comp snd (Primrec.succ.to_comp.comp hc)
  have ha : Computable fun p : ((ℕ × List Bool) × ℕ) × ℕ => p.1.1.2 :=
    snd.comp (fst.comp fst)
  exact Computable.cond
    ((Primrec.list_getD false).to_comp.comp ha (Primrec.nat_add.to_comp.comp hoff hc))
    ((Primrec.list_getD false).to_comp.comp ha
      (Primrec.nat_add.to_comp.comp hoff (snd.comp fst))) (const true)

theorem echoPeakProfile (M : OracleNumbering) {b n : ℕ → ℕ}
    {score : ℕ → ℕ → ℕ} {hit : ℕ × ℕ → ℕ → Bool}
    {accept : ℕ → List Bool → Bool} {P : ℕ → ℕ → Prop}
    (hb : Computable b) (hn : Computable n) (hs : Computable₂ score)
    (hh : Computable₂ hit) (ha : Computable₂ accept)
    (peak : ∀ x, ∃ m ≤ b x, (∃ t, score x t = m) ∧
      (∀ t, score x t ≤ m) ∧ ∀ j < n x,
        P x j ↔ ∃ t, m ≤ score x t ∧ hit (x,j) t = true) :
    TTProfile (fun e => decide (M.K e))
      (fun x => accept x ((List.range (n x)).map fun j => decide (P x j)) = true)
      (fun x => (b x+1)*(n x+1)) := by
  let test (p : (ℕ × ℕ) × ℕ) (t : ℕ) :=
    decide (p.1.2 ≤ score p.1.1 t) &&
      (decide (p.2 = n p.1.1) || hit (p.1.1,p.2) t)
  have ht : Computable₂ test := by
    apply Computable₂.mk
    have hx : Computable fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1 :=
      fst.comp (fst.comp fst)
    exact Primrec.and.to_comp.comp
      (Primrec.nat_le.decide.to_comp.comp (snd.comp (fst.comp fst)) (hs.comp hx snd))
      (Primrec.or.to_comp.comp
        (Primrec.eq.decide.to_comp.comp (snd.comp fst) (hn.comp hx))
        (hh.comp (hx.pair (snd.comp fst)) snd))
  obtain ⟨f,hf,ok⟩ := echoHaltTest M ht
  let q (x : ℕ) := echoPanel (b x+1) (n x+1) (fun i => f (x,i))
  have hr := Primrec.succ.to_comp.comp hb
  refine ⟨q,echoPanel_comp hr (Primrec.succ.to_comp.comp hn) hf,
    fun x => echoPanel_length _ _ _,fun x a => accept x (echoPick (b x+1) (n x) a),
    ha.comp fst (echoPick_comp hr hn),?_⟩
  intro x
  let a := (q x).map fun e => decide (M.K e)
  have cell (i j : ℕ) (hi : i < b x+1) (hj : j < n x+1) :
      a.getD (i*(n x+1)+j) false = true ↔
        ∃ t, i ≤ score x t ∧ (j = n x ∨ hit (x,j) t = true) := by
    unfold a q
    rw [echoPanel_at _ _ _ _ _ _ hi hj,decide_eq_true_iff,ok]
    simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_iff]
  obtain ⟨m,hm,⟨u,hu⟩,top,spec⟩ := peak x
  have eq : echoPick (b x+1) (n x) a =
      (List.range (n x)).map fun j => decide (P x j) := by
    unfold echoPick
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [Bool.eq_iff_iff,sparseAllN_iff,decide_eq_true_iff,spec j hj']
    constructor
    · intro h
      have flag := (cell m (n x) (by omega) (by omega)).mpr
        ⟨u,hu.ge,Or.inl rfl⟩
      have h' := h m (by omega)
      rw [flag,cond_true] at h'
      obtain ⟨t,ht',yes⟩ := (cell m j (by omega) (by omega)).mp h'
      exact ⟨t,ht',yes.resolve_left (Nat.ne_of_lt hj')⟩
    · rintro ⟨t,ht',yes⟩ i hi
      cases e : a.getD (i*(n x+1)+n x) false with
      | false => rfl
      | true =>
        obtain ⟨v,hv,_⟩ := (cell i (n x) hi (by omega)).mp e
        exact (cell i j hi (by omega)).mpr
          ⟨t,(hv.trans (top v)).trans ht',Or.inr yes⟩
  change _ ↔ accept x (echoPick (b x+1) (n x) a) = true
  rw [eq]

end
end FixedQuery.Astra
