import Extensions.Astra0094

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {X : Type} [Primcodable X]

def echoEvery (l : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool) : Bool :=
  decide ((echoExpand l (fun p => cond (f p) ([] : List ℕ) [0])).length = 0)

theorem echoEvery_computable {l : X → List (ℕ × ℕ)} {f : X → ℕ × ℕ → Bool}
    (hl : Computable l) (hf : Computable₂ f) :
    Computable (fun x => echoEvery (l x) (f x)) := by
  refine Primrec.eq.decide.to_comp.comp (list_length.comp
    (echoExpand_computable hl ?_)) (const 0)
  apply Computable₂.mk
  exact Computable.cond hf (const []) (const [0])

theorem echoEvery_spec (l : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool) :
    echoEvery l f = true ↔ ∀ p ∈ l, f p = true := by
  rw [echoEvery,decide_eq_true_iff,List.length_eq_zero_iff]
  constructor
  · intro empty p hp
    cases e : f p with
    | true => rfl
    | false =>
      have mem : 0 ∈ echoExpand l (fun q => cond (f q) ([] : List ℕ) [0]) :=
        echoExpand_mem.mpr ⟨p,hp,by simp [e]⟩
      rw [empty] at mem
      simp at mem
  · intro ok
    by_contra ne
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨p,hp,h⟩ := echoExpand_mem.mp hx
    simp [ok p hp] at h

def echoSafeBit (a B : ℕ) (p q : ℕ × ℕ) : Bool :=
  let x := p.1+q.1
  let y := p.2+q.2
  let m := (x-y)+(y-x)
  decide (m*(B+1-(a+1)*m) = 0)

theorem echoSafeBit_computable {a B : X → ℕ} {p q : X → ℕ × ℕ}
    (ha : Computable a) (hb : Computable B) (hp : Computable p)
    (hq : Computable q) :
    Computable (fun x => echoSafeBit (a x) (B x) (p x) (q x)) := by
  have hx := Primrec.nat_add.to_comp.comp (fst.comp hp) (fst.comp hq)
  have hy := Primrec.nat_add.to_comp.comp (snd.comp hp) (snd.comp hq)
  have hm := Primrec.nat_add.to_comp.comp (Primrec.nat_sub.to_comp.comp hx hy)
    (Primrec.nat_sub.to_comp.comp hy hx)
  exact Primrec.eq.decide.to_comp.comp (Primrec.nat_mul.to_comp.comp hm
    (Primrec.nat_sub.to_comp.comp (Primrec.succ.to_comp.comp hb)
      (Primrec.nat_mul.to_comp.comp (Primrec.succ.to_comp.comp ha) hm))) (const 0)

theorem echoSafeBit_spec (a K t : ℕ) (p q : ℕ × ℕ) :
    echoSafeBit a (echoBar a K t) p q = true ↔
      EchoSafe a K t (ageDiff p + ageDiff q) := by
  have e : (p.1+q.1-(p.2+q.2))+(p.2+q.2-(p.1+q.1)) =
      (ageDiff p + ageDiff q).natAbs := by
    unfold ageDiff
    omega
  simp only [echoSafeBit,decide_eq_true_iff,e,Nat.mul_eq_zero,EchoSafe]
  omega

def echoWindowBit (a b H k K R t : ℕ) : Bool :=
  let lo := a^(t+R)
  let Y := (H+1)^k*a^(2*t)
  echoEvery (echoSumList (echoWindowList a lo H Y) k) fun p =>
    echoEvery (echoSumList (echoWindowList b lo H Y) k) fun q =>
      echoSafeBit a (echoBar a K t) p q

theorem echoBar_computable {a K t : X → ℕ}
    (ha : Computable a) (hk : Computable K) (ht : Computable t) :
    Computable (fun x => echoBar (a x) (K x) (t x)) :=
  Primrec.nat_mul.to_comp.comp
    (Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp
      (Primrec.succ.to_comp.comp ha) hk))
    (echoWindowPow_computable.comp ha ht)

theorem echoWindowBit_computable {a b H k K R t : X → ℕ}
    (ha : Computable a) (hb : Computable b) (hh : Computable H)
    (hk : Computable k) (hc : Computable K) (hr : Computable R)
    (ht : Computable t) :
    Computable (fun x => echoWindowBit (a x) (b x) (H x) (k x) (K x) (R x) (t x)) := by
  have lo := echoWindowPow_computable.comp ha (Primrec.nat_add.to_comp.comp ht hr)
  have cap := Primrec.nat_mul.to_comp.comp
    (echoWindowPow_computable.comp (Primrec.succ.to_comp.comp hh) hk)
    (echoWindowPow_computable.comp ha (Primrec.nat_mul.to_comp.comp (const 2) ht))
  have sumsA := echoSumList_computable.comp (echoWindowList_computable ha lo hh cap) hk
  have sumsB := echoSumList_computable.comp (echoWindowList_computable hb lo hh cap) hk
  refine echoEvery_computable sumsA ?_
  apply Computable₂.mk
  refine echoEvery_computable (sumsB.comp fst) ?_
  apply Computable₂.mk
  exact echoSafeBit_computable (ha.comp (fst.comp fst))
    ((echoBar_computable ha hc ht).comp (fst.comp fst)) (snd.comp fst) snd

theorem echoWindowBit_spec {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (H k K R t : ℕ) :
    echoWindowBit a b H k K R t = true ↔ EchoWindowCut a b H k K R t := by
  simp only [echoWindowBit,echoEvery_spec,echoSafeBit_spec]
  constructor
  · intro ok u v high
    obtain ⟨p,hp,rfl⟩ := (echoWindowSums_spec ha _ _ _ _ u).mpr high.1
    obtain ⟨q,hq,rfl⟩ := (echoWindowSums_spec hb _ _ _ _ v).mpr high.2
    exact ok p hp q hq
  · intro good p hp q hq
    exact good _ _ ⟨(echoWindowSums_spec ha _ _ _ _ _).mp ⟨p,hp,rfl⟩,
      (echoWindowSums_spec hb _ _ _ _ _).mp ⟨q,hq,rfl⟩⟩

theorem echoShrinkAt_computable {C H k B : X → ℕ}
    (hc : Computable C) (hh : Computable H) (hk : Computable k) (hb : Computable B) :
    Computable (fun x => echoShrinkAt (C x) (H x) (k x) (B x)) := by
  have width := Primrec.nat_mul.to_comp.comp (Primrec.succ.to_comp.comp hc)
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (const 4) (Primrec.succ.to_comp.comp hh)) (const 2))
  have base := Primrec.nat_mul.to_comp.comp width (Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (const 2) hk) (const 3))
  exact echoWindowPow_computable.comp (const 2) (Primrec.nat_mul.to_comp.comp
    (Primrec.succ.to_comp.comp hk) (Primrec.nat_mul.to_comp.comp (const 2)
      (Primrec.nat_add.to_comp.comp (echoWindowPow_computable.comp base hk) hb)))

theorem echoRadius_computable {a b C H k K : X → ℕ}
    (ha : Computable a) (hb : Computable b) (hc : Computable C)
    (hh : Computable H) (hk : Computable k) (ht : Computable K) :
    Computable (fun x => echoRadius (a x) (b x) (C x) (H x) (k x) (K x)) := by
  have boundC := Primrec.succ.to_comp.comp hc
  have boundAB := Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (const 2) ha) hb)
  have m : Computable (fun x => max (C x+1) (2*a x*b x+1)) := by
    refine (Primrec.nat_add.to_comp.comp boundC
      (Primrec.nat_sub.to_comp.comp boundAB boundC)).of_eq fun x => ?_
    omega
  have slots := Primrec.nat_add.to_comp.comp hk hk
  exact Primrec.nat_add.to_comp.comp (echoShrinkAt_computable m hh slots
    (echoBar_computable ha ht (const 0))) slots

theorem echoPowerBit_spec {a b C : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n)
    (near : EchoNearBound a b C) (H k K R : ℕ)
    (hr : echoRadius a b C H k K ≤ R) :
    (∀ t, echoWindowBit a b H k K R t = true ↔ EchoPowerCut a b H k K R t) ∧
    ∀ t ≤ R, echoWindowBit a b H k K R t = true := by
  obtain ⟨seed,search⟩ := (echoRadius_spec ha hb ind near H k K).2.2.2 R hr
  have ok (t : ℕ) := (echoWindowBit_spec ha hb H k K R t).trans (search t).symm
  exact ⟨ok,fun t ht => (ok t).mpr (seed t ht)⟩

end
end FixedQuery.Astra
