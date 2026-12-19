import Extensions.Astra0010

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {X Y Q P : Type} [Primcodable X] [Primcodable Y]
  [Primcodable Q] [Primcodable P]
  {R : X → AgeReader Q} {S : X → AgeReader P}

theorem AgeEffective.precomp (h : AgeEffective R) {f : Y → X}
    (hf : Computable f) : AgeEffective (fun y => R (f y)) := by
  refine ⟨h.init.comp hf,?_,?_,h.count.comp hf,?_,h.width.comp hf⟩
  · apply Computable₂.mk
    exact h.step.comp ((hf.comp (fst.comp fst)).pair (snd.comp fst)) snd
  · apply Computable₂.mk
    exact h.event.comp ((hf.comp (fst.comp fst)).pair (snd.comp fst)) snd
  · apply Computable₂.mk
    exact h.rule.comp (hf.comp fst) snd

theorem ageLe_computable {f g : X → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun x => decide (f x ≤ g x)) := by
  refine (Primrec.eq.decide.to_comp.comp
    (Primrec.nat_sub.to_comp.comp hf hg) (const 0)).of_eq fun x => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
    Nat.sub_eq_zero_iff_le]

theorem AgeEffective.conj (hr : AgeEffective R) (hs : AgeEffective S) :
    AgeEffective (fun x => (R x).conj (S x)) := by
  refine ⟨hr.init.pair hs.init,?_,?_,
    Primrec.nat_add.to_comp.comp hr.count hs.count,?_,
    Primrec.nat_mul.to_comp.comp hr.width hs.width⟩
  · apply Computable₂.mk
    exact (hr.step.comp fst (fst.comp snd)).pair
      (hs.step.comp fst (snd.comp snd))
  · apply Computable₂.mk
    have hx : Computable (fun p : (X × ℕ × List Bool × ℕ) × (Q × P) =>
        p.1.1) := fst.comp fst
    have ht : Computable (fun p : (X × ℕ × List Bool × ℕ) × (Q × P) =>
        p.1.2.1) := fst.comp (snd.comp fst)
    have ha : Computable (fun p : (X × ℕ × List Bool × ℕ) × (Q × P) =>
        p.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
    have hj : Computable (fun p : (X × ℕ × List Bool × ℕ) × (Q × P) =>
        p.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
    have hn := hr.count.comp hx
    exact (ageLe_computable hn hj).cond
      (hs.eventAt hx ht ha (Primrec.nat_sub.to_comp.comp hj hn) (snd.comp snd))
      (hr.eventAt hx ht ha hj (fst.comp snd))
  · apply Computable₂.mk
    exact Primrec.and.to_comp.comp
      (hr.rule.comp fst
        (ageSlice_computable (const 0) (hr.count.comp fst) snd))
      (hs.rule.comp fst
        (ageSlice_computable (hr.count.comp fst) (hs.count.comp fst) snd))

theorem AgeEffective.bitStep (h : AgeEffective R) (b : Bool)
    {x : Y → X} {t : Y → ℕ} {a : Y → List Bool}
    (hx : Computable x) (ht : Computable t) (ha : Computable a) :
    Computable₂ (fun y => (R (x y)).step (t y) (b :: a y)) := by
  apply Computable₂.mk
  exact h.stepAt (hx.comp fst) (ht.comp fst)
    (Primrec.list_cons.to_comp.comp (const b) (ha.comp fst)) snd

variable [DecidableEq Q]

theorem AgeEffective.projectEvent (h : AgeEffective R)
    {x : Y → X} {t j : Y → ℕ} {a : Y → List Bool} {p : Y → Q × List Q}
    (hx : Computable x) (ht : Computable t) (ha : Computable a)
    (hj : Computable j) (hp : Computable p) :
    Computable (fun y => (R (x y)).project.event (t y) (a y) (j y) (p y)) := by
  let d (y : Y) := (R (x y)).step (t y) (false :: a y)
  let m (y : Y) := (R (x y)).step (t y) (true :: a y)
  let e (r : Y × ℕ) := (R (x r.1)).event (t r.1) (false :: a r.1) r.2
  have hd : Computable₂ d := h.bitStep false hx ht ha
  have hm : Computable₂ m := h.bitStep true hx ht ha
  have he : Computable₂ e := by
    apply Computable₂.mk
    exact h.eventAt (hx.comp (fst.comp fst)) (ht.comp (fst.comp fst))
      (Primrec.list_cons.to_comp.comp (const false) (ha.comp (fst.comp fst)))
      (snd.comp fst) snd
  have hn : Computable (fun y => ageLift (d y) (m y) (p y)) :=
    (ageLift_computable hd hm).comp Computable.id hp
  exact ageChannel_computable (d := d) (e := e) hd
    (snd.comp hp) (snd.comp hn) he hj

theorem AgeEffective.project (h : AgeEffective R) :
    AgeEffective (fun x => (R x).project) := by
  refine ⟨h.init.pair (const []),?_,?_,
    ageCount_computable h.width h.count,?_,ageLiftBound_computable.comp h.width⟩
  · let x (p : X × ℕ × List Bool) := p.1
    let t (p : X × ℕ × List Bool) := p.2.1
    let a (p : X × ℕ × List Bool) := p.2.2
    have hx : Computable x := fst
    have ht : Computable t := fst.comp snd
    have ha : Computable a := snd.comp snd
    exact ageLift_computable (h.bitStep false hx ht ha) (h.bitStep true hx ht ha)
  · apply Computable₂.mk
    exact h.projectEvent (fst.comp fst) (fst.comp (snd.comp fst))
      (fst.comp (snd.comp (snd.comp fst))) (snd.comp (snd.comp (snd.comp fst))) snd
  · apply Computable₂.mk
    exact ageRule_computable (h.width.comp fst) (h.count.comp fst)
      (rule := fun p : X × List Bool => (R p.1).rule)
      (h.rule.comp (fst.comp fst) snd) snd

def AgeReader.meet (A D : AgeReader ℕ) : AgeReader ℕ :=
  (A.conj D).recode

def AgeReader.bindMark (A : AgeReader ℕ) : AgeReader ℕ :=
  A.project.recode

theorem AgeEffective.meet {A D : X → AgeReader ℕ}
    (ha : AgeEffective A) (hd : AgeEffective D) :
    AgeEffective (fun x => (A x).meet (D x)) :=
  (ha.conj hd).recode

theorem AgeEffective.bindMark {A : X → AgeReader ℕ} (ha : AgeEffective A) :
    AgeEffective (fun x => (A x).bindMark) :=
  ha.project.recode

theorem AgeReader.Bounded.meet {A D : AgeReader ℕ}
    (ha : A.Bounded) (hd : D.Bounded) : (A.meet D).Bounded :=
  (ha.conj hd).recode

theorem AgeReader.Bounded.bindMark {A : AgeReader ℕ}
    (ha : A.Bounded) : A.bindMark.Bounded :=
  ha.project.recode

theorem AgeReader.meet_iff (A D : AgeReader ℕ) (w : ℕ → List Bool) :
    (A.meet D).Accepts w ↔ A.Accepts w ∧ D.Accepts w :=
  ((A.conj D).recode_iff w).trans (A.conj_iff D w)

theorem AgeReader.bindMark_iff {A : AgeReader ℕ} (ha : A.Bounded)
    (xs : List ℕ) :
    A.bindMark.Accepts (ageMarks xs) ↔ ∃ k, A.Accepts (ageMarks (k :: xs)) :=
  (A.project.recode_iff (ageMarks xs)).trans (AgeReader.project_marks ha xs)

end
end FixedQuery.Astra
