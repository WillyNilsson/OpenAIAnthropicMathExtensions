import Extensions.Astra0009

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {Q X Y : Type} [Primcodable Q] [Primcodable X] [Primcodable Y]

def ageDecode (q : Q) (n : ℕ) : Q :=
  (Encodable.decode n).getD q

theorem ageDecode_encode (q r : Q) :
    ageDecode q (Encodable.encode r) = r := by
  simp [ageDecode, Encodable.encodek]

theorem ageDecode_computable {q : X → Q} {n : X → ℕ}
    (hq : Computable q) (hn : Computable n) :
    Computable (fun x => ageDecode (q x) (n x)) :=
  (Primrec.decode.to_comp.comp hn).option_getD hq

theorem ageAdvance_encoded (d : ℕ → Q → Q) (q : Q)
    {s t : ℕ} (ht : s < t) (n : ℕ) :
    ageAdvance (fun i x => Encodable.encode (d i (ageDecode q x))) s t n =
      Encodable.encode (ageAdvance d s t (ageDecode q n)) := by
  change s+1 ≤ t at ht
  induction t, ht using Nat.le_induction with
  | base =>
    rw [ageAdvance_next _ le_rfl, ageAdvance_next d le_rfl]
    simp [ageAdvance_start]
  | succ t ht ih =>
    have hs : s ≤ t := by omega
    rw [ageAdvance_next _ hs, ageAdvance_next d hs]
    simp only [Function.comp_apply, ih, ageDecode_encode]

theorem AgeCapacity.recode {d : ℕ → Q → Q} {w : ℕ}
    (h : AgeCapacity d w) (q : Q) :
    AgeCapacity (fun i n => Encodable.encode (d i (ageDecode q n))) w := by
  intro s A
  obtain ⟨t,ht,C,hC,cover⟩ := h s (A.map (ageDecode q))
  refine ⟨t,ht,C.map Encodable.encode,by simpa using hC,?_⟩
  intro n hn
  rw [ageAdvance_encoded d q ht n]
  exact List.mem_map.mpr ⟨_,cover _ (List.mem_map.mpr ⟨n,hn,rfl⟩),rfl⟩

def AgeReader.recode (R : AgeReader Q) : AgeReader ℕ where
  init := Encodable.encode R.init
  step t a n := Encodable.encode (R.step t a (ageDecode R.init n))
  event t a j n := R.event t a j (ageDecode R.init n)
  count := R.count
  rule := R.rule
  width := R.width

theorem AgeReader.Bounded.recode {R : AgeReader Q} (h : R.Bounded) :
    R.recode.Bounded := by
  intro w hw
  exact (h w hw).recode R.init

theorem AgeReader.recode_state (R : AgeReader Q) (w : ℕ → List Bool) (t : ℕ) :
    R.recode.state w t = Encodable.encode (R.state w t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [AgeReader.state_next R.recode, AgeReader.state_next R, ih]
    simp only [AgeReader.recode, ageDecode_encode]

theorem AgeReader.recode_bits (R : AgeReader Q) (w : ℕ → List Bool) :
    R.recode.bits w = R.bits w := by
  unfold AgeReader.bits
  apply eventBits_tail (N := 0)
  intro j t _
  rw [AgeReader.recode_state]
  simp only [AgeReader.recode, ageDecode_encode]

theorem AgeReader.recode_iff (R : AgeReader Q) (w : ℕ → List Bool) :
    R.recode.Accepts w ↔ R.Accepts w := by
  change R.rule (R.recode.bits w) = true ↔ R.rule (R.bits w) = true
  rw [AgeReader.recode_bits]

structure AgeEffective (R : X → AgeReader Q) : Prop where
  init : Computable (fun x => (R x).init)
  step : Computable₂ (fun p : X × ℕ × List Bool => (R p.1).step p.2.1 p.2.2)
  event : Computable₂ (fun p : X × ℕ × List Bool × ℕ =>
    (R p.1).event p.2.1 p.2.2.1 p.2.2.2)
  count : Computable (fun x => (R x).count)
  rule : Computable₂ (fun x => (R x).rule)
  width : Computable (fun x => (R x).width)

variable {R : X → AgeReader Q}

theorem AgeEffective.stepAt (h : AgeEffective R) {x : Y → X}
    {t : Y → ℕ} {a : Y → List Bool} {q : Y → Q}
    (hx : Computable x) (ht : Computable t) (ha : Computable a) (hq : Computable q) :
    Computable (fun y => (R (x y)).step (t y) (a y) (q y)) :=
  h.step.comp (hx.pair (ht.pair ha)) hq

theorem AgeEffective.eventAt (h : AgeEffective R) {x : Y → X}
    {t j : Y → ℕ} {a : Y → List Bool} {q : Y → Q}
    (hx : Computable x) (ht : Computable t) (ha : Computable a)
    (hj : Computable j) (hq : Computable q) :
    Computable (fun y => (R (x y)).event (t y) (a y) (j y) (q y)) :=
  h.event.comp (hx.pair (ht.pair (ha.pair hj))) hq

theorem AgeEffective.recode (h : AgeEffective R) :
    AgeEffective (fun x => (R x).recode) := by
  refine ⟨Computable.encode.comp h.init,?_,?_,h.count,h.rule,h.width⟩
  · apply Computable₂.mk
    exact Computable.encode.comp (h.step.comp fst
      (ageDecode_computable (h.init.comp (fst.comp fst)) snd))
  · apply Computable₂.mk
    exact h.event.comp fst
      (ageDecode_computable (h.init.comp (fst.comp fst)) snd)

theorem AgeEffective.neg (h : AgeEffective R) :
    AgeEffective (fun x => (R x).neg) := by
  refine ⟨h.init,h.step,h.event,h.count,?_,h.width⟩
  apply Computable₂.mk
  exact Primrec.not.to_comp.comp h.rule

theorem AgeEffective.state (h : AgeEffective R) {w : X → ℕ → List Bool}
    (hw : Computable₂ w) :
    Computable₂ (fun x => (R x).state (w x)) := by
  let d (p : X × ℕ) := (R p.1).step p.2 (w p.1 p.2)
  have hd : Computable₂ d := by
    apply Computable₂.mk
    exact h.stepAt (fst.comp fst) (snd.comp fst)
      (hw.comp (fst.comp fst) (snd.comp fst)) snd
  apply Computable₂.mk
  exact Runs.run_family hd fst ((const 0).pair (h.init.comp fst)) snd

theorem AgeEffective.ttInf {S : ℕ → AgeReader Q} (h : AgeEffective S)
    {w : ℕ → ℕ → List Bool} (hw : Computable₂ w)
    {P : ℕ → Prop} (sem : ∀ z, P z ↔ (S z).Accepts (w z)) :
    Tarski.TTInf P := by
  let e (p : ℕ × ℕ) (t : ℕ) :=
    (S p.1).event t (w p.1 t) p.2 ((S p.1).state (w p.1) t)
  have he : Computable₂ e := by
    apply Computable₂.mk
    exact h.eventAt (fst.comp fst) snd (hw.comp (fst.comp fst) snd)
      (snd.comp fst) ((h.state hw).comp (fst.comp fst) snd)
  exact ttInf_of_events h.count he h.rule sem

end
end FixedQuery.Astra
