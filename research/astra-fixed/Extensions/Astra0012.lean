import Extensions.Astra0011

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Nat.Partrec (Code)

variable {X : Type} [Primcodable X]

def ageMeta (A : AgeReader ℕ) : ℕ × ℕ × ℕ :=
  (A.init,A.count,A.width)

def ageInput (t : ℕ) (a : List Bool) (j q : ℕ) (b : List Bool) : ℕ :=
  Encodable.encode (t,a,j,q,b)

def ageReply (A : AgeReader ℕ) (n : ℕ) : ℕ :=
  let u := ageDecode (0,([] : List Bool),0,0,([] : List Bool)) n
  Encodable.encode (A.step u.1 u.2.1 u.2.2.2.1,
    A.event u.1 u.2.1 u.2.2.1 u.2.2.2.1,A.rule u.2.2.2.2)

def agePacket (f : ℕ → ℕ) (t : ℕ) (a : List Bool) (j q : ℕ)
    (b : List Bool) : ℕ × Bool × Bool :=
  ageDecode (0,false,false) (f (ageInput t a j q b))

def ageView (m : ℕ × ℕ × ℕ) (f : ℕ → ℕ) : AgeReader ℕ where
  init := m.1
  step t a q := (agePacket f t a 0 q []).1
  event t a j q := (agePacket f t a j q []).2.1
  count := m.2.1
  rule b := (agePacket f 0 [] 0 0 b).2.2
  width := m.2.2

theorem agePacket_reply (A : AgeReader ℕ) (t : ℕ) (a : List Bool)
    (j q : ℕ) (b : List Bool) :
    agePacket (ageReply A) t a j q b =
      (A.step t a q,A.event t a j q,A.rule b) := by
  simp only [agePacket,ageReply,ageInput,ageDecode_encode]

theorem ageView_reply (A : AgeReader ℕ) :
    ageView (ageMeta A) (ageReply A) = A := by
  cases A
  simp only [ageView,ageMeta,agePacket_reply]

theorem AgeEffective.meta {R : X → AgeReader ℕ} (h : AgeEffective R) :
    Computable (fun x => ageMeta (R x)) :=
  h.init.pair (h.count.pair h.width)

theorem AgeEffective.reply {R : X → AgeReader ℕ} (h : AgeEffective R) :
    Computable₂ (fun x => ageReply (R x)) := by
  apply Computable₂.mk
  have hu : Computable (fun p : X × ℕ =>
      ageDecode (0,([] : List Bool),0,0,([] : List Bool)) p.2) :=
    ageDecode_computable (const _) snd
  have ht := fst.comp hu
  have ha := fst.comp (snd.comp hu)
  have hj := fst.comp (snd.comp (snd.comp hu))
  have hq := fst.comp (snd.comp (snd.comp (snd.comp hu)))
  have hb := snd.comp (snd.comp (snd.comp (snd.comp hu)))
  exact Computable.encode.comp ((h.stepAt fst ht ha hq).pair
    ((h.eventAt fst ht ha hj hq).pair (h.rule.comp fst hb)))

theorem agePacket_computable {Y : Type} [Primcodable Y]
    {f : X → ℕ → ℕ} (hf : Computable₂ f)
    {x : Y → X} {t j q : Y → ℕ} {a b : Y → List Bool}
    (hx : Computable x) (ht : Computable t) (ha : Computable a)
    (hj : Computable j) (hq : Computable q) (hb : Computable b) :
    Computable (fun y => agePacket (f (x y)) (t y) (a y) (j y) (q y) (b y)) :=
  ageDecode_computable (const (0,false,false))
    (hf.comp hx (Computable.encode.comp
      (ht.pair (ha.pair (hj.pair (hq.pair hb))))))

theorem ageView_effective {m : X → ℕ × ℕ × ℕ} {f : X → ℕ → ℕ}
    (hm : Computable m) (hf : Computable₂ f) :
    AgeEffective (fun x => ageView (m x) (f x)) := by
  refine ⟨fst.comp hm,?_,?_,fst.comp (snd.comp hm),?_,snd.comp (snd.comp hm)⟩
  · apply Computable₂.mk
    exact fst.comp (agePacket_computable hf (fst.comp fst)
      (fst.comp (snd.comp fst)) (snd.comp (snd.comp fst))
      (const 0) snd (const []))
  · apply Computable₂.mk
    exact fst.comp (snd.comp (agePacket_computable hf (fst.comp fst)
      (fst.comp (snd.comp fst)) (fst.comp (snd.comp (snd.comp fst)))
      (snd.comp (snd.comp (snd.comp fst))) snd (const [])))
  · apply Computable₂.mk
    exact snd.comp (snd.comp (agePacket_computable hf fst
      (const 0) (const []) (const 0) (const 0) snd))

def AgePresents (p : (ℕ × ℕ × ℕ) × Code) (A : AgeReader ℕ) : Prop :=
  p.1 = ageMeta A ∧ ∀ n, ∃ k, ageReply A n ∈ Code.evaln k p.2 n

theorem ageEffective_iff_programs {R : X → AgeReader ℕ} :
    AgeEffective R ↔
      ∃ p : X → (ℕ × ℕ × ℕ) × Code, Computable p ∧
        ∀ x, AgePresents (p x) (R x) := by
  constructor
  · intro h
    have hc : Partrec₂ (fun x n => Part.some (ageReply (R x) n)) := by
      exact (show Computable (fun v : X × ℕ => ageReply (R v.1) v.2)
        from h.reply).partrec
    obtain ⟨g,hg,he⟩ := Runs.specialize_program hc
    refine ⟨fun x => (ageMeta (R x),g x),h.meta.pair hg,fun x => ⟨rfl,?_⟩⟩
    intro n
    exact Code.evaln_complete.mp (Part.eq_some_iff.mp (he x n))
  · rintro ⟨p,hp,he⟩
    have hf : Computable₂ (fun x => ageReply (R x)) := by
      apply Computable₂.mk
      have hg : Computable (fun v : X × ℕ => (p v.1).2) :=
        snd.comp (hp.comp fst)
      have hn : Computable (fun v : X × ℕ => v.2) := snd
      exact (Code.eval_part.comp hg hn).of_eq_tot fun v =>
        Code.evaln_complete.mpr ((he v.1).2 v.2)
    have eq : (fun x => ageView (p x).1 (ageReply (R x))) = R := by
      funext x
      rw [(he x).1,ageView_reply]
    rw [← eq]
    exact ageView_effective (fst.comp hp) hf

def ageTrial (c : Code) (k n : ℕ) : ℕ :=
  (Code.evaln k c n).getD 0

def agePreview (p : (ℕ × ℕ × ℕ) × Code) (k : ℕ) : AgeReader ℕ :=
  ageView p.1 (ageTrial p.2 k)

theorem agePreview_effective :
    AgeEffective (fun v : ((ℕ × ℕ × ℕ) × Code) × ℕ =>
      agePreview v.1 v.2) := by
  apply ageView_effective (fst.comp fst)
  apply Computable₂.mk
  exact (Code.primrec_evaln.to_comp.comp
    (((snd.comp fst).pair (snd.comp (fst.comp fst))).pair snd)).option_getD (const 0)

theorem AgePresents.trial {p : (ℕ × ℕ × ℕ) × Code} {A : AgeReader ℕ}
    (h : AgePresents p A) {k n : ℕ}
    (done : (Code.evaln k p.2 n).isSome = true) :
    ageTrial p.2 k n = ageReply A n := by
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp done
  have he := Code.evaln_sound (show y ∈ Code.evaln k p.2 n from hy)
  rw [Part.eq_some_iff.mpr (Code.evaln_complete.mpr (h.2 n)),
    Part.mem_some_iff] at he
  simpa only [ageTrial,hy,Option.getD_some] using he

theorem AgePresents.fuel {p : (ℕ × ℕ × ℕ) × Code} {A : AgeReader ℕ}
    (h : AgePresents p A) (L : List ℕ) :
    ∃ k, ∀ r ≥ k, ∀ n ∈ L, ageReply A n ∈ Code.evaln r p.2 n := by
  induction L with
  | nil => exact ⟨0,fun _ _ _ hn => by simp at hn⟩
  | cons n L ih =>
    obtain ⟨k,hk⟩ := h.2 n
    obtain ⟨s,hs⟩ := ih
    refine ⟨max k s,fun r hr m hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl|hm
    · exact Code.evaln_mono ((le_max_left _ _).trans hr) hk
    · exact hs r ((le_max_right _ _).trans hr) m hm

end
end FixedQuery.Astra
