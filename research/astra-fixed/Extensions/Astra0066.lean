import Extensions.Astra0065

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Nat.Partrec (Code)
open Encodable (encode)

theorem fibreTail_inf (x : ℕ) :
    Runs.InfDomain (Jump.decodeCode x) ↔ ∀ b, Jump.tailQuery x b := by
  rw [Runs.inf_iff_piTwo]
  exact forall_congr' fun b => (Jump.tail_ce x b).symm

def FibreTailTotal (O : Set (ℕ →. ℕ)) : Prop :=
  ∃ c : ℕ → Code, Nat.RecursiveIn O (fun x => Part.some (encode (c x))) ∧
    ∀ x, ¬ Runs.InfDomain (Jump.decodeCode x) →
      Compiler.Decides (c x) (Jump.tailQuery x)

theorem fibreTail_halt {O : Set (ℕ →. ℕ)} (h : FibreTailTotal O) :
    Nat.RecursiveIn O Jump.haltOracle := by
  obtain ⟨c,hc,ok⟩ := h
  let test (p : ℕ × ℕ) (s : ℕ) :=
    decide (p.2 = 0) && decide (Jump.guessHalt p.1 s = 1)
  have ht : Computable₂ test := by
    apply Computable₂.mk
    exact Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp (snd.comp fst) (const 0))
      (Primrec.eq.decide.to_comp.comp
        (Jump.computable_guessHalt.comp (fst.comp fst) snd) (const 1))
  have hr : Partrec₂ (fun x i => Runs.witness test (x,i)) :=
    Runs.witness_partrec ht
  obtain ⟨g,hg,he⟩ := Runs.specialize_program hr
  have dom (x i : ℕ) :
      (Runs.witness test (x,i)).Dom ↔ i = 0 ∧ Jump.halts x := by
    rw [Runs.witness_dom]
    simp only [test,Bool.and_eq_true,decide_eq_true_iff]
    constructor
    · rintro ⟨s,hi,hs⟩
      refine ⟨hi,?_⟩
      cases hv : Code.evaln s (Jump.machine x) x.unpair.2 with
      | none => simp [Jump.guessHalt,hv] at hs
      | some v => exact Part.dom_iff_mem.mpr ⟨v,Code.evaln_sound hv⟩
    · rintro ⟨hi,hx⟩
      obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp hx
      obtain ⟨s,hs⟩ := Code.evaln_complete.mp hv
      rw [Option.mem_def] at hs
      exact ⟨s,hi,by simp [Jump.guessHalt,hs]⟩
  have fin (x : ℕ) : ¬ Runs.InfDomain (Jump.decodeCode (encode (g x))) := by
    intro hinf
    obtain ⟨i,hi,hd⟩ := (fibreTail_inf _).mp hinf 1
    rw [Jump.decodeCode_encode,he,dom] at hd
    have := hd.1
    omega
  have zero (x : ℕ) : Jump.tailQuery (encode (g x)) 0 ↔ Jump.halts x := by
    simp [Jump.tailQuery,Jump.decodeCode_encode,he,dom]
  have hidx : Nat.RecursiveIn O (fun x => Part.some (encode (g x))) :=
    RecursiveIn.iff_nat.mp (Computable.encode.comp hg).computableIn
  have hcode : Nat.RecursiveIn O
      (fun x => Part.some (encode (c (encode (g x))))) :=
    (hc.comp hidx).of_eq fun _ => by simp
  let flip (v : ℕ) := (decide (v = 0)).toNat
  have hf : Computable flip :=
    (Primrec.dom_finite Bool.toNat).to_comp.comp
      (Primrec.eq.decide.to_comp.comp Computable.id (const 0))
  have post := (Code.eval_part.comp Jump.decodeCode_computable
    (const (0 : ℕ))).map (hf.comp snd).to₂
  apply ((Partrec.nat_iff.mp post).recursiveIn.comp hcode).of_eq
  intro x
  have hh := ok _ (fin x)
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp (hh.total 0)
  have eq := hh.spec 0
  rw [Part.eq_some_iff.mpr hv,Part.mem_some_iff,zero] at eq
  by_cases hx : Jump.halts x
  · have hn : v ≠ 0 := fun e => eq.mp e.symm hx
    simp [Jump.decodeCode_encode,Part.eq_some_iff.mpr hv,flip,hn,Jump.haltOracle,hx]
  · have hy := (eq.mpr hx).symm
    simp [Jump.decodeCode_encode,Part.eq_some_iff.mpr hv,flip,hy,Jump.haltOracle,hx]

def fibreRejectGate (a : Bool) (r : Option ℕ) (h : Bool) : Bool :=
  decide (r = some 0) && (a || h)

theorem fibreRejectGate_computable (a : Bool) :
    Computable₂ (fibreRejectGate a) := by
  apply Computable₂.mk
  exact Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp fst (const (some 0)))
    (Primrec.or.to_comp.comp (const a) snd)

def fibreRejectRun (u : (ℕ × Code) × ℕ) : Option ℕ :=
  Code.evaln u.1.1 u.1.2 u.2

theorem fibreRejectRun_computable : Computable fibreRejectRun :=
  Code.primrec_evaln.to_comp

def fibreReject (a : Bool) (p : ℕ × ℕ) (w : ℕ) : Bool :=
  fibreRejectGate a
    (fibreRejectRun ((w.unpair.2.unpair.1,Jump.decodeCode p.2),w.unpair.1))
    (Runs.haltTest (Jump.decodeCode p.1,w.unpair.1) w.unpair.2.unpair.2)

theorem fibreReject_computable (a : Bool) : Computable₂ (fibreReject a) := by
  apply Computable₂.mk
  have hb : Computable (fun v : (ℕ × ℕ) × ℕ => v.2.unpair.1) :=
    fst.comp (unpair.comp snd)
  have hs : Computable (fun v : (ℕ × ℕ) × ℕ => v.2.unpair.2.unpair) :=
    unpair.comp (snd.comp (unpair.comp snd))
  have hr : Computable (fun v : (ℕ × ℕ) × ℕ =>
      ((v.2.unpair.2.unpair.1,Jump.decodeCode v.1.2),v.2.unpair.1)) :=
    ((fst.comp hs).pair (Jump.decodeCode_computable.comp (snd.comp fst))).pair hb
  have ht : Computable (fun v : (ℕ × ℕ) × ℕ =>
      Runs.haltTest (Jump.decodeCode v.1.1,v.2.unpair.1)
        v.2.unpair.2.unpair.2) :=
    Runs.haltTest_computable.comp
      ((Jump.decodeCode_computable.comp (fst.comp fst)).pair hb) (snd.comp hs)
  exact (fibreRejectGate_computable a).comp (fibreRejectRun_computable.comp hr) ht

theorem fibreReject_spec (a : Bool) (x : ℕ) (d : Code) :
    (∃ w, fibreReject a (x,encode d) w = true) ↔
      ∃ b, (∃ s, Code.evaln s d b = some 0) ∧
        (a = true ∨ Jump.tailQuery x b) := by
  simp only [fibreReject,fibreRejectGate,fibreRejectRun,Jump.decodeCode_encode,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨w,hw,ha⟩
    refine ⟨w.unpair.1,⟨_,hw⟩,?_⟩
    exact ha.imp_right fun h => (Jump.tail_ce _ _).mpr ⟨_,h⟩
  · rintro ⟨b,⟨s,hs⟩,ha⟩
    obtain ⟨t,ht⟩ : ∃ t, a = true ∨
        Runs.haltTest (Jump.decodeCode x,b) t = true := by
      rcases ha with ha | ha
      · exact ⟨0,Or.inl ha⟩
      · obtain ⟨t,ht⟩ := (Jump.tail_ce _ _).mp ha
        exact ⟨t,Or.inr ht⟩
    exact ⟨Nat.pair b (Nat.pair s t),by simpa only [Nat.unpair_pair] using And.intro hs ht⟩

theorem fibreTail_obstruction (x : ℕ) (d : Code)
    (ok : ¬ Runs.InfDomain (Jump.decodeCode x) →
      Compiler.Decides d (Jump.tailQuery x)) :
    Runs.InfDomain (Jump.decodeCode x) ↔
      ((∃ w, fibreReject true (x,encode d) w = true) →
        ∃ w, fibreReject false (x,encode d) w = true) := by
  rw [fibreReject_spec,fibreReject_spec]
  constructor
  · rintro hinf ⟨b,hb,_⟩
    exact ⟨b,hb,Or.inr ((fibreTail_inf x).mp hinf b)⟩
  · intro h
    by_contra hn
    obtain ⟨b,hb⟩ := not_forall.mp (mt (fibreTail_inf x).mpr hn)
    obtain ⟨s,hs⟩ := Code.evaln_complete.mp (((ok hn).spec b).mpr hb)
    rw [Option.mem_def] at hs
    obtain ⟨i,⟨t,hi⟩,ha⟩ := h ⟨b,⟨s,hs⟩,Or.inl rfl⟩
    exact ((ok hn).spec i).mp (Code.evaln_sound hi) (ha.resolve_left (by decide))

theorem fibreTail_degree (O : Set (ℕ →. ℕ)) :
    FibreTailTotal O ↔ Nat.RecursiveIn O Jump.infOracle := by
  constructor
  · intro h
    have ho := fibreTail_halt h
    obtain ⟨c,hc,ok⟩ := h
    let E (a : Bool) (x : ℕ) := ∃ w, fibreReject a (x,encode (c x)) w = true
    have hseq (g : ℕ → ℕ) (x : Part ℕ) :
        (Part.some g <*> x) = x.map g := by
      change (pure g <*> x) = Functor.map g x
      exact pure_seq g x
    have ask (a : Bool) : Nat.RecursiveIn O (jumpAnswer (E a)) := by
      have hr : Partrec₂ (fun x i => Runs.witness (fibreReject a) (x,i)) :=
        Runs.witness_partrec (fibreReject_computable a)
      obtain ⟨g,hg,he⟩ := Runs.specialize_program hr
      have hi : Nat.RecursiveIn O (fun x => Part.some (encode (g x))) :=
        RecursiveIn.iff_nat.mp (Computable.encode.comp hg).computableIn
      apply (ho.comp (hi.pair hc)).of_eq
      intro x
      simp [hseq,Jump.haltOracle,Jump.halts,Jump.machine,he,
        Runs.witness_dom,jumpAnswer,E]
    let combine (v : ℕ) :=
      (decide (v.unpair.1 = 0) && decide (v.unpair.2 = 1)).toNat
    have hp : Computable combine :=
      (Primrec.dom_finite Bool.toNat).to_comp.comp
        (Primrec.and.to_comp.comp
          (Primrec.eq.decide.to_comp.comp (fst.comp unpair) (const 0))
          (Primrec.eq.decide.to_comp.comp (snd.comp unpair) (const 1)))
    have hr : Nat.RecursiveIn O (fun v => Part.some (combine v)) :=
      RecursiveIn.iff_nat.mp hp.computableIn
    apply (hr.comp ((ask true).pair (ask false))).of_eq
    intro x
    have hi : Runs.InfDomain (Jump.decodeCode x) ↔ (E true x → E false x) :=
      fibreTail_obstruction x (c x) (ok x)
    by_cases ha : E true x <;> by_cases hb : E false x <;>
      simp [hseq,jumpAnswer,Jump.infOracle,hi,ha,hb,combine]
  · intro ho
    obtain ⟨c,hc,ok⟩ := Jump.tail_degree.mpr ho
    exact ⟨c,hc,fun x _ => ok x⟩

end
end FixedQuery.Astra
