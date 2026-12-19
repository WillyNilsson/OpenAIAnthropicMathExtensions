import Extensions.Astra0013

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Nat.Partrec (Code)

variable {X : Type} [Primcodable X]

def ageReady (c : Code) (L : List ℕ) (k : ℕ) : Bool :=
  decide (L.map (fun i => (Code.evaln k c i).isSome) =
    L.map (fun _ => true))

theorem ageReady_iff (c : Code) (L : List ℕ) (k : ℕ) :
    ageReady c L k = true ↔
      ∀ i ∈ L, (Code.evaln k c i).isSome = true := by
  unfold ageReady
  rw [decide_eq_true_iff]
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.cons.injEq,ih]
    simp

theorem ageReady_computable {c : X → Code} {L : X → List ℕ} {k : X → ℕ}
    (hc : Computable c) (hL : Computable L) (hk : Computable k) :
    Computable (fun x => ageReady (c x) (L x) (k x)) := by
  have ht : Computable₂ (fun x i => (Code.evaln (k x) (c x) i).isSome) := by
    apply Computable₂.mk
    exact Primrec.option_isSome.to_comp.comp
      (Code.primrec_evaln.to_comp.comp
        (((hk.comp fst).pair (hc.comp fst)).pair snd))
  have hu : Computable₂ (fun (_ : X) (_ : ℕ) => true) := const true
  exact Primrec.eq.decide.to_comp.comp
    (ageListMap_computable 0 hL ht) (ageListMap_computable 0 hL hu)

theorem AgePresents.ready {p : (ℕ × ℕ × ℕ) × Code} {A : AgeReader ℕ}
    (h : AgePresents p A) (L : List ℕ) :
    ∃ k, ∀ r ≥ k, ageReady p.2 L r = true := by
  obtain ⟨k,hk⟩ := h.fuel L
  refine ⟨k,fun r hr => (ageReady_iff _ _ _).mpr ?_⟩
  intro i hi
  exact Option.isSome_iff_exists.mpr ⟨_,hk r hr i hi⟩

theorem ageSpecialize {R : X × ℕ → AgeReader ℕ}
    {ready : X × ℕ → ℕ → Bool}
    (hR : AgeEffective R) (ht : Computable₂ ready) :
    ∃ g : X → (ℕ × ℕ × ℕ) × Code, Computable g ∧
      ∀ (x : X) (A : AgeReader ℕ),
        ageMeta (R (x,0)) = ageMeta A →
        (∀ n, ∃ k, ready (x,n) k = true) →
        (∀ n k, ready (x,n) k = true →
          ageReply (R (x,k)) n = ageReply A n) →
        AgePresents (g x) A := by
  let attempt (p : X × ℕ) (k : ℕ) :=
    cond (ready p k) (some (ageReply (R (p.1,k)) p.2)) none
  have hc : Computable₂ attempt := by
    apply Computable₂.mk
    exact Computable.cond ht
      (option_some.comp (hR.reply.comp ((fst.comp fst).pair snd) (snd.comp fst)))
      (const none)
  let run (x : X) (n : ℕ) := Nat.rfindOpt (attempt (x,n))
  have hr : Partrec₂ run := Partrec.rfindOpt hc
  obtain ⟨g,hg,he⟩ := Runs.specialize_program hr
  have hm : Computable (fun x : X => ageMeta (R (x,0))) :=
    hR.meta.comp (Computable.id.pair (const 0))
  refine ⟨fun x => (ageMeta (R (x,0)),g x),hm.pair hg,?_⟩
  intro x A hmeta total correct
  refine ⟨hmeta,?_⟩
  intro n
  apply Code.evaln_complete.mp
  rw [he x n]
  have dom : (run x n).Dom := by
    obtain ⟨k,hk⟩ := total n
    refine (Nat.rfindOpt_dom (f := attempt (x,n))).mpr
      ⟨k,ageReply (R (x,k)) n,?_⟩
    simp [attempt,hk]
  have hy := Part.get_mem dom
  obtain ⟨k,hk⟩ := Nat.rfindOpt_spec (f := attempt (x,n)) hy
  change attempt (x,n) k = some ((run x n).get dom) at hk
  cases h : ready (x,n) k with
  | false => simp [attempt,h] at hk
  | true =>
    have eq : some (ageReply A n) = some ((run x n).get dom) := by
      simpa only [attempt,h,cond_true,correct n k h] using hk
    rw [Option.some.inj eq]
    exact hy

theorem ageBind_specialize :
    ∃ g : ((ℕ × ℕ × ℕ) × Code) → (ℕ × ℕ × ℕ) × Code,
      Computable g ∧ ∀ p A, AgePresents p A → AgePresents (g p) A.bindMark := by
  let ready (v : ((ℕ × ℕ × ℕ) × Code) × ℕ) :=
    ageReady v.1.2 (ageBindDemand v.1.1 v.2)
  have hr : Computable₂ ready := by
    apply Computable₂.mk
    exact ageReady_computable (snd.comp (fst.comp fst))
      (ageBindDemand_computable.comp (fst.comp (fst.comp fst)) (snd.comp fst)) snd
  obtain ⟨g,hg,hs⟩ := ageSpecialize agePreview_effective.bindMark hr
  refine ⟨g,hg,fun p A hp => hs p A.bindMark ?_ ?_ ?_⟩
  · change ageMeta (ageView p.1 (ageTrial p.2 0)).bindMark = _
    rw [hp.1]
    rfl
  · intro n
    obtain ⟨k,hk⟩ := hp.ready (ageBindDemand p.1 n)
    exact ⟨k,hk k le_rfl⟩
  · intro n k hk
    have done := (ageReady_iff p.2 (ageBindDemand p.1 n) k).mp hk
    change ageReply (ageView p.1 (ageTrial p.2 k)).bindMark n = _
    rw [ageBindDemand_agree p.1 (ageTrial p.2 k) (ageReply A) n
      (fun i hi => hp.trial (done i hi)),hp.1,ageView_reply]

def ageFieldDemand (t : ℕ) (a : List Bool) (j q : ℕ) (b : List Bool) : List ℕ :=
  [ageInput t a 0 q [],ageInput t a j q [],ageInput 0 [] 0 0 b]

theorem ageFieldDemand_computable {t j q : X → ℕ} {a b : X → List Bool}
    (ht : Computable t) (ha : Computable a) (hj : Computable j)
    (hq : Computable q) (hb : Computable b) :
    Computable (fun x => ageFieldDemand (t x) (a x) (j x) (q x) (b x)) :=
  Primrec.list_cons.to_comp.comp (ageInput_computable ht ha (const 0) hq (const []))
    (Primrec.list_cons.to_comp.comp (ageInput_computable ht ha hj hq (const []))
      (Primrec.list_cons.to_comp.comp
        (ageInput_computable (const 0) (const []) (const 0) (const 0) hb) (const [])))

theorem AgePresents.fields {p : (ℕ × ℕ × ℕ) × Code} {A : AgeReader ℕ}
    (h : AgePresents p A) {t j q k : ℕ} {a b : List Bool}
    (hr : ageReady p.2 (ageFieldDemand t a j q b) k = true) :
    (agePreview p k).step t a q = A.step t a q ∧
    (agePreview p k).event t a j q = A.event t a j q ∧
    (agePreview p k).rule b = A.rule b := by
  have done := (ageReady_iff _ _ _).mp hr
  have packet (s : ℕ) (u : List Bool) (i r : ℕ) (v : List Bool)
      (hi : ageInput s u i r v ∈ ageFieldDemand t a j q b) :
      agePacket (ageTrial p.2 k) s u i r v =
        (A.step s u r,A.event s u i r,A.rule v) := by
    rw [← agePacket_reply A s u i r v]
    simp only [agePacket,h.trial (done _ hi)]
  exact ⟨congrArg Prod.fst (packet t a 0 q [] (by simp [ageFieldDemand])),
    congrArg (fun x => x.2.1) (packet t a j q [] (by simp [ageFieldDemand])),
    congrArg (fun x => x.2.2) (packet 0 [] 0 0 b (by simp [ageFieldDemand]))⟩

end
end FixedQuery.Astra
