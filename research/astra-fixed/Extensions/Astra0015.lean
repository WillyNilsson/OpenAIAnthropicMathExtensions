import Extensions.Astra0014

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Nat.Partrec (Code)

def ageArgs (n : ℕ) : ℕ × List Bool × ℕ × ℕ × List Bool :=
  ageDecode (0,([] : List Bool),0,0,([] : List Bool)) n

theorem ageArgs_computable : Computable ageArgs :=
  ageDecode_computable (const (0,([] : List Bool),0,0,([] : List Bool)))
    Computable.id

def ageNegDemand (n : ℕ) : List ℕ :=
  let u := ageArgs n
  ageFieldDemand u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2

theorem ageNegDemand_computable : Computable ageNegDemand := by
  have hu := ageArgs_computable
  exact ageFieldDemand_computable (fst.comp hu) (fst.comp (snd.comp hu))
    (fst.comp (snd.comp (snd.comp hu)))
    (fst.comp (snd.comp (snd.comp (snd.comp hu))))
    (snd.comp (snd.comp (snd.comp (snd.comp hu))))

theorem ageNeg_specialize :
    ∃ g : ((ℕ × ℕ × ℕ) × Code) → (ℕ × ℕ × ℕ) × Code,
      Computable g ∧ ∀ p A, AgePresents p A → AgePresents (g p) A.neg := by
  let ready (v : ((ℕ × ℕ × ℕ) × Code) × ℕ) :=
    ageReady v.1.2 (ageNegDemand v.2)
  have ht : Computable₂ ready := by
    apply Computable₂.mk
    exact ageReady_computable (snd.comp (fst.comp fst))
      (ageNegDemand_computable.comp (snd.comp fst)) snd
  obtain ⟨g,hg,hs⟩ := ageSpecialize agePreview_effective.neg ht
  refine ⟨g,hg,fun p A hp => hs p A.neg hp.1 ?_ ?_⟩
  · intro n
    obtain ⟨k,hk⟩ := hp.ready (ageNegDemand n)
    exact ⟨k,hk k le_rfl⟩
  · intro n k hk
    change ageReady p.2 (ageNegDemand n) k = true at hk
    simp only [ageNegDemand,ageArgs] at hk
    obtain ⟨hd,he,hr⟩ := hp.fields hk
    change ageReply (agePreview p k).neg n = _
    simp only [ageReply,AgeReader.neg,hd,he,hr]

def ageMeetDemand (m d : ℕ × ℕ × ℕ) (n : ℕ) : List ℕ × List ℕ :=
  let u := ageArgs n
  let r := ageDecode (m.1,d.1) u.2.2.2.1
  (ageFieldDemand u.1 u.2.1 u.2.2.1 r.1
      (ageSlice 0 m.2.1 u.2.2.2.2),
    ageFieldDemand u.1 u.2.1 (u.2.2.1 - m.2.1) r.2
      (ageSlice m.2.1 d.2.1 u.2.2.2.2))

theorem ageMeetDemand_computable {X : Type} [Primcodable X]
    {m d : X → ℕ × ℕ × ℕ} {n : X → ℕ}
    (hm : Computable m) (hd : Computable d) (hn : Computable n) :
    Computable (fun x => ageMeetDemand (m x) (d x) (n x)) := by
  have hu := ageArgs_computable.comp hn
  have ht := fst.comp hu
  have ha := fst.comp (snd.comp hu)
  have hj := fst.comp (snd.comp (snd.comp hu))
  have hq := fst.comp (snd.comp (snd.comp (snd.comp hu)))
  have hb := snd.comp (snd.comp (snd.comp (snd.comp hu)))
  have hr := ageDecode_computable ((fst.comp hm).pair (fst.comp hd)) hq
  have hc := fst.comp (snd.comp hm)
  have he := fst.comp (snd.comp hd)
  exact (ageFieldDemand_computable ht ha hj (fst.comp hr)
    (ageSlice_computable (const 0) hc hb)).pair
      (ageFieldDemand_computable ht ha (Primrec.nat_sub.to_comp.comp hj hc)
        (snd.comp hr) (ageSlice_computable hc he hb))

theorem AgePresents.meetReply {p r : (ℕ × ℕ × ℕ) × Code}
    {A D : AgeReader ℕ} (hp : AgePresents p A) (hr : AgePresents r D)
    {n k : ℕ}
    (hl : ageReady p.2 (ageMeetDemand p.1 r.1 n).1 k = true)
    (hd : ageReady r.2 (ageMeetDemand p.1 r.1 n).2 k = true) :
    ageReply ((agePreview p k).meet (agePreview r k)) n =
      ageReply (A.meet D) n := by
  simp only [ageMeetDemand,ageArgs,hp.1,hr.1,ageMeta] at hl hd
  obtain ⟨hs₁,he₁,hb₁⟩ := hp.fields hl
  obtain ⟨hs₂,he₂,hb₂⟩ := hr.fields hd
  have hi₁ : (agePreview p k).init = A.init := congrArg Prod.fst hp.1
  have hi₂ : (agePreview r k).init = D.init := congrArg Prod.fst hr.1
  have hc₁ : (agePreview p k).count = A.count :=
    congrArg (fun x => x.2.1) hp.1
  have hc₂ : (agePreview r k).count = D.count :=
    congrArg (fun x => x.2.1) hr.1
  have hmap (f g : ℕ → ℕ) (x : ℕ × ℕ) :
      Prod.map f g x = (f x.1,g x.2) := by
    cases x
    rfl
  simp only [ageReply,AgeReader.meet,AgeReader.recode,AgeReader.conj,hmap,
    hi₁,hi₂,hc₁,hc₂,hs₁,hs₂,he₁,he₂,hb₁,hb₂]

theorem ageMeet_specialize :
    ∃ g : ((ℕ × ℕ × ℕ) × Code) → ((ℕ × ℕ × ℕ) × Code) →
        (ℕ × ℕ × ℕ) × Code,
      Computable₂ g ∧ ∀ p r A D, AgePresents p A → AgePresents r D →
        AgePresents (g p r) (A.meet D) := by
  let P := (ℕ × ℕ × ℕ) × Code
  let ready (v : (P × P) × ℕ) (k : ℕ) :=
    let L := ageMeetDemand v.1.1.1 v.1.2.1 v.2
    ageReady v.1.1.2 L.1 k && ageReady v.1.2.2 L.2 k
  have ht : Computable₂ ready := by
    apply Computable₂.mk
    have hp : Computable (fun v : ((P × P) × ℕ) × ℕ => v.1.1.1) :=
      fst.comp (fst.comp fst)
    have hr : Computable (fun v : ((P × P) × ℕ) × ℕ => v.1.1.2) :=
      snd.comp (fst.comp fst)
    have hL := ageMeetDemand_computable (fst.comp hp) (fst.comp hr)
      (snd.comp fst)
    exact Primrec.and.to_comp.comp
      (ageReady_computable (snd.comp hp) (fst.comp hL) snd)
      (ageReady_computable (snd.comp hr) (snd.comp hL) snd)
  have ha : Computable (fun v : (P × P) × ℕ => (v.1.1,v.2)) :=
    (fst.comp fst).pair snd
  have hd : Computable (fun v : (P × P) × ℕ => (v.1.2,v.2)) :=
    (snd.comp fst).pair snd
  obtain ⟨g,hg,hs⟩ := ageSpecialize
    ((agePreview_effective.precomp ha).meet (agePreview_effective.precomp hd)) ht
  refine ⟨fun p r => g (p,r),hg,?_⟩
  intro p r A D hp hr
  refine hs (p,r) (A.meet D) ?_ ?_ ?_
  · change ageMeta ((ageView p.1 (ageTrial p.2 0)).meet
      (ageView r.1 (ageTrial r.2 0))) = _
    rw [hp.1,hr.1]
    rfl
  · intro n
    obtain ⟨a,ha'⟩ := hp.ready (ageMeetDemand p.1 r.1 n).1
    obtain ⟨b,hb'⟩ := hr.ready (ageMeetDemand p.1 r.1 n).2
    refine ⟨max a b,?_⟩
    simp only [ready,Bool.and_eq_true]
    exact ⟨ha' _ (le_max_left _ _),hb' _ (le_max_right _ _)⟩
  · intro n k hk
    simp only [ready,Bool.and_eq_true] at hk
    exact hp.meetReply hr (n := n) (k := k) hk.1 hk.2

end
end FixedQuery.Astra
