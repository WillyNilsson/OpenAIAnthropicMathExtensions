import Extensions.Astra0012

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

theorem ageListMap_computable (d : Y) {L : X → List Y} {f : X → Y → Z}
    (hl : Computable L) (hf : Computable₂ f) :
    Computable (fun x => (L x).map (f x)) := by
  have hc : Computable (fun x => (List.range (L x).length).map
      (fun i => f x ((L x).getD i d))) := by
    apply range_map_computable (list_length.comp hl)
    apply Computable₂.mk
    exact hf.comp fst ((Primrec.list_getD d).to_comp.comp (hl.comp fst) snd)
  refine hc.of_eq fun x => ?_
  apply List.ext_getElem (by simp)
  intro i hi _
  have ht : i < (L x).length := by simpa using hi
  simp [List.getD_eq_getElem?_getD,ht]

theorem ageInput_computable {t j q : X → ℕ} {a b : X → List Bool}
    (ht : Computable t) (ha : Computable a) (hj : Computable j)
    (hq : Computable q) (hb : Computable b) :
    Computable (fun x => ageInput (t x) (a x) (j x) (q x) (b x)) :=
  Computable.encode.comp (ht.pair (ha.pair (hj.pair (hq.pair hb))))

theorem ageChannel_agree {d g : ℕ → ℕ} {e f : ℕ → ℕ → Bool}
    {L : List ℕ} (M : List ℕ) (j : ℕ)
    (hd : ∀ q ∈ L, d q = g q)
    (he : ∀ q ∈ L, e (j.unpair.2 - 2) q = f (j.unpair.2 - 2) q) :
    ageChannel d L M e j = ageChannel g L M f j := by
  have eq {A : Type} {u v : ℕ → A} (h : ∀ q ∈ L, u q = v q) :
      (L[j.unpair.1]?).map u = (L[j.unpair.1]?).map v := by
    cases hx : L[j.unpair.1]? with
    | none => rfl
    | some q => exact congrArg some (h q (List.mem_of_getElem? hx))
  simp only [ageChannel,ageLost,eq hd,eq he]

def ageBindCalls (m : ℕ × ℕ × ℕ) (t : ℕ) (a : List Bool)
    (j q : ℕ) (b : List Bool) : List ℕ :=
  let p := ageDecode (m.1,([] : List ℕ)) q
  ageInput t (true :: a) 0 p.1 [] ::
    (((p.1 :: p.2).map fun r => ageInput t (false :: a) 0 r []) ++
      ((p.2.map fun r => ageInput t (false :: a) (j.unpair.2 - 2) r []) ++
        ((List.range m.2.2).map fun i =>
          ageInput 0 [] 0 0 (ageRow m.2.1 i b))))

def ageBindDemand (m : ℕ × ℕ × ℕ) (n : ℕ) : List ℕ :=
  let u := ageDecode (0,([] : List Bool),0,0,([] : List Bool)) n
  ageBindCalls m u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2

theorem ageBindCalls_computable {m : X → ℕ × ℕ × ℕ}
    {t j q : X → ℕ} {a b : X → List Bool}
    (hm : Computable m) (ht : Computable t) (ha : Computable a)
    (hj : Computable j) (hq : Computable q) (hb : Computable b) :
    Computable (fun x => ageBindCalls (m x) (t x) (a x) (j x) (q x) (b x)) := by
  have hp := ageDecode_computable
    ((fst.comp hm).pair (const ([] : List ℕ))) hq
  have hL := Primrec.list_cons.to_comp.comp (fst.comp hp) (snd.comp hp)
  have hz := Primrec.list_cons.to_comp.comp (const false) ha
  have hd := Primrec.nat_sub.to_comp.comp (snd.comp (unpair.comp hj)) (const 2)
  have h₁ := ageInput_computable ht
    (Primrec.list_cons.to_comp.comp (const true) ha)
    (const 0) (fst.comp hp) (const [])
  unfold ageBindCalls
  apply Primrec.list_cons.to_comp.comp h₁
  apply Primrec.list_append.to_comp.comp
  · apply ageListMap_computable 0 hL
    apply Computable₂.mk
    exact ageInput_computable (ht.comp fst) (hz.comp fst) (const 0) snd (const [])
  · apply Primrec.list_append.to_comp.comp
    · apply ageListMap_computable 0 (snd.comp hp)
      apply Computable₂.mk
      exact ageInput_computable (ht.comp fst) (hz.comp fst) (hd.comp fst) snd (const [])
    · apply range_map_computable (snd.comp (snd.comp hm))
      apply Computable₂.mk
      exact ageInput_computable (const 0) (const []) (const 0) (const 0)
        (ageRow_computable ((fst.comp (snd.comp hm)).comp fst) snd (hb.comp fst))

theorem ageBindDemand_computable : Computable₂ ageBindDemand := by
  apply Computable₂.mk
  have hu : Computable (fun p : (ℕ × ℕ × ℕ) × ℕ =>
      ageDecode (0,([] : List Bool),0,0,([] : List Bool)) p.2) :=
    ageDecode_computable (const _) snd
  exact ageBindCalls_computable fst (fst.comp hu) (fst.comp (snd.comp hu))
    (fst.comp (snd.comp (snd.comp hu)))
    (fst.comp (snd.comp (snd.comp (snd.comp hu))))
    (snd.comp (snd.comp (snd.comp (snd.comp hu))))

theorem ageBindCalls_agree (m : ℕ × ℕ × ℕ) (f g : ℕ → ℕ)
    (t : ℕ) (a : List Bool) (j q : ℕ) (b : List Bool)
    (h : ∀ i ∈ ageBindCalls m t a j q b, f i = g i) :
    (ageView m f).bindMark.step t a q = (ageView m g).bindMark.step t a q ∧
    (ageView m f).bindMark.event t a j q = (ageView m g).bindMark.event t a j q ∧
    (ageView m f).bindMark.rule b = (ageView m g).bindMark.rule b := by
  let A := ageView m f
  let D := ageView m g
  let p := ageDecode (m.1,([] : List ℕ)) q
  let z := false :: a
  have ask (s : ℕ) (u : List Bool) (k r : ℕ) (v : List Bool)
      (hi : ageInput s u k r v ∈ ageBindCalls m t a j q b) :
      agePacket f s u k r v = agePacket g s u k r v := by
    simp only [agePacket,h _ hi]
  simp only [ageBindCalls,List.mem_cons,List.mem_append] at ask
  have hm : A.step t (true :: a) p.1 = D.step t (true :: a) p.1 :=
    congrArg Prod.fst (ask t (true :: a) 0 p.1 [] (.inl rfl))
  have hd (r : ℕ) (hr : r ∈ p.1 :: p.2) :
      A.step t z r = D.step t z r :=
    congrArg Prod.fst (ask t z 0 r []
      (.inr (.inl (List.mem_map.mpr ⟨r,hr,rfl⟩))))
  have he (r : ℕ) (hr : r ∈ p.2) :
      A.event t z (j.unpair.2 - 2) r = D.event t z (j.unpair.2 - 2) r :=
    congrArg (fun x => x.2.1) (ask t z (j.unpair.2 - 2) r []
      (.inr (.inr (.inl (List.mem_map.mpr ⟨r,hr,rfl⟩)))))
  have hr (i : ℕ) (hi : i ∈ List.range m.2.2) :
      A.rule (ageRow m.2.1 i b) = D.rule (ageRow m.2.1 i b) :=
    congrArg (fun x => x.2.2) (ask 0 [] 0 0 (ageRow m.2.1 i b)
      (.inr (.inr (.inr (List.mem_map.mpr ⟨i,hi,rfl⟩)))))
  have tail (r : ℕ) (hmem : r ∈ p.2) := hd r (List.mem_cons_of_mem _ hmem)
  have hmap : p.2.map (A.step t z) = p.2.map (D.step t z) :=
    List.map_congr_left tail
  have hl : ageLift (A.step t z) (A.step t (true :: a)) p =
      ageLift (D.step t z) (D.step t (true :: a)) p := by
    simp only [ageLift,ageNext,hm,hd p.1 (by simp),hmap]
  refine ⟨congrArg Encodable.encode hl,?_,?_⟩
  · change ageChannel (A.step t z) p.2
        (ageLift (A.step t z) (A.step t (true :: a)) p).2 (A.event t z) j =
      ageChannel (D.step t z) p.2
        (ageLift (D.step t z) (D.step t (true :: a)) p).2 (D.event t z) j
    rw [hl]
    exact ageChannel_agree _ j tail he
  · change ageRule m.2.2 m.2.1 A.rule b = ageRule m.2.2 m.2.1 D.rule b
    apply Bool.eq_iff_iff.mpr
    simp only [ageRule,List.any_eq_true]
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    rw [hr i hi]

theorem ageBindDemand_agree (m : ℕ × ℕ × ℕ) (f g : ℕ → ℕ) (n : ℕ)
    (h : ∀ i ∈ ageBindDemand m n, f i = g i) :
    ageReply (ageView m f).bindMark n = ageReply (ageView m g).bindMark n := by
  let u := ageDecode (0,([] : List Bool),0,0,([] : List Bool)) n
  obtain ⟨hs,he,hr⟩ := ageBindCalls_agree m f g
    u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 h
  exact congrArg Encodable.encode (Prod.ext hs (Prod.ext he hr))

end
end FixedQuery.Astra
