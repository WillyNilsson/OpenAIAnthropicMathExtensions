import Extensions.Astra0105

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Local

variable {I V J : Type} {B : Blocks I}
variable {a b H k D s t r h j w : ℕ} {p : ℕ → ℕ}

def echoLinear (a b : ℕ) (S : Finset J) (c : J → ℤ) (ρ : J → Point) : ℤ :=
  ∑ i ∈ S, c i * (↑(echoTaggedPower a b (ρ i).index) : ℤ)

theorem EchoBlockCopy.patch_sums (copy : EchoBlockCopy a b H k D p s t r h j)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (mono : StrictMono p)
    (cells : EchoBaseCells B a b p s)
    (S : Finset J) (c : J → ℤ) (ρ σ : J → Point)
    (coef : ∀ i ∈ S, (c i).natAbs ≤ H)
    (images : ∀ i ∈ S, (copy.patch ha hb cells).Image w (ρ i) (σ i)) :
    ∃ l z, EchoSlots a a H S.card (p s) (p t) l ∧
      EchoSlots a b H S.card (p s) (p t) z ∧
      echoLinear a b S c ρ = echoSlotSum a l + echoSlotSum b z ∧
      echoLinear a b S c σ =
        echoSlotSum a (echoSlotShift h l) + echoSlotSum b (echoSlotShift j z) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨[],[],by simp [EchoSlots],by simp [EchoSlots],
      by simp [echoLinear,echoSlotSum],by simp [echoLinear,echoSlotSum,echoSlotShift]⟩
  | @insert i S hi ih =>
    obtain ⟨l,z,hl,hz,src,dst⟩ := ih
      (fun u hu => coef u (by simp [hu])) (fun u hu => images u (by simp [hu]))
    have im := images i (by simp)
    have lo : s+w ≤ (ρ i).block := im.1
    have up : (ρ i).block+w < t := im.2.1
    have move : (σ i).index = echoTagMove h j (ρ i).index := im.2.2.2.2
    have mem : (ρ i).index ∈
        echoTaggedCells a b (p (ρ i).block) (p ((ρ i).block+1)) := by
      rw [← cells _ (by omega)]
      exact im.2.2.1
    have widen (q : ℕ) (hit : EchoSlice a q (p (ρ i).block)
        (p ((ρ i).block+1)) (ρ i).index.unpair.2) :
        EchoSlice a q (p s) (p t) (ρ i).index.unpair.2 :=
      ⟨(Nat.pow_le_pow_right (by omega : 0 < a)
        (mono.monotone (show s ≤ (ρ i).block by omega))).trans hit.1,
        hit.2.trans_le (Nat.pow_le_pow_right (by omega : 0 < a)
          (mono.monotone (show (ρ i).block+1 ≤ t by omega)))⟩
    have pushSlot (q : ℕ) (u : List (ℤ × ℕ))
        (old : EchoSlots a q H S.card (p s) (p t) u)
        (hit : EchoSlice a q (p s) (p t) (ρ i).index.unpair.2) :
        EchoSlots a q H (S.card+1) (p s) (p t)
          ((c i,(ρ i).index.unpair.2)::u) := by
      refine ⟨Nat.succ_le_succ old.1,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨coef i (by simp),hit⟩
      exact old.2 x hx
    unfold echoLinear at src dst ⊢
    rw [show (insert i S).card = S.card+1 by simp [hi],
      Finset.sum_insert hi,Finset.sum_insert hi,src,dst,move]
    rcases (echoTaggedCells_mem ha hb _ _ _).mp mem with ⟨tag,hit⟩ | ⟨tag,hit⟩
    · refine ⟨_,z,pushSlot a l hl (widen a hit),
        ⟨hz.1.trans (Nat.le_succ _),hz.2⟩,?_,?_⟩
      · simp [echoSlotSum_cons,echoTaggedPower,tag,add_assoc]
      · simp [echoSlotShift,echoSlotSum_cons,echoTaggedPower,echoTagMove,tag,add_assoc]
    · refine ⟨l,_,⟨hl.1.trans (Nat.le_succ _),hl.2⟩,
        pushSlot b z hz (widen b hit),?_,?_⟩
      · simp [echoSlotSum_cons,echoTaggedPower,tag,add_left_comm]
      · simp [echoSlotShift,echoSlotSum_cons,echoTaggedPower,echoTagMove,tag,add_left_comm]

def echoSpan (S : Finset J) (ρ : J → Point) : Prop :=
  ∀ i ∈ S, ∀ u ∈ S, (ρ i).block ≤ (ρ u).block + S.card

theorem echoSpan_shift {S : Finset J} {ρ σ : J → Point} {x y : ℕ}
    (eq : ∀ i ∈ S, x + (ρ i).block = y + (σ i).block) :
    echoSpan S ρ ↔ echoSpan S σ := by
  refine forall_congr' fun i => forall_congr' fun hi =>
    forall_congr' fun u => forall_congr' fun hu => ?_
  have := eq i hi
  have := eq u hu
  omega

def echoCoreAtom (B : Blocks I) (S : Finset J) (hs : S.Nonempty) (v : J → V)
    (f : (J → Point) → Prop)
    (dep : ∀ ρ σ, (∀ i ∈ S, (ρ i).index = (σ i).index) → (f ρ ↔ f σ)) :
    Atom B V where
  vars := S.toList.map v
  used := by
    obtain ⟨i,hi⟩ := hs
    exact ⟨_,List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩⟩
  rad := S.card
  height := 0
  test _ ρ := decide (echoSpan S (ρ ∘ v) ∧ f (ρ ∘ v))
  depends _ ρ σ e := by
    have eq (i) (hi : i ∈ S) : (ρ ∘ v) i = (σ ∘ v) i :=
      e _ (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩)
    rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
    exact and_congr (echoSpan_shift (x := 0) (y := 0) fun i hi => by rw [eq i hi])
      (dep _ _ fun i hi => by rw [eq i hi])
  narrow _ ρ hit i hi u hu := by
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hi
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hu
    have span := (of_decide_eq_true hit).1
    exact ⟨span m (Finset.mem_toList.mp hm) n (Finset.mem_toList.mp hn),
      span n (Finset.mem_toList.mp hn) m (Finset.mem_toList.mp hm)⟩
  stable x y ρ σ e := by
    have align (i) (hi : i ∈ S) :=
      e (v i) (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩)
    rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
    exact and_congr (echoSpan_shift (x := B.start x) (y := B.start y)
      fun i hi => (align i hi).2.2.1) (dep _ _ fun i hi => (align i hi).2.2.2)

theorem EchoPatch.core (E : EchoPatch B) (S : Finset J) (hs : S.Nonempty)
    (v : J → V) (f : (J → Point) → Prop)
    (dep : ∀ ρ σ, (∀ i ∈ S, (ρ i).index = (σ i).index) → (f ρ ↔ f σ))
    (move : ∀ ρ σ, (∀ i ∈ S, E.Image 0 (ρ i) (σ i)) → (f ρ ↔ f σ)) :
    E.Preserves (.atom (echoCoreAtom B S hs v f dep)) := by
  intro ρ σ e
  have im (i) (hi : i ∈ S) : E.Image 0 ((ρ ∘ v) i) ((σ ∘ v) i) :=
    e _ (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩)
  change decide (echoSpan S (ρ ∘ v) ∧ f (ρ ∘ v)) =
    decide (echoSpan S (σ ∘ v) ∧ f (σ ∘ v))
  rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
  refine and_congr (echoSpan_shift (x := E.shift) (y := 0) ?_) (move _ _ im)
  intro i hi
  rw [Nat.zero_add]
  exact (im i hi).2.2.2.1.symm

theorem echoLinear_dep (a b : ℕ) (S : Finset J) (c : J → ℤ) (d : Bool)
    (ρ σ : J → Point) (eq : ∀ i ∈ S, (ρ i).index = (σ i).index) :
    Separation.Row.side d (echoLinear a b S c ρ) ↔
      Separation.Row.side d (echoLinear a b S c σ) := by
  have e : echoLinear a b S c ρ = echoLinear a b S c σ := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [eq i hi]
  rw [e]

theorem echoLinear_safe (ha : 2 ≤ a) (hb : 2 ≤ b) (mono : StrictMono p)
    (cells : EchoBaseCells B a b p s) (S : Finset J) (hs : S.Nonempty)
    (v : J → V) (c : J → ℤ) (d : Bool)
    (size : S.card ≤ k) (coef : ∀ i ∈ S, (c i).natAbs ≤ H) :
    EchoPatchSafe H k D ha hb cells (.atom (echoCoreAtom B S hs v
      (fun ρ => Separation.Row.side d (echoLinear a b S c ρ))
      (echoLinear_dep a b S c d))) := by
  intro i u r h j si copy
  apply EchoPatch.core
  intro ρ σ images
  obtain ⟨l,z,hl,hz,src,dst⟩ :=
    copy.patch_sums ha hb mono (cells.tail si) S c ρ σ coef images
  obtain ⟨pos,neg⟩ := copy.signs l z ⟨hl.1.trans size,hl.2⟩ ⟨hz.1.trans size,hz.2⟩
  rw [src,dst]
  cases d <;> simp only [Separation.Row.side,Bool.false_eq_true,↓reduceIte] <;> omega

theorem echoRead_safe (ha : 2 ≤ a) (hb : 2 ≤ b)
    (cells : EchoBaseCells B a b p s) (v : V) (g : ℕ → ℕ → Prop)
    {d : ℕ} (hd : 0 < d) (le : d ≤ D) :
    EchoPatchSafe H k D ha hb cells (.atom (echoCoreAtom B ({()} : Finset Unit)
      (Finset.singleton_nonempty _) (fun _ => v)
      (fun ρ => g (ρ ()).index.unpair.1 (echoTaggedPower a b (ρ ()).index % d))
      (fun ρ σ eq => by rw [eq () (by simp)]))) := by
  intro i u r h j si copy
  apply EchoPatch.core
  intro ρ σ images
  have im := images () (by simp)
  have lo : i+0 ≤ (ρ ()).block := im.1
  have up : (ρ ()).block+0 < u := im.2.1
  have mem : (ρ ()).index ∈
      echoTaggedCells a b (p (ρ ()).block) (p ((ρ ()).block+1)) := by
    rw [← cells _ (by omega)]
    exact im.2.2.1
  obtain ⟨tag,res⟩ := copy.tagRead ha hb lo up mem hd le
  have move : (σ ()).index = echoTagMove h j (ρ ()).index := im.2.2.2.2
  rw [move,tag,res]

end
end FixedQuery.Astra
