import Extensions.Astra0008

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {Q P : Type}

theorem ageAdvance_prod (d : ℕ → Q → Q) (e : ℕ → P → P)
    {s t : ℕ} (ht : s ≤ t) (p : Q × P) :
    ageAdvance (fun i => Prod.map (d i) (e i)) s t p =
      (ageAdvance d s t p.1, ageAdvance e s t p.2) := by
  induction t, ht using Nat.le_induction with
  | base => simp [ageAdvance_start]
  | succ t ht ih =>
    rw [ageAdvance_next _ ht, ageAdvance_next d ht, ageAdvance_next e ht]
    exact congrArg (Prod.map (d t) (e t)) ih

theorem AgeCapacity.prod {d : ℕ → Q → Q} {e : ℕ → P → P} {u v : ℕ}
    (hd : AgeCapacity d u) (he : AgeCapacity e v) :
    AgeCapacity (fun i => Prod.map (d i) (e i)) (u * v) := by
  intro s A
  obtain ⟨k,hk,C,hC,h₁⟩ := hd s (A.map Prod.fst)
  obtain ⟨t,ht,D,hD,h₂⟩ :=
    he k (A.map fun p => ageAdvance e s k p.2)
  let f (q : Q) (r : P) := (ageAdvance d k t q,r)
  refine ⟨t,hk.trans ht,agePairs C D f,?_,?_⟩
  · rw [agePairs_length]
    exact Nat.mul_le_mul hC hD
  · intro p hp
    have hc := h₁ p.1 (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have hm := h₂ (ageAdvance e s k p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    rw [ageAdvance_prod d e (hk.trans ht).le,
      ageAdvance_chain d hk.le ht.le, ageAdvance_chain e hk.le ht.le]
    exact agePairs_mem f hc hm

def ageSlice (offset n : ℕ) (b : List Bool) : List Bool :=
  (List.range n).map fun j => b.getD (offset+j) false

theorem ageSlice_computable {X : Type} [Primcodable X]
    {offset n : X → ℕ} {b : X → List Bool}
    (ho : Computable offset) (hn : Computable n) (hb : Computable b) :
    Computable (fun x => ageSlice (offset x) (n x) (b x)) := by
  unfold ageSlice
  apply range_map_computable hn
  apply Computable₂.mk
  exact (Primrec.list_getD false).to_comp.comp (hb.comp fst)
    (Primrec.nat_add.to_comp.comp (ho.comp fst) snd)

theorem ageSlice_eventBits {offset n N : ℕ} {E F : ℕ → ℕ → Bool}
    (h : ∀ j < n, offset+j < N ∧ E (offset+j) = F j) :
    ageSlice offset n (eventBits N E) = eventBits n F := by
  change (List.range n).map (fun j =>
    (eventBits N E).getD (offset+j) false) =
      (List.range n).map (fun j => decide (Runs.recurrent (F j) true))
  apply List.map_congr_left
  intro j hj
  obtain ⟨hb,he⟩ := h j (List.mem_range.mp hj)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, eventBits_get _ _ hb, he]

def AgeReader.neg (R : AgeReader Q) : AgeReader Q :=
  { R with rule := fun b => !(R.rule b) }

theorem AgeReader.Bounded.neg {R : AgeReader Q} (h : R.Bounded) :
    R.neg.Bounded := h

theorem AgeReader.neg_iff (R : AgeReader Q) (w : ℕ → List Bool) :
    R.neg.Accepts w ↔ ¬ R.Accepts w := by
  change (!(R.rule (R.bits w))) = true ↔ ¬ R.rule (R.bits w) = true
  rw [Bool.not_eq_true', Bool.not_eq_true]

def AgeReader.conj (R : AgeReader Q) (S : AgeReader P) : AgeReader (Q × P) where
  init := (R.init,S.init)
  step t a := Prod.map (R.step t a) (S.step t a)
  event t a j p :=
    cond (decide (R.count ≤ j))
      (S.event t a (j-R.count) p.2) (R.event t a j p.1)
  count := R.count + S.count
  rule b := R.rule (ageSlice 0 R.count b) &&
    S.rule (ageSlice R.count S.count b)
  width := R.width * S.width

theorem AgeReader.Bounded.conj {R : AgeReader Q} {S : AgeReader P}
    (hr : R.Bounded) (hs : S.Bounded) : (R.conj S).Bounded := by
  intro w hw
  exact (hr w hw).prod (hs w hw)

theorem AgeReader.conj_state (R : AgeReader Q) (S : AgeReader P)
    (w : ℕ → List Bool) (t : ℕ) :
    (R.conj S).state w t = (R.state w t,S.state w t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [AgeReader.state_next (R.conj S), AgeReader.state_next R,
      AgeReader.state_next S]
    exact congrArg (Prod.map (R.step t (w t)) (S.step t (w t))) ih

theorem AgeReader.conj_bits_left (R : AgeReader Q) (S : AgeReader P)
    (w : ℕ → List Bool) :
    ageSlice 0 R.count ((R.conj S).bits w) = R.bits w := by
  unfold AgeReader.bits
  apply ageSlice_eventBits
  intro j hj
  constructor
  · change 0+j < R.count + S.count
    omega
  · funext t
    rw [AgeReader.conj_state]
    simp [AgeReader.conj,not_le_of_gt hj]

theorem AgeReader.conj_bits_right (R : AgeReader Q) (S : AgeReader P)
    (w : ℕ → List Bool) :
    ageSlice R.count S.count ((R.conj S).bits w) = S.bits w := by
  unfold AgeReader.bits
  apply ageSlice_eventBits
  intro j hj
  constructor
  · change R.count+j < R.count + S.count
    omega
  · funext t
    rw [AgeReader.conj_state]
    simp [AgeReader.conj]

theorem AgeReader.conj_iff (R : AgeReader Q) (S : AgeReader P)
    (w : ℕ → List Bool) :
    (R.conj S).Accepts w ↔ R.Accepts w ∧ S.Accepts w := by
  change (R.rule (ageSlice 0 R.count ((R.conj S).bits w)) &&
    S.rule (ageSlice R.count S.count ((R.conj S).bits w))) = true ↔
      R.rule (R.bits w) = true ∧ S.rule (S.bits w) = true
  rw [AgeReader.conj_bits_left, AgeReader.conj_bits_right, Bool.and_eq_true]

end
end FixedQuery.Astra
