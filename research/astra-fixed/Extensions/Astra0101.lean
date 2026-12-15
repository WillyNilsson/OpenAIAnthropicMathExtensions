import Extensions.Astra0100

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

structure EchoWindowIso (a q D x y x' y' j : ℕ) : Prop where
  image : ∀ n, EchoSlice a q x' y' n ↔
    ∃ m, EchoSlice a q x y m ∧ n = m+j
  residues : ∀ m, EchoSlice a q x y m → ∀ d, 0 < d → d ≤ D →
    q^(m+j) % d = q^m % d
  slots : ∀ H k l, EchoSlots a q H k x' y' l ↔
    ∃ z, EchoSlots a q H k x y z ∧ l = echoSlotShift j z

variable {a b q C H k K R P D L T h j : ℕ}

theorem EchoSliceCopy.window (copy : EchoSliceCopy a q D L T h j)
    (ha : 2 ≤ a) {x y : ℕ} (lx : L ≤ x) (xy : x ≤ y) (yt : y ≤ T) :
    EchoWindowIso a q D x y (x+h) (y+h) j := by
  refine ⟨copy.image x y lx xy yt,?_,copy.slots lx xy yt⟩
  intro m hm
  exact (copy.forward ha lx xy yt hm).2

theorem EchoSlots.widen {x y : ℕ} {l : List (ℤ × ℕ)}
    (slots : EchoSlots a q H k x y l) (ha : 2 ≤ a)
    (lx : L ≤ x) (yt : y ≤ T) :
    EchoSlots a q H k L T l := by
  refine ⟨slots.1,?_⟩
  intro z hz
  obtain ⟨coef,lo,hi⟩ := slots.2 z hz
  exact ⟨coef,(Nat.pow_le_pow_right (by omega : 0 < a) lx).trans lo,
    hi.trans_le (Nat.pow_le_pow_right (by omega : 0 < a) yt)⟩

structure EchoBlockCopy (a b H k D : ℕ) (p : ℕ → ℕ)
    (s t r h j : ℕ) : Prop where
  first : ∀ i u, s ≤ i → i ≤ u → u ≤ t →
    EchoWindowIso a a D (p i) (p u) (p (r+i)) (p (r+u)) h
  second : ∀ i u, s ≤ i → i ≤ u → u ≤ t →
    EchoWindowIso a b D (p i) (p u) (p (r+i)) (p (r+u)) j
  signs : ∀ l z, EchoSlots a a H k (p s) (p t) l →
    EchoSlots a b H k (p s) (p t) z →
    (0 < echoSlotSum a l + echoSlotSum b z ↔
      0 < echoSlotSum a (echoSlotShift h l) + echoSlotSum b (echoSlotShift j z)) ∧
    (echoSlotSum a l + echoSlotSum b z < 0 ↔
      echoSlotSum a (echoSlotShift h l) + echoSlotSum b (echoSlotShift j z) < 0)

variable {p : ℕ → ℕ} {s t r : ℕ}

theorem EchoBlockCopy.restrict (copy : EchoBlockCopy a b H k D p s t r h j)
    (ha : 2 ≤ a) (mono : StrictMono p) {x y : ℕ}
    (sx : s ≤ x) (yt : y ≤ t) :
    EchoBlockCopy a b H k D p x y r h j := by
  refine ⟨?_,?_,?_⟩
  · intro i u xi iu uy
    exact copy.first i u (sx.trans xi) iu (uy.trans yt)
  · intro i u xi iu uy
    exact copy.second i u (sx.trans xi) iu (uy.trans yt)
  · intro l z hl hz
    exact copy.signs l z
      (hl.widen ha (mono.monotone sx) (mono.monotone yt))
      (hz.widen ha (mono.monotone sx) (mono.monotone yt))

theorem EchoPartition.blockCopy (e : EchoPartition a b H k K R P p)
    (ha : 2 ≤ a) (ph : P ∣ h)
    (copy : EchoDiagramCopy a b H k K R D (p s) (p t) h j) :
    ∃ r, p r = h ∧ EchoBlockCopy a b H k D p s t r h j := by
  obtain ⟨r,hr,aligned⟩ := e.align ph copy.cut
  have boundary (i : ℕ) (it : i ≤ t) : p (r+i) = p i+h :=
    (aligned i (e.mono.monotone it)).trans (Nat.add_comm _ _)
  refine ⟨r,hr,?_,?_,?_⟩
  · intro i u si iu ut
    rw [boundary i (iu.trans ut),boundary u ut]
    exact copy.first.window ha (e.mono.monotone si)
      (e.mono.monotone iu) (e.mono.monotone ut)
  · intro i u si iu ut
    rw [boundary i (iu.trans ut),boundary u ut]
    exact copy.second.window ha (e.mono.monotone si)
      (e.mono.monotone iu) (e.mono.monotone ut)
  · intro l z hl hz
    exact copy.signs ha hl hz

theorem EchoPartition.blockCopies (e : EchoPartition a b H k K R P p)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n)
    (near : EchoNearBound a b C)
    (hr : echoRadius a b C H k K ≤ R) (hp : 0 < P)
    (late : R ≤ p s) (la : a*D ≤ p s) (lb : b*D ≤ p s)
    (t N : ℕ) :
    ∃ r h j, N < r ∧ N < h ∧ N < j ∧ p r = h ∧
      P ∣ h ∧ P ∣ j ∧ EchoBlockCopy a b H k D p s t r h j := by
  obtain ⟨h,j,hh,hj,ph,pj,copy⟩ :=
    echoDiagramCopies ha hb ind near hr hp late la lb (p t) (p N)
  obtain ⟨r,eq,blocks⟩ := e.blockCopy ha ph copy
  have nr : N < r := e.mono.lt_iff_lt.mp (by rw [eq]; exact hh)
  exact ⟨r,h,j,nr,(e.mono.id_le N).trans_lt hh,
    (e.mono.id_le N).trans_lt hj,eq,ph,pj,blocks⟩

theorem EchoPartition.recurrent {A : Type}
    (e : EchoPartition a b H k K R P p)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n)
    (near : EchoNearBound a b C)
    (hr : echoRadius a b C H k K ≤ R) (hp : 0 < P)
    (late : R ≤ p s) (la : a*D ≤ p s) (lb : b*D ≤ p s)
    (width : ℕ) (w : ℕ → A)
    (locality : ∀ i r h j, s ≤ i →
      EchoBlockCopy a b H k D p i (i+width) r h j → w (r+i) = w i) :
    EchoWord (fun i => w (s+i)) := by
  intro n N
  obtain ⟨r,h,j,nr,_,_,_,_,_,copy⟩ :=
    e.blockCopies ha hb ind near hr hp late la lb (s+n+width) N
  refine ⟨r,nr.le,?_⟩
  intro i hi
  change w (s+(r+i)) = w (s+i)
  rw [Nat.add_left_comm s r i]
  exact locality (s+i) r h j (by omega)
    (copy.restrict ha e.mono (by omega) (by omega))

end
end FixedQuery.Astra
