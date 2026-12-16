import Extensions.Astra0102

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Local

def echoTaggedCells (a b x y : ℕ) : List ℕ :=
  (echoExponentList a a x y).map (Nat.pair 0) ++
    (echoExponentList a b x y).map (Nat.pair 1)

def echoTagMove (h j n : ℕ) : ℕ :=
  Nat.pair n.unpair.1 (n.unpair.2 + if n.unpair.1 = 0 then h else j)

theorem EchoBlockCopy.tagCells {a b H k D s t r h j : ℕ} {p : ℕ → ℕ}
    (copy : EchoBlockCopy a b H k D p s t r h j)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (i : ℕ) (si : s ≤ i) (it : i < t) :
    echoTaggedCells a b (p (r+i)) (p (r+i+1)) =
      (echoTaggedCells a b (p i) (p (i+1))).map (echoTagMove h j) := by
  have left := (copy.first i (i+1) si (Nat.le_succ _) it).enumerate ha
  have right := (copy.second i (i+1) si (Nat.le_succ _) it).enumerate hb
  rw [show r+i+1 = r+(i+1) by omega]
  simp [echoTaggedCells,left,right,List.map_map,Function.comp_def,echoTagMove]

structure EchoPatch {I : Type} (B : Blocks I) where
  src : I
  dst : I
  lo : ℕ
  hi : ℕ
  shift : ℕ
  send : ℕ → ℕ
  cells : ∀ k, lo ≤ k → k < hi →
    B.cells dst (shift+k) = (B.cells src k).map send

variable {I V : Type} {B : Blocks I} (E : EchoPatch B)

def EchoPatch.Image (w : ℕ) (x y : Point) : Prop :=
  E.lo+w ≤ x.block ∧ x.block+w < E.hi ∧
  x.index ∈ B.cells E.src x.block ∧
  y.block = E.shift+x.block ∧ y.index = E.send x.index

def EchoPatch.Moves (w : ℕ) (a : Atom B V) : Prop :=
  ∀ ρ σ, (∀ v ∈ a.vars, E.Image w (ρ v) (σ v)) →
    a.test E.src ρ = a.test E.dst σ

def EchoPatch.MovesLits (w : ℕ) (L : List (Lit B V)) : Prop :=
  ∀ a ∈ L, E.Moves w a.atom

theorem EchoPatch.weaken {w u : ℕ} (le : w ≤ u) {x y : Point}
    (h : E.Image u x y) : E.Image w x y := by
  obtain ⟨lo,hi,rest⟩ := h
  exact ⟨by omega,by omega,rest⟩

theorem EchoPatch.moves_mono {w u : ℕ} (le : w ≤ u) {a : Atom B V}
    (move : E.Moves w a) : E.Moves u a := by
  intro ρ σ h
  exact move ρ σ (fun v hv => E.weaken le (h v hv))

theorem EchoPatch.lower {w : ℕ} {a : Lit B (Option V)}
    (none_out : none ∉ a.atom.vars) (move : E.Moves w a.atom) :
    E.Moves w (a.lower none_out).atom := by
  intro ρ σ h
  apply move (push Lit.dummy ρ) (push Lit.dummy σ)
  rintro (_ | v) hv
  · exact (none_out hv).elim
  · exact h v ((a.mem_free v).mpr hv)

theorem EchoPatch.search {w : ℕ} {L : Inner B V}
    (moves : E.MovesLits w L) (r k : ℕ) (ρ σ : V → Point)
    (lo : E.lo+w ≤ k) (hi : k+w < E.hi)
    (images : ∀ v ∈ support L, E.Image w (ρ v) (σ v)) :
    L.search r E.src k ρ = L.search r E.dst (E.shift+k) σ := by
  have tests (n : ℕ) (hn : n ∈ B.cells E.src k) :
      Local.All L E.src (push ⟨k,n⟩ ρ) ↔
        Local.All L E.dst (push ⟨E.shift+k,E.send n⟩ σ) := by
    unfold Local.All Lit.ok
    apply forall_congr'
    intro a
    apply forall_congr'
    intro ha
    have eq := moves a ha (push ⟨k,n⟩ ρ) (push ⟨E.shift+k,E.send n⟩ σ)
      (by
        rintro (_ | v) hv
        · exact ⟨lo,hi,hn,rfl,rfl⟩
        · exact images v (L.active a ha v hv))
    rw [eq]
  rw [Bool.eq_iff_iff,Inner.search_iff,Inner.search_iff,
    E.cells k (by omega) (by omega)]
  apply and_congr
  · unfold Close
    apply forall_congr'
    intro v
    apply forall_congr'
    intro hv
    have eq := (images v hv).2.2.2.1
    unfold Near pos
    rw [eq]
    omega
  · constructor
    · rintro ⟨n,hn,ok⟩
      exact ⟨E.send n,List.mem_map.mpr ⟨n,hn,rfl⟩,(tests n hn).mp ok⟩
    · rintro ⟨m,hm,ok⟩
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
      exact ⟨n,hn,(tests n hn).mpr ok⟩

theorem EchoPatch.color {w : ℕ} {L : Inner B V}
    (moves : E.MovesLits w L) (r : ℕ) (empty : support L = [])
    (k : ℕ) (lo : E.lo+w ≤ k) (hi : k+w < E.hi) :
    (L.color r empty).bit E.src k =
      (L.color r empty).bit E.dst (E.shift+k) := by
  exact E.search moves r k (fun _ => Lit.dummy) (fun _ => Lit.dummy)
    lo hi (by simp [empty])

theorem EchoPatch.project {w : ℕ} {L : Inner B V}
    (moves : E.MovesLits w L) (r : ℕ) (a : V) (ha : a ∈ support L)
    (o : Offset r) : E.Moves (w+r) (L.project r a ha o) := by
  intro ρ σ images
  obtain ⟨lo,hi,_,eq,_⟩ := images a ha
  have steps := o.steps.isLt
  have bounds : E.lo+w ≤ o.target (ρ a).block ∧
      o.target (ρ a).block+w < E.hi ∧
      o.target (σ a).block = E.shift + o.target (ρ a).block := by
    unfold Offset.target
    split <;> omega
  change L.search r E.src (o.target (ρ a).block) ρ =
    L.search r E.dst (o.target (σ a).block) σ
  rw [bounds.2.2]
  exact E.search moves r _ ρ σ bounds.1 bounds.2.1
    (fun v hv => E.weaken (Nat.le_add_right w r) (images v hv))

end
end FixedQuery.Astra
