import Extensions.Paths
import Extensions.Bands

/-! A purely arithmetic target for synchronized powers. Each variable
has one rate and is confined by finitely many monotone inequalities.
No quantified test or formula occurs in the hypotheses. -/
namespace Extensions.SparseRows
open Paths Windows Bands Filter
open scoped Classical

variable {L : Filter Move} {I : Type} {u : ℕ → ℕ}

def Fits (w : I → Finset (Cell L)) (s : I → ℤ) (x : ℕ) (v : I → ℕ) :=
  ∀ᶠ h in L, ∀ i, near (w i) (x+h 0) (v i+h (s i))

structure Cover (u : ℕ → ℕ) (a : Returns L) (K : ℕ) (l : Row I)
    (w : I → Finset (Cell L)) (s : I → ℤ) where
  Hue : Type
  finite : Finite Hue
  color : ℕ → (I → ℕ) → Hue
  band : Hue → Band
  r : Finset (Cell L)
  start : ℕ
  stable : ∀ x v, start ≤ x → Fits w s x v → ∀ j, ∀ᶠ h in L,
    color (x+h j) (fun i => v i+h (j+s i)) = color x v
  sign : ∀ x v y z, start ≤ x → start ≤ y → Fits w s x v → Fits w s y z →
    color x v = color y z → Anchors.Agree (total u v l) (total u z l)
  fit : ∀ x v, start ≤ x → Fits w s x v → total u v l ≠ 0 →
    (band (color x v)).lo x ≤ (total u v l).natAbs ∧
    (total u v l).natAbs ≤ (band (color x v)).hi x
  exclude : ∀ x v, start ≤ x → Fits w s x v → total u v l ≠ 0 → ∀ t ≥ start,
    ∀ b, Remote u (system a) r K t b →
    b.natAbs < (band (color x v)).lo t ∨ (band (color x v)).hi t < b.natAbs

def Sparse (u : ℕ → ℕ) (a : Returns L) :=
  ∀ {I : Type} [Finite I] (K : ℕ) (l : Row I) (w : I → Finset (Cell L)) (s : I → ℤ),
    Nonempty (Cover u a K l w s)

theorem rows {X : Type} {a : Returns L} {S : Scene X} (e : Admissible (system a) S)
    (b : Sparse u a) (K : ℕ) [Finite I] (l : Row I) (v : X → I → ℕ)
    (g : ∀ i, Mobile (system a) S (fun x => v x i)) :
    Nonempty (Separation u (system a) S K (fun x => total u (v x) l)) := by
  choose w hw using fun i => (g i).close
  choose s hs using fun i => (g i).speed
  choose N h using fun i => hs i
  obtain ⟨m,d⟩ := (Set.finite_range N).bddAbove
  obtain ⟨n,k⟩ := e.base
  obtain ⟨t,c⟩ := e.stable
  obtain ⟨r⟩ := b K l w s
  let B := m+n+t+r.start
  have move (x) (hx : S.live x) (q : B ≤ S.center x) (j) :
      ∀ᶠ h in L, v (S.move x j h) = fun i => v x i + h (j+s i) := by
    simp only [funext_iff,eventually_all]
    exact fun i => h i x hx ((d (Set.mem_range_self i)).trans (by unfold B at q; omega)) j
  have fit (x) (hx : S.live x) (q : B ≤ S.center x) : Fits w s (S.center x) (v x) := by
    have l := move x hx q 0
    unfold B at q
    unfold Fits
    have o : ∀ᶠ h in L, S.live (S.move x 0 h) := c x hx (by omega) 0
    have p : ∀ᶠ h in L, S.center (S.move x 0 h) = S.center x+h (0+0) := k x hx (by omega) 0
    filter_upwards [l,o,p] with z eq u f
    intro i
    have g : near (w i) (S.center (S.move x 0 z)) (v (S.move x 0 z) i) := hw i _ u
    simpa only [eq,f,zero_add] using g
  have sm : r.start ≤ B := by unfold B; omega
  have st : Straight L X r.Hue S (fun x => r.color (S.center x) (v x)) := by
    refine ⟨B,fun x hx q j => ?_⟩
    have p : ∀ᶠ h in L, S.center (S.move x j h) = S.center x+h (j+0) :=
      k x hx (by unfold B at q; omega) j
    filter_upwards [p,move x hx q j,r.stable _ _ (sm.trans q) (fit x hx q) j] with z f g u
    rw [f,add_zero,g,u]
  exact ⟨⟨⟨r.Hue,r.finite,_,st⟩,r.band,r.r,B,
    fun x y hx hy q p => r.sign _ _ _ _ (sm.trans q) (sm.trans p) (fit x hx q) (fit y hy p),
    fun x hx q => r.fit _ _ (sm.trans q) (fit x hx q),
    fun x hx q h t j => r.exclude _ _ (sm.trans q) (fit x hx q) h t (sm.trans j)⟩⟩

theorem bands {a : Returns L} (b : Sparse u a) : HasBands u (system a) := by
  intro X S e K l g
  let I := {p // p ∈ l}
  let v (x : X) (p : I) := p.val.2 x
  let m : Row I := l.attach.map fun i => (i.val.1,i)
  have f : Finite I := (List.finite_toSet l).to_subtype
  have eq : (fun x => total u (fun f => f x) l) = (fun x => total u (v x) m) := by
    funext x
    simp [total,v,m,Function.comp_def]
    rw [← List.attach_map_val]
  rw [eq]
  exact rows e b K m v fun i => g i.val i.property

end Extensions.SparseRows
