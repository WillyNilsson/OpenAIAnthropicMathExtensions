import Extensions.Astra0104

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Local

variable {I V : Type} {B : Blocks I}
variable {a b C H k K R P D s t r h j : ℕ} {p : ℕ → ℕ}

theorem echoTaggedCells_mem (ha : 2 ≤ a) (hb : 2 ≤ b) (x y n : ℕ) :
    n ∈ echoTaggedCells a b x y ↔
      (n.unpair.1 = 0 ∧ EchoSlice a a x y n.unpair.2) ∨
      (n.unpair.1 = 1 ∧ EchoSlice a b x y n.unpair.2) := by
  rw [echoTaggedCells,List.mem_append,List.mem_map,List.mem_map]
  apply or_congr
  · constructor
    · rintro ⟨m,hm,rfl⟩
      rw [Nat.unpair_pair]
      exact ⟨rfl,(echoExponentList_mem ha).mp hm⟩
    · rintro ⟨tag,mem⟩
      exact ⟨n.unpair.2,(echoExponentList_mem ha).mpr mem,
        by rw [← tag,Nat.pair_unpair]⟩
  · constructor
    · rintro ⟨m,hm,rfl⟩
      rw [Nat.unpair_pair]
      exact ⟨rfl,(echoExponentList_mem hb).mp hm⟩
    · rintro ⟨tag,mem⟩
      exact ⟨n.unpair.2,(echoExponentList_mem hb).mpr mem,
        by rw [← tag,Nat.pair_unpair]⟩

def echoTaggedPower (a b n : ℕ) : ℕ :=
  if n.unpair.1 = 0 then a^n.unpair.2 else b^n.unpair.2

theorem EchoBlockCopy.tagRead (copy : EchoBlockCopy a b H k D p s t r h j)
    (ha : 2 ≤ a) (hb : 2 ≤ b) {i n : ℕ} (si : s ≤ i) (it : i < t)
    (mem : n ∈ echoTaggedCells a b (p i) (p (i+1)))
    {d : ℕ} (hd : 0 < d) (le : d ≤ D) :
    (echoTagMove h j n).unpair.1 = n.unpair.1 ∧
      echoTaggedPower a b (echoTagMove h j n) % d =
        echoTaggedPower a b n % d := by
  refine ⟨by simp [echoTagMove],?_⟩
  rcases (echoTaggedCells_mem ha hb _ _ _).mp mem with
    ⟨tag,hit⟩ | ⟨tag,hit⟩
  · simpa [echoTaggedPower,echoTagMove,tag] using
      (copy.first i (i+1) si (Nat.le_succ _) it).residues n.unpair.2 hit d hd le
  · simpa [echoTaggedPower,echoTagMove,tag] using
      (copy.second i (i+1) si (Nat.le_succ _) it).residues n.unpair.2 hit d hd le

def EchoBaseCells (B : Blocks I) (a b : ℕ) (p : ℕ → ℕ) (s : ℕ) : Prop :=
  ∀ i, s ≤ i → B.cells B.base i = echoTaggedCells a b (p i) (p (i+1))

theorem EchoBaseCells.tail (cells : EchoBaseCells B a b p s)
    {u : ℕ} (su : s ≤ u) : EchoBaseCells B a b p u :=
  fun i ui => cells i (su.trans ui)

def EchoBlockCopy.patch (copy : EchoBlockCopy a b H k D p s t r h j)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (cells : EchoBaseCells B a b p s) :
    EchoPatch B where
  src := B.base
  dst := B.base
  lo := s
  hi := t
  shift := r
  send := echoTagMove h j
  cells := by
    intro i si it
    rw [cells (r+i) (by omega),cells i si]
    exact copy.tagCells ha hb i si it

def EchoPatchSafe (H k D : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (cells : EchoBaseCells B a b p s) (f : Formula B V) : Prop :=
  ∀ i u r h j, ∀ si : s ≤ i, ∀ copy : EchoBlockCopy a b H k D p i u r h j,
    (copy.patch ha hb (cells.tail si)).Preserves f

theorem EchoPatchSafe.letter (ha : 2 ≤ a) (hb : 2 ≤ b)
    {cells : EchoBaseCells B a b p s} {f : Formula B Empty}
    (safe : EchoPatchSafe H k D ha hb cells f)
    {i : ℕ} (si : s ≤ i)
    (copy : EchoBlockCopy a b H k D p i
      (i+((compile f).height+(compile f).height+1)) r h j) :
    (compile f).word B.base (r+i+(compile f).height) =
      (compile f).word B.base (i+(compile f).height) := by
  let E := copy.patch ha hb (cells.tail si)
  have move : E.Preserves f := safe i _ r h j si copy
  have hi : i+(compile f).height+(compile f).height <
      i+((compile f).height+(compile f).height+1) := by omega
  have eq := E.compile_word move (i+(compile f).height) le_rfl hi
  rw [Nat.add_assoc r i]
  exact eq.symm

theorem EchoPartition.compiled_recurrent (e : EchoPartition a b H k K R P p)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n)
    (near : EchoNearBound a b C)
    (hr : echoRadius a b C H k K ≤ R) (hp : 0 < P)
    (late : R ≤ p s) (la : a*D ≤ p s) (lb : b*D ≤ p s)
    {cells : EchoBaseCells B a b p s} {f : Formula B Empty}
    (safe : EchoPatchSafe H k D ha hb cells f)
    (x : I) (u : ℕ) (su : s ≤ u) :
    EchoWord (fun n => (compile f).word x (u+(compile f).height+n)) := by
  let c := compile f
  let m := B.start x+u
  have sm : s ≤ m := su.trans (Nat.le_add_left _ _)
  have larger := e.mono.monotone sm
  let w : ℕ → Fin c.size → Bool := fun i => c.word B.base (i+c.height)
  have recu : EchoWord (fun n => w (m+n)) := by
    refine e.recurrent ha hb ind near hr hp (late.trans larger)
      (la.trans larger) (lb.trans larger) (c.height+c.height+1) w ?_
    intro i r h j mi copy
    exact EchoPatchSafe.letter ha hb safe (sm.trans mi) copy
  have eq : (fun n => c.word x (u+c.height+n)) = (fun n => w (m+n)) := by
    funext n z
    have le : (c.colors z).height ≤ c.height :=
      bound_ge (fun y => (c.colors y).height) _ z (List.mem_finRange z)
    change (c.colors z).bit x (u+c.height+n) =
      (c.colors z).bit B.base (m+n+c.height)
    apply (c.colors z).stable
    · omega
    · omega
    · rw [B.base_zero]
      unfold m
      omega
  change EchoWord (fun n => c.word x (u+c.height+n))
  rw [eq]
  exact recu

end
end FixedQuery.Astra
