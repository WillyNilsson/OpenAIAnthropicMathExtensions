import Extensions.Astra0091

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {a b H k K R s : ℕ} {L : ℕ → ℕ}

theorem EchoSums.windowOfBound {p X Y : ℕ} {z : ℤ}
    (h : EchoSums k (EchoPower p X H) z)
    (hp : 2 ≤ p) (bound : z.natAbs ≤ Y) :
    EchoSums k (EchoPowerWindow p X H ((H+1)^k*Y)) z := by
  obtain ⟨l,hl,ok,eq⟩ := h.powerCap hp
  refine ⟨l,hl,?_,eq⟩
  intro x hx
  obtain ⟨d,i,hd,lo,hi,e⟩ := ok x hx
  exact ⟨d,i,hd,lo,hi.trans (Nat.mul_le_mul_left _ bound),e⟩

theorem EchoSums.forgetWindow {p X Y : ℕ} {z : ℤ}
    (h : EchoSums k (EchoPowerWindow p X H Y) z) :
    EchoSums k (EchoPower p X H) z := by
  obtain ⟨l,hl,ok,eq⟩ := h
  refine ⟨l,hl,?_,eq⟩
  intro x hx
  obtain ⟨d,i,hd,lo,_,e⟩ := ok x hx
  exact ⟨d,i,hd,lo,e⟩

def EchoWindowHigh (a b H k R t : ℕ) (u v : ℤ) : Prop :=
  EchoSums k (EchoPowerWindow a (a^(t+R)) H ((H+1)^k*a^(2*t))) u ∧
  EchoSums k (EchoPowerWindow b (a^(t+R)) H ((H+1)^k*a^(2*t))) v

def EchoWindowCut (a b H k K R t : ℕ) : Prop :=
  EchoGood a K t (EchoWindowHigh a b H k R t)

theorem EchoPairLoss.badWindow (loss : EchoPairLoss L a b H k s)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (late : s ≤ R)
    (small : ∀ m ≥ R, 2*(L m+echoBar a K 0) < m)
    {t : ℕ} {u v : ℤ} (high : EchoHigh a b H k (t+R) u v)
    (bad : ¬ EchoSafe a K t (u+v)) :
    R < t ∧ EchoWindowHigh a b H k R t u v := by
  have nz : u+v ≠ 0 := fun eq => bad (Or.inl eq)
  have floor : a^(t+R) ≤ max u.natAbs v.natAbs := by
    rcases high.1.lower ha with zu | lu
    · rcases high.2.lower hb with zv | lv
      · exact (nz (by rw [zu,zv,add_zero])).elim
      · exact lv.trans (le_max_right _ _)
    · exact lu.trans (le_max_left _ _)
  have pos : 0 < max u.natAbs v.natAbs :=
    (Nat.pow_pos (by omega : 0 < a)).trans_le floor
  obtain ⟨m,bin⟩ := echoBin_exists ha pos
  have start : t+R ≤ m := by
    by_contra no
    exact bin.2.not_ge ((Nat.pow_le_pow_right (by omega : 0 < a)
      (by omega : m+1 ≤ t+R)).trans floor)
  have mag : (u+v).natAbs ≤ echoBar a K t := by
    have le : (a+1)*(u+v).natAbs ≤ echoBar a K t :=
      Nat.le_of_not_gt (fun gt => bad (Or.inr gt))
    rw [Nat.succ_mul] at le
    omega
  have scale : (u+v).natAbs ≤ a^(echoBar a K 0)*a^t := by
    have eq := echoBar_add a K 0 t
    rw [Nat.zero_add] at eq
    apply mag.trans
    rw [eq]
    exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans
      ((echoTwoPow _).trans (Nat.pow_le_pow_left ha _)))
  have cap := echoTopCap (L := L) ha
    (loss (t+R) (by omega) u v high m bin) scale
  have shrink := small m (by omega)
  have stop : m+1 ≤ 2*t := by omega
  have bound : max u.natAbs v.natAbs ≤ a^(2*t) :=
    bin.2.le.trans (Nat.pow_le_pow_right (by omega) stop)
  exact ⟨by omega,
    high.1.windowOfBound ha ((le_max_left _ _).trans bound),
    high.2.windowOfBound hb ((le_max_right _ _).trans bound)⟩

theorem EchoPairLoss.search (loss : EchoPairLoss L a b H k s)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (late : s ≤ R)
    (small : ∀ m ≥ R, 2*(L m+echoBar a K 0) < m) :
    (∀ t ≤ R, EchoPowerCut a b H k K R t) ∧
    ∀ t, EchoPowerCut a b H k K R t ↔ EchoWindowCut a b H k K R t := by
  constructor
  · intro t ht u v high
    by_contra bad
    exact ht.not_gt (loss.badWindow ha hb late small high bad).1
  · intro t
    constructor
    · intro good u v win
      exact good u v ⟨win.1.forgetWindow,win.2.forgetWindow⟩
    · intro good u v high
      by_contra bad
      exact bad (good u v (loss.badWindow ha hb late small high bad).2)

theorem EchoLoss.powerCutSeed (hl : EchoLoss L)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (loss : EchoPairLoss L a b H k s)
    (K : ℕ) :
    ∃ N, ∀ R ≥ N, 0 < R ∧ s ≤ R ∧
      (∀ t ≤ R, EchoPowerCut a b H k K R t) ∧
      ∀ t, EchoPowerCut a b H k K R t ↔ EchoWindowCut a b H k K R t := by
  obtain ⟨n,small⟩ := hl.shrink (echoBar a K 0)
  refine ⟨s+n+1,?_⟩
  intro R hR
  exact ⟨by omega,by omega,loss.search ha hb (by omega)
    (fun m hm => small m (by omega))⟩

theorem echoPowerCutSeed_of_near {C : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n)
    (near : EchoNearBound a b C) (H k K : ℕ) :
    ∃ N, ∀ R ≥ N,
      (∀ t ≤ R, EchoPowerCut a b H k K R t) ∧
      ∀ t, EchoPowerCut a b H k K R t ↔ EchoWindowCut a b H k K R t := by
  obtain ⟨hl,s,loss⟩ := echoPairLoss_of_near ha hb ind near H k
  obtain ⟨N,seed⟩ := hl.powerCutSeed ha hb loss K
  exact ⟨N,fun R hR => (seed R hR).2.2⟩

end
end FixedQuery.Astra
