import Extensions.Astra0088

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem echoBits_exists (m : ℕ) : ∃ i : ℕ, m ≤ 2^i :=
  ⟨m,(Nat.le_succ m).trans (echoTwoPow m)⟩

def echoBits (m : ℕ) := Nat.find (echoBits_exists m)

theorem echoBits_spec (m : ℕ) : m ≤ 2^(echoBits m) :=
  Nat.find_spec (echoBits_exists m)

theorem echoBits_mono : Monotone echoBits := by
  intro x y h
  exact Nat.find_min' (echoBits_exists x) (h.trans (echoBits_spec y))

def echoLift (C H : ℕ) (L : ℕ → ℕ) (m : ℕ) :=
  max (L (m+1)+1) (C*(L (m+1)+4*(H+1)+1)*(echoBits m+1))

theorem EchoLoss.lift {L : ℕ → ℕ} (hl : EchoLoss L) (C H : ℕ) :
    EchoLoss (echoLift C H L) := by
  constructor
  · intro x y h
    have inc : L (x+1) ≤ L (y+1) :=
      hl.mono (Nat.add_le_add h le_rfl)
    have bits : echoBits x ≤ echoBits y := echoBits_mono h
    unfold echoLift
    exact max_le_max
      (Nat.succ_le_succ inc)
      (Nat.mul_le_mul
        (Nat.mul_le_mul_left C
          (Nat.succ_le_succ (Nat.add_le_add inc le_rfl)))
        (Nat.succ_le_succ bits))
  · obtain ⟨A,k,bound⟩ := hl.dyadic
    let D := A*2^k+(4*(H+1)+1)
    refine ⟨(C+1)*D,k+1,?_⟩
    intro i
    have up : 2^i+1 ≤ (2 : ℕ)^(i+1) := by
      rw [pow_succ]
      have := echoTwoPow i
      omega
    have base : L (2^i+1) ≤ A*2^k*(i+1)^k := by
      rw [Nat.mul_assoc A,← mul_pow]
      exact ((hl.mono up).trans (bound (i+1))).trans
        (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) k))
    have one : 1 ≤ (i+1)^k := Nat.pow_pos (by omega)
    have pad : 4*(H+1)+1 ≤ (4*(H+1)+1)*(i+1)^k := by
      simpa using Nat.mul_le_mul_left (4*(H+1)+1) one
    have cap : L (2^i+1)+4*(H+1)+1 ≤ D*(i+1)^k := by
      unfold D
      rw [Nat.add_mul (A*2^k)]
      omega
    have bits : echoBits (2^i) ≤ i :=
      Nat.find_min' (echoBits_exists (2^i)) le_rfl
    unfold echoLift
    apply le_trans (b := (C+1)*(L (2^i+1)+4*(H+1)+1)*(i+1))
    · apply max_le
      · rw [Nat.mul_succ,Nat.succ_mul C]
        omega
      · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ C))
          (Nat.succ_le_succ bits)
    · rw [pow_succ (i+1) k,← Nat.mul_assoc ((C+1)*D),Nat.mul_assoc (C+1) D]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)

def EchoFormBound (a b C : ℕ) : Prop :=
  ∀ m n d : ℕ, m ≤ 2^n → ∀ u v,
    EchoShortFactor a (a^d) u → EchoShortFactor b (a^d) v →
    EchoBin a m (max u.natAbs v.natAbs) → u+v ≠ 0 →
      max u.natAbs v.natAbs ≤ (u+v).natAbs*a^(C*(d+1)*(n+1))

def EchoZeroBound (a b C : ℕ) : Prop :=
  ∀ m d : ℕ, ∀ u v,
    EchoShortFactor a (a^d) u → EchoShortFactor b (a^d) v →
    EchoBin a m (max u.natAbs v.natAbs) → u+v = 0 →
      m ≤ C*(d+1)

def echoBudget (C H : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | k+1 => echoLift C H (echoBudget C H k)

variable {a b C : ℕ}

theorem echoBudget_spec (ha : 2 ≤ a) (hb : 2 ≤ b)
    (form : EchoFormBound a b C) (zero : EchoZeroBound a b C)
    (H k : ℕ) :
    EchoLoss (echoBudget C H k) ∧
    ∀ s, (∀ m ≥ s, echoBudget C H k m < m) →
      EchoSlotLoss (echoBudget C H k) a b H k (s+k) := by
  induction k with
  | zero =>
    rw [echoBudget]
    refine ⟨⟨by intro x y _; exact le_rfl,0,0,fun _ => by simp⟩,?_⟩
    intro s _ X i j hij u v hu _ m _ _
    obtain ⟨l,hl,_,rfl⟩ := hu
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp
  | succ k ih =>
    rw [echoBudget]
    let L := echoBudget C H k
    refine ⟨ih.1.lift C H,?_⟩
    intro s late
    have old : EchoSlotLoss L a b H k (s+k) := by
      apply ih.2
      intro m hm
      have inc : L m ≤ L (m+1) := ih.1.mono (Nat.le_succ m)
      have cut : L (m+1)+1 < m :=
        lt_of_le_of_lt (le_max_left _ _) (late m hm)
      change L m < m
      omega
    rw [show s+(k+1) = max (s+k+1) s by omega]
    refine old.step (t := s)
      (F := fun m => C*(L (m+1)+4*(H+1)+1)*(echoBits m+1)) ih.1 ha hb ?_
    intro m hm u v hu hv bin
    let d := L (m+1)+4*(H+1)
    have inc : 4*(H+1)*a^(L (m+1)) ≤ a^d := by
      unfold d
      rw [pow_add,Nat.mul_comm (4*(H+1))]
      exact Nat.mul_le_mul_left _ ((Nat.le_succ _).trans
        ((echoTwoPow _).trans (Nat.pow_le_pow_left ha _)))
    have widen (p : ℕ) (z : ℤ)
        (h : EchoShortFactor p (4*(H+1)*a^(L (m+1))) z) :
        EchoShortFactor p (a^d) z := by
      obtain ⟨i,c,hc,eq⟩ := h
      exact ⟨i,c,hc.trans inc,eq⟩
    have fu := widen a u hu
    have fv := widen b v hv
    apply form m (echoBits m) d (echoBits_spec m) u v fu fv bin
    intro eq
    have bound := zero m d u v fu fv bin eq
    have cut : C*(d+1)*(echoBits m+1) < m :=
      lt_of_le_of_lt (le_max_right _ _) (late m hm)
    rw [Nat.mul_succ] at cut
    omega

theorem EchoSums.lower {p X H k : ℕ} {z : ℤ}
    (h : EchoSums k (EchoPower p X H) z) (hp : 2 ≤ p) :
    z = 0 ∨ X ≤ z.natAbs := by
  by_cases hz : z = 0
  · exact Or.inl hz
  obtain ⟨i,d,_,eq,cap⟩ := h.factor hp
  have pos : 1 ≤ d.natAbs := by
    by_contra bad
    have e : d = 0 := by omega
    rw [e,zero_mul] at eq
    exact hz eq
  exact Or.inr ((show X ≤ d.natAbs*X by
    simpa using Nat.mul_le_mul_right X pos).trans cap)

theorem echoPairLoss_of_bounds (ha : 2 ≤ a) (hb : 2 ≤ b)
    (form : EchoFormBound a b C) (zero : EchoZeroBound a b C)
    (H k : ℕ) :
    EchoLoss (echoBudget C H (k+k)) ∧
    ∃ s, EchoPairLoss (echoBudget C H (k+k)) a b H k s := by
  obtain ⟨hl,slots⟩ := echoBudget_spec ha hb form zero H (k+k)
  obtain ⟨s,small⟩ := hl.shrink 0
  have loss := slots s (fun m hm => by have := small m hm; omega)
  refine ⟨hl,s+(k+k),?_⟩
  intro t ht u v high m bin
  have floor : a^t ≤ max u.natAbs v.natAbs := by
    rcases high.1.lower ha with zu | lu
    · rcases high.2.lower hb with zv | lv
      · have pos : 0 < a^m := Nat.pow_pos (by omega)
        have := bin.1
        omega
      · exact lv.trans (le_max_right _ _)
    · exact lu.trans (le_max_left _ _)
  have late : t ≤ m := by
    by_contra bad
    exact bin.2.not_ge ((Nat.pow_le_pow_right (by omega : 0 < a)
      (by omega : m+1 ≤ t)).trans floor)
  exact bin.1.trans (loss (a^t) k k le_rfl u v high.1 high.2 m (ht.trans late) bin)

end
end FixedQuery.Astra
