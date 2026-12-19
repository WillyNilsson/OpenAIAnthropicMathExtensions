import Extensions.Astra0092

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def echoWidth (C H : ℕ) := (C+1)*(4*(H+1)+2)

theorem echoBudget_dyadic (C H k i m : ℕ) (hm : m ≤ 2^i) :
    echoBudget C H k m ≤ (echoWidth C H*(i+k+1))^k := by
  induction k generalizing i m with
  | zero => simp [echoBudget]
  | succ k ih =>
    have up : m+1 ≤ 2^(i+1) := by
      rw [pow_succ]
      have := echoTwoPow i
      omega
    let P := (echoWidth C H*(i+(k+1)+1))^k
    have prev : echoBudget C H k (m+1) ≤ P := by
      have e := ih (i+1) (m+1) up
      rw [show i+1+k+1 = i+(k+1)+1 by omega] at e
      exact e
    have pos : 1 ≤ P := by
      apply Nat.pow_pos
      unfold echoWidth
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have cap : echoBudget C H k (m+1)+4*(H+1)+1 ≤ P*(4*(H+1)+2) := by
      have e := Nat.mul_le_mul_right (4*(H+1)+1) pos
      rw [Nat.one_mul] at e
      rw [Nat.mul_succ P (4*(H+1)+1)]
      omega
    have bits : echoBits m ≤ i := Nat.find_min' (echoBits_exists m) hm
    rw [echoBudget]
    unfold echoLift
    calc
      _ ≤ (C+1)*(echoBudget C H k (m+1)+4*(H+1)+1)*(i+(k+1)+1) := by
        apply max_le
        · rw [Nat.mul_succ,Nat.succ_mul C]
          omega
        · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ C))
            (by omega)
      _ ≤ (C+1)*(P*(4*(H+1)+2))*(i+(k+1)+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)
      _ = _ := by
        rw [pow_succ (echoWidth C H*(i+(k+1)+1)) k]
        change _ = P*((C+1)*(4*(H+1)+2)*(i+(k+1)+1))
        ac_rfl

def echoShrinkAt (C H k B : ℕ) :=
  2^((k+1)*(2*((echoWidth C H*(2*k+3))^k+B)))

theorem echoShrinkAt_spec (C H k B m : ℕ) (hm : echoShrinkAt C H k B ≤ m) :
    2*(echoBudget C H k m+B) < m := by
  let U := (echoWidth C H*(2*k+3))^k
  let S := 2*(U+B)
  obtain ⟨i,hi,lo,up⟩ := echoDyadic m ((k+1)*S) hm
  let q := i/(k+1)
  have hq : S ≤ q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mpr
    rw [Nat.mul_comm]
    exact hi
  have mid : i < (k+1)*(q+1) := by
    have e : i % (k+1)+(k+1)*q = i := Nat.mod_add_div i _
    have r := Nat.mod_lt i (by omega : 0 < k+1)
    rw [Nat.mul_succ]
    omega
  have base : i+1+k+1 ≤ (2*k+3)*2^q := by
    apply le_trans _ (Nat.mul_le_mul_left _ (echoTwoPow q))
    have grow := Nat.mul_le_mul_right q (by omega : k+1 ≤ 2*k+3)
    rw [Nat.mul_succ] at mid ⊢
    omega
  have cap : echoBudget C H k m ≤ U*2^(q*k) := by
    apply (echoBudget_dyadic C H k (i+1) m up.le).trans
    unfold U
    rw [pow_mul,← mul_pow,Nat.mul_assoc (echoWidth C H)]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ base) k
  have hp : 1 ≤ (2 : ℕ)^(q*k) := Nat.pow_pos (by decide)
  calc
    _ ≤ S*2^(q*k) := by
      unfold S
      rw [Nat.mul_assoc 2,Nat.add_mul]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add cap
        (by simpa using Nat.mul_le_mul_left B hp))
    _ < 2^q*2^(q*k) :=
      Nat.mul_lt_mul_of_pos_right (by have := echoTwoPow q; omega) hp
    _ = 2^(q*(k+1)) := by
      rw [← pow_add,Nat.mul_succ,Nat.add_comm q]
    _ ≤ 2^i := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self i (k+1))
    _ ≤ m := lo

theorem EchoSlotLoss.toPair {L : ℕ → ℕ} {a b H k s : ℕ}
    (loss : EchoSlotLoss L a b H (k+k) s) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    EchoPairLoss L a b H k s := by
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

def echoRadius (a b C H k K : ℕ) :=
  echoShrinkAt (max (C+1) (2*a*b+1)) H (k+k) (echoBar a K 0) + (k+k)

theorem echoRadius_spec {a b C : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n)
    (near : EchoNearBound a b C) (H k K : ℕ) :
    let D := max (C+1) (2*a*b+1)
    let L := echoBudget D H (k+k)
    let N := echoRadius a b C H k K
    0 < N ∧ EchoLoss L ∧ EchoPairLoss L a b H k N ∧
    ∀ R ≥ N, (∀ t ≤ R, EchoPowerCut a b H k K R t) ∧
      ∀ t, EchoPowerCut a b H k K R t ↔ EchoWindowCut a b H k K R t := by
  intro D L N
  have f : EchoFormBound a b D := by
    intro m n d hm u v hu hv bin ne
    apply (echoNearBound_form ha hb near m n d hm u v hu hv bin ne).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))))
  have z : EchoZeroBound a b D := by
    intro m d u v hu hv bin eq
    exact (echoZeroBound ha hb ind m d u v hu hv bin eq).trans
      (Nat.mul_le_mul_right _ (le_max_right _ _))
  let s := echoShrinkAt D H (k+k) (echoBar a K 0)
  have hs : 0 < s := by
    unfold s echoShrinkAt
    exact Nat.pow_pos (by decide)
  have eq : N = s+(k+k) := rfl
  have small := echoShrinkAt_spec D H (k+k) (echoBar a K 0)
  obtain ⟨hl,slots⟩ := echoBudget_spec ha hb f z H (k+k)
  have loss : EchoPairLoss L a b H k N := by
    rw [eq]
    exact (slots s (fun m hm => by have := small m hm; omega)).toPair ha hb
  refine ⟨by omega,hl,loss,?_⟩
  intro R hR
  apply loss.search ha hb hR
  intro m hm
  exact small m (show s ≤ m by omega)

end
end FixedQuery.Astra
