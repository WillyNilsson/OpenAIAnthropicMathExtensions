import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# The quantitative grid for the real observation labels

These are the manuscript's actual half-integer-square nodes and natural
multiplicities.  The geometry is independent of the number of nodes; the
moment construction uses `m = k - 1`.  In particular every denominator used
by the later flow is nonzero throughout the literal closed box.
-/

open Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationLabelGrid

variable {m : ℕ}

/-- Nodes are numbered from one, while their finite type starts at zero. -/
def nodeNumber (i : Fin m) : ℝ := ((i.val + 1 : ℕ) : ℝ)

def rho : ℝ := 1 / 64

def scale (k : ℕ) (δ : ℝ) : ℝ := δ / (4 * (k : ℝ) ^ 3)

def nodeMultiplicity (k : ℕ) (i : Fin m) : ℕ :=
  ⌈(k : ℝ) ^ 3 / (nodeNumber i ^ 3 * Real.sqrt (nodeNumber i))⌉₊

def addedMultiplicity (k : ℕ) (δ : ℝ) : ℕ :=
  ⌈65536 * (k : ℝ) ^ 3 / δ ^ 2⌉₊

def endTime (k : ℕ) (δ : ℝ) : ℝ := 1 / (addedMultiplicity k δ : ℝ)

def baseNode (h : ℝ) (i : Fin m) : ℝ := h * (nodeNumber i - 1 / 2) ^ 2

def affineNode (h : ℝ) (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  baseNode h i + h * Real.sqrt (nodeNumber i) * z i

def NodeBox (h : ℝ) (y : Fin m → ℝ) : Prop :=
  ∀ i, |y i - baseNode h i| ≤ rho * h * Real.sqrt (nodeNumber i)

/-- The literal Lagrange coefficient occurring in the moving-node equations. -/
def coefficient (t : ℝ) (y : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∏ j ∈ univ.erase i, (t - y j) / (y i - y j)

@[simp] theorem rho_pos : 0 < rho := by norm_num [rho]

theorem one_le_nodeNumber (i : Fin m) : 1 ≤ nodeNumber i := by
  simp only [nodeNumber, Nat.cast_add, Nat.cast_one]
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem nodeNumber_pos (i : Fin m) : 0 < nodeNumber i :=
  lt_of_lt_of_le zero_lt_one (one_le_nodeNumber i)

theorem nodeNumber_le (i : Fin m) : nodeNumber i ≤ m := by
  dsimp [nodeNumber]
  exact_mod_cast Nat.succ_le_of_lt i.isLt

theorem nodeNumber_add_one_le {i j : Fin m} (hij : i < j) :
    nodeNumber i + 1 ≤ nodeNumber j := by
  have h : i.val + 1 + 1 ≤ j.val + 1 := by omega
  dsimp [nodeNumber]
  exact_mod_cast h

theorem sqrt_nodeNumber_le (i : Fin m) : Real.sqrt (nodeNumber i) ≤ nodeNumber i :=
  Real.sqrt_le_self_iff.mpr (Or.inr (one_le_nodeNumber i))

theorem sqrt_nodeNumber_pos (i : Fin m) : 0 < Real.sqrt (nodeNumber i) :=
  Real.sqrt_pos.mpr (nodeNumber_pos i)

theorem baseNode_lower {h : ℝ} (hh : 0 ≤ h) (i : Fin m) :
    h * nodeNumber i ^ 2 / 4 ≤ baseNode h i := by
  have hi := one_le_nodeNumber i
  have hq : nodeNumber i ^ 2 / 4 ≤ (nodeNumber i - 1 / 2) ^ 2 := by
    nlinarith
  calc
    h * nodeNumber i ^ 2 / 4 = h * (nodeNumber i ^ 2 / 4) := by ring
    _ ≤ h * (nodeNumber i - 1 / 2) ^ 2 := mul_le_mul_of_nonneg_left hq hh
    _ = baseNode h i := rfl

theorem affineNode_mem_box {h : ℝ} (hh : 0 ≤ h) (z : Fin m → ℝ)
    (hz : ‖z‖ ≤ rho) : NodeBox h (affineNode h z) := by
  intro i
  have hzi : |z i| ≤ rho := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm z i).trans hz
  simpa only [affineNode, add_sub_cancel_left, abs_mul, abs_of_nonneg hh,
    abs_of_nonneg (Real.sqrt_nonneg (nodeNumber i)), mul_assoc, mul_comm, mul_left_comm]
    using mul_le_mul_of_nonneg_left hzi (mul_nonneg hh (Real.sqrt_nonneg _))

theorem box_lower {h : ℝ} (hh : 0 < h) {y : Fin m → ℝ}
    (hy : NodeBox h y) (i : Fin m) : h * nodeNumber i ^ 2 / 8 ≤ y i := by
  have hi := one_le_nodeNumber i
  have hs := sqrt_nodeNumber_le i
  have hs2 : Real.sqrt (nodeNumber i) ≤ nodeNumber i ^ 2 := by nlinarith
  have hp := mul_le_mul_of_nonneg_left hs2 (mul_nonneg rho_pos.le hh.le)
  have hb := baseNode_lower hh.le i
  have he := (abs_le.mp (hy i)).1
  dsimp [rho] at hp he
  nlinarith [sq_nonneg (nodeNumber i)]

theorem box_pos {h : ℝ} (hh : 0 < h) {y : Fin m → ℝ}
    (hy : NodeBox h y) (i : Fin m) : 0 < y i := by
  have hi := nodeNumber_pos i
  exact (by positivity : 0 < h * nodeNumber i ^ 2 / 8).trans_le (box_lower hh hy i)

theorem t_lt_node {h t : ℝ} (hh : 0 < h) {y : Fin m → ℝ}
    (hy : NodeBox h y) (ht : t ≤ h / 128) (i : Fin m) : t < y i := by
  have hi := one_le_nodeNumber i
  have hb := box_lower hh hy i
  have hq : 1 ≤ nodeNumber i ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hq hh.le
  nlinarith

theorem box_strictMono {h : ℝ} (hh : 0 < h) {y : Fin m → ℝ}
    (hy : NodeBox h y) : StrictMono y := by
  intro i j hij
  have hi := one_le_nodeNumber i
  have hj := one_le_nodeNumber j
  have hgap := nodeNumber_add_one_le hij
  have hsi := sqrt_nodeNumber_le i
  have hsj := sqrt_nodeNumber_le j
  have hpi := mul_le_mul_of_nonneg_left hsi (mul_nonneg rho_pos.le hh.le)
  have hpj := mul_le_mul_of_nonneg_left hsj (mul_nonneg rho_pos.le hh.le)
  have hyi := (abs_le.mp (hy i)).2
  have hyj := (abs_le.mp (hy j)).1
  have hs : 0 ≤ nodeNumber j + nodeNumber i - 1 := by linarith
  have hdiff := mul_le_mul_of_nonneg_right hgap hs
  have hdiff' := mul_le_mul_of_nonneg_left hdiff hh.le
  have hhi := mul_pos hh (nodeNumber_pos i)
  have hhj := mul_pos hh (nodeNumber_pos j)
  dsimp [baseNode, rho] at hyi hyj hpi hpj
  nlinarith

theorem box_distinct {h : ℝ} (hh : 0 < h) {y : Fin m → ℝ}
    (hy : NodeBox h y) : Function.Injective y :=
  (box_strictMono hh hy).injective

/-- Reindex the zero-based finite type by the manuscript's one-based nodes. -/
theorem sum_fin_succ {A : Type*} [AddCommMonoid A] (m : ℕ) (f : ℕ → A) :
    (∑ i : Fin m, f (i.val + 1)) = ∑ j ∈ Icc 1 m, f j := by
  apply sum_bij (fun i _ => i.val + 1)
  · intro i _
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ hab
    apply Fin.ext
    omega
  · intro j hj
    rcases mem_Icc.mp hj with ⟨hj1, hjm⟩
    exact ⟨⟨j - 1, by omega⟩, mem_univ _, by simp; omega⟩
  · intro i _
    rfl

/-- The same reindexing after removing one distinguished node. -/
theorem sum_fin_succ_erase {A : Type*} [AddCommMonoid A]
    (i : Fin m) (f : ℕ → A) :
    (∑ j ∈ univ.erase i, f (j.val + 1)) =
      ∑ j ∈ (Icc 1 m).erase (i.val + 1), f j := by
  apply sum_bij (fun j _ => j.val + 1)
  · intro j hj
    have hji := (mem_erase.mp hj).1
    apply mem_erase.mpr
    refine ⟨?_, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    intro he
    apply hji
    apply Fin.ext
    omega
  · intro a _ b _ hab
    apply Fin.ext
    omega
  · intro j hj
    rcases mem_erase.mp hj with ⟨hji, hj⟩
    rcases mem_Icc.mp hj with ⟨hj1, hjm⟩
    refine ⟨⟨j - 1, by omega⟩, ?_, by simp; omega⟩
    apply mem_erase.mpr
    refine ⟨?_, mem_univ _⟩
    intro he
    have hv := congrArg Fin.val he
    change j - 1 = i.val at hv
    omega
  · intro j _
    rfl

end Extensions.ObservationLabelGrid
