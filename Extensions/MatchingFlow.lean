import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fixed-cardinality matching decompositions of finite rectangular flows

The construction completes a sub-bistochastic rectangular table to a square
doubly stochastic matrix with a zero dummy--dummy block. Mathlib's Birkhoff
theorem supplies the convex weights. Every permutation of positive weight
avoids the zero block and therefore contains exactly the prescribed number
of real--real pairs. Enumerating those pairs supplies actual ordered matchings.

Mathematical and Lean work: ChatGPT. Research direction and orchestration:
Willy Nilsson. This is a formal bridge for the existing finite flow argument,
not a new priority claim or a proof of the full quantum flow optimum.
-/

open scoped BigOperators
open Finset Matrix

namespace Extensions.MatchingFlow

noncomputable section

/-- An ordered matching with exactly `k` pairs. -/
abbrev Matching (A B : Type) (k : ℕ) := (Fin k ↪ A) × (Fin k ↪ B)

/-- The incidence of an edge in an ordered matching. Injectivity prevents
an edge from appearing more than once. -/
noncomputable def incidence {A B : Type} {k : ℕ} (m : Matching A B k)
    (e : A × B) : ℝ := by
  classical
  exact ∑ i : Fin k, if (m.1 i, m.2 i) = e then 1 else 0

private theorem deficit_sum {I : Type} [Fintype I] (r : I → ℝ)
    (k : ℕ) (hk : k ≤ Fintype.card I) (hsum : (∑ i, r i) = k) :
    (∑ i, (1 - r i)) = ((Fintype.card I - k : ℕ) : ℝ) := by
  rw [Finset.sum_sub_distrib, hsum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact (Nat.cast_sub hk).symm

private theorem deficit_fill {I : Type} [Fintype I] (r : I → ℝ)
    (k : ℕ) (hk : k ≤ Fintype.card I) (hr : ∀ i, r i ≤ 1)
    (hsum : (∑ i, r i) = k) (i : I) :
    (∑ _d : Fin (Fintype.card I - k),
      (1 - r i) / ((Fintype.card I - k : ℕ) : ℝ)) = 1 - r i := by
  classical
  by_cases hd : Fintype.card I - k = 0
  · have hz : (∑ j, (1 - r j)) = 0 := by
      rw [deficit_sum r k hk hsum, hd]
      simp
    have hi : 1 - r i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hr j))).mp hz
        i (Finset.mem_univ _)
    simp [hd, hi]
  · have hd' : (((Fintype.card I - k : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hd
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd']

private def padding {A B : Type} [Fintype A] [Fintype B]
    (a : A × B → ℝ) (k : ℕ) :
    Matrix (A ⊕ Fin (Fintype.card B - k)) (B ⊕ Fin (Fintype.card A - k)) ℝ
  | .inl i, .inl j => a (i, j)
  | .inl i, .inr _ => (1 - ∑ j : B, a (i, j)) / ((Fintype.card A - k : ℕ) : ℝ)
  | .inr _, .inl j => (1 - ∑ i : A, a (i, j)) / ((Fintype.card B - k : ℕ) : ℝ)
  | .inr _, .inr _ => 0

private theorem cardinal_bounds {A B : Type} [Fintype A] [Fintype B]
    (a : A × B → ℝ) (k : ℕ) (htotal : (∑ e, a e) = k)
    (hrow : ∀ i, (∑ j : B, a (i, j)) ≤ 1)
    (hcol : ∀ j, (∑ i : A, a (i, j)) ≤ 1) :
    k ≤ Fintype.card A ∧ k ≤ Fintype.card B := by
  have hr : (k : ℝ) ≤ Fintype.card A := by
    calc
      (k : ℝ) = ∑ i : A, ∑ j : B, a (i, j) := by
        rw [← Fintype.sum_prod_type, htotal]
      _ ≤ ∑ _i : A, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hrow i)
      _ = Fintype.card A := by simp
  have hc : (k : ℝ) ≤ Fintype.card B := by
    calc
      (k : ℝ) = ∑ j : B, ∑ i : A, a (i, j) := by
        rw [Finset.sum_comm, ← Fintype.sum_prod_type, htotal]
      _ ≤ ∑ _j : B, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hcol j)
      _ = Fintype.card B := by simp
  exact ⟨by exact_mod_cast hr, by exact_mod_cast hc⟩

private theorem padding_stochastic {A B : Type} [Fintype A] [Fintype B]
    (a : A × B → ℝ) (k : ℕ) (ha : ∀ e, 0 ≤ a e)
    (htotal : (∑ e, a e) = k)
    (hrow : ∀ i, (∑ j : B, a (i, j)) ≤ 1)
    (hcol : ∀ j, (∑ i : A, a (i, j)) ≤ 1) :
    (∀ i j, 0 ≤ padding a k i j) ∧
    (∀ i, (∑ j, padding a k i j) = 1) ∧
    (∀ j, (∑ i, padding a k i j) = 1) := by
  classical
  obtain ⟨hkA, hkB⟩ := cardinal_bounds a k htotal hrow hcol
  have hr : (∑ i : A, ∑ j : B, a (i, j)) = k := by
    rw [← Fintype.sum_prod_type, htotal]
  have hc : (∑ j : B, ∑ i : A, a (i, j)) = k := by
    rw [Finset.sum_comm, hr]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact ha (i, j)
      | inr j => exact div_nonneg (sub_nonneg.mpr (hrow i)) (Nat.cast_nonneg _)
    | inr i =>
      cases j with
      | inl j => exact div_nonneg (sub_nonneg.mpr (hcol j)) (Nat.cast_nonneg _)
      | inr j => exact le_rfl
  · intro i
    cases i with
    | inl i =>
      rw [Fintype.sum_sum_type]
      change (∑ j : B, a (i, j)) +
        (∑ _d : Fin (Fintype.card A - k),
          (1 - ∑ j : B, a (i, j)) / ((Fintype.card A - k : ℕ) : ℝ)) = 1
      rw [deficit_fill (fun i => ∑ j : B, a (i, j)) k hkA hrow hr]
      ring
    | inr i =>
      have hd : Fintype.card B - k ≠ 0 :=
        Nat.ne_of_gt ((Nat.zero_le i.val).trans_lt i.isLt)
      have hd' : (((Fintype.card B - k : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hd
      simp only [Fintype.sum_sum_type, padding, Finset.sum_const_zero, add_zero]
      rw [← Finset.sum_div, deficit_sum (fun j => ∑ i : A, a (i, j)) k hkB hc]
      exact div_self hd'
  · intro j
    cases j with
    | inl j =>
      rw [Fintype.sum_sum_type]
      change (∑ i : A, a (i, j)) +
        (∑ _d : Fin (Fintype.card B - k),
          (1 - ∑ i : A, a (i, j)) / ((Fintype.card B - k : ℕ) : ℝ)) = 1
      rw [deficit_fill (fun j => ∑ i : A, a (i, j)) k hkB hcol hc]
      ring
    | inr j =>
      have hd : Fintype.card A - k ≠ 0 :=
        Nat.ne_of_gt ((Nat.zero_le j.val).trans_lt j.isLt)
      have hd' : (((Fintype.card A - k : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hd
      simp only [Fintype.sum_sum_type, padding, Finset.sum_const_zero, add_zero]
      rw [← Finset.sum_div, deficit_sum (fun i => ∑ j : B, a (i, j)) k hkA hr]
      exact div_self hd'

set_option backward.isDefEq.respectTransparency false in
private theorem ordered_of_equiv {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (k : ℕ) (hkA : k ≤ Fintype.card A)
    (g : (A ⊕ Fin (Fintype.card B - k)) ≃ (B ⊕ Fin (Fintype.card A - k)))
    (hzero : ∀ i : Fin (Fintype.card B - k), ∀ j : Fin (Fintype.card A - k),
      g (.inr i) ≠ .inr j) :
    ∃ m : Matching A B k, ∀ e : A × B,
      incidence m e = if g (.inl e.1) = .inl e.2 then 1 else 0 := by
  classical
  let T := {e : A × B // g (.inl e.1) = .inl e.2}
  let c (i : A ⊕ Fin (Fintype.card B - k))
      (j : B ⊕ Fin (Fintype.card A - k)) : ℕ := if g i = j then 1 else 0
  have hcols (j : B ⊕ Fin (Fintype.card A - k)) : (∑ i, c i j) = 1 := by
    calc
      (∑ i, c i j) = ∑ q, if q = j then (1 : ℕ) else 0 :=
        g.sum_comp (fun q => if q = j then (1 : ℕ) else 0)
      _ = 1 := by simp
  have hd (j : Fin (Fintype.card A - k)) : (∑ i : A, c (.inl i) (.inr j)) = 1 := by
    have h := hcols (.inr j)
    rw [Fintype.sum_sum_type] at h
    simpa [c, hzero] using h
  have hr (i : A) : (∑ j : B, c (.inl i) (.inl j)) +
      (∑ j : Fin (Fintype.card A - k), c (.inl i) (.inr j)) = 1 := by
    rw [← Fintype.sum_sum_type]
    simp [c]
  have hcross : (∑ i : A, ∑ j : Fin (Fintype.card A - k), c (.inl i) (.inr j)) =
      Fintype.card A - k := by
    rw [Finset.sum_comm]
    simp [hd]
  have hcount : (∑ i : A, ∑ j : B, c (.inl i) (.inl j)) +
      (Fintype.card A - k) = Fintype.card A := by
    have h := congrArg (fun f : A → ℕ => ∑ i, f i) (funext hr)
    simpa [Finset.sum_add_distrib, hcross] using h
  have hcard : Fintype.card T = k := by
    have hT : Fintype.card T = ∑ i : A, ∑ j : B, c (.inl i) (.inl j) := by
      calc
        Fintype.card T = #{e : A × B | g (.inl e.1) = .inl e.2} :=
          Fintype.card_subtype _
        _ = ∑ e : A × B, if g (.inl e.1) = .inl e.2 then (1 : ℕ) else 0 :=
          (Finset.sum_boole _ _).symm
        _ = ∑ i : A, ∑ j : B, c (.inl i) (.inl j) := Fintype.sum_prod_type _
    omega
  let t : Fin k ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  have hf : Function.Injective (fun i : Fin k => (t i).1.1) := by
    intro i j hij
    apply t.injective
    apply Subtype.ext
    apply Prod.ext hij
    apply Sum.inl_injective
    exact (t i).2.symm.trans ((congrArg (fun a : A => g (.inl a)) hij).trans (t j).2)
  have hs : Function.Injective (fun i : Fin k => (t i).1.2) := by
    intro i j hij
    apply t.injective
    apply Subtype.ext
    apply Prod.ext _ hij
    apply Sum.inl_injective
    apply g.injective
    exact (t i).2.trans ((congrArg Sum.inl hij).trans (t j).2.symm)
  let m : Matching A B k := (⟨fun i => (t i).1.1, hf⟩, ⟨fun i => (t i).1.2, hs⟩)
  refine ⟨m, fun e => ?_⟩
  have hsum : incidence m e = ∑ q : T, if q.1 = e then (1 : ℝ) else 0 := by
    calc
      incidence m e = ∑ i : Fin k, if (t i).1 = e then (1 : ℝ) else 0 := by
        unfold incidence
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : (t i).1 = e
        · simp [m, hi]
        · simp [m, hi]
      _ = ∑ q : T, if q.1 = e then (1 : ℝ) else 0 :=
        t.sum_comp (fun q : T => if q.1 = e then (1 : ℝ) else 0)
  rw [hsum]
  by_cases he : g (.inl e.1) = .inl e.2
  · let q : T := ⟨e, he⟩
    have heq (r : T) : r.1 = e ↔ r = q := by
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [he, if_true, heq]
    exact Fintype.sum_ite_eq' q (fun _ => (1 : ℝ))
  · have hn (r : T) : r.1 ≠ e := by
      intro h
      exact he (h ▸ r.2)
    simp [he, hn]

set_option backward.isDefEq.respectTransparency false in
/-- Every nonnegative rectangular table with total mass `k` and row/column
sums at most one is the incidence expectation of an actual finite probability
mixture of ordered size-`k` matchings. No decomposition is a hypothesis. The
statement includes `k = 0`; impossible dimensions are excluded by feasibility. -/
theorem decompose {A B : Type} [Fintype A] [Fintype B]
    (a : A × B → ℝ) (k : ℕ) (ha : ∀ e, 0 ≤ a e)
    (htotal : (∑ e, a e) = k)
    (hrow : ∀ i, (∑ j : B, a (i, j)) ≤ 1)
    (hcol : ∀ j, (∑ i : A, a (i, j)) ≤ 1) :
    ∃ (n : ℕ) (m : Fin n → Matching A B k) (θ : Fin n → ℝ),
      (∀ j, 0 ≤ θ j) ∧ (∑ j, θ j) = 1 ∧
      ∀ e, a e = ∑ j, θ j * incidence (m j) e := by
  classical
  obtain ⟨hkA, hkB⟩ := cardinal_bounds a k htotal hrow hcol
  obtain ⟨hpos, hrows, hcols⟩ := padding_stochastic a k ha htotal hrow hcol
  let L := A ⊕ Fin (Fintype.card B - k)
  let R := B ⊕ Fin (Fintype.card A - k)
  have hcard : Fintype.card L = Fintype.card R := by
    simp only [L, R, Fintype.card_sum, Fintype.card_fin]
    omega
  let e : L ≃ R := Fintype.equivOfCardEq hcard
  let M : Matrix L L ℝ := fun i j => padding a k i (e j)
  have hM : M ∈ doublyStochastic ℝ L := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => hpos i (e j), ?_, fun j => hcols (e j)⟩
    intro i
    exact (e.sum_comp (padding a k i)).trans (hrows i)
  obtain ⟨w, hw, hw1, hmat⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  let g (σ : Equiv.Perm L) : L ≃ R := σ.trans e
  have hid (i : L) (j : R) : padding a k i j =
      ∑ σ : Equiv.Perm L, w σ * (if g σ i = j then 1 else 0) := by
    have h := congrArg (fun N : Matrix L L ℝ => N i (e.symm j)) hmat
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      Equiv.eq_symm_apply, M, Equiv.apply_symm_apply, g, Equiv.trans_apply] using h.symm
  have hzero (σ : Equiv.Perm L) (hσ : 0 < w σ)
      (i : Fin (Fintype.card B - k)) (j : Fin (Fintype.card A - k)) :
      g σ (.inr i) ≠ .inr j := by
    intro hbad
    have hle : w σ * (if g σ (.inr i) = .inr j then 1 else 0) ≤
        ∑ τ : Equiv.Perm L, w τ * (if g τ (.inr i) = .inr j then 1 else 0) := by
      apply Finset.single_le_sum (s := Finset.univ) (a := σ)
        (f := fun τ : Equiv.Perm L =>
          w τ * (if g τ (.inr i) = .inr j then (1 : ℝ) else 0))
      · intro τ _
        exact mul_nonneg (hw τ) (by split_ifs <;> norm_num)
      · exact Finset.mem_univ _
    rw [← hid] at hle
    simp only [hbad, if_true, mul_one, padding] at hle
    exact (not_le_of_gt hσ) hle
  let defaultA : Fin k ↪ A := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa using hkA))
  let defaultB : Fin k ↪ B := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa using hkB))
  have hm (σ : Equiv.Perm L) : ∃ m : Matching A B k, ∀ q : A × B,
      w σ * incidence m q = w σ * (if g σ (.inl q.1) = .inl q.2 then 1 else 0) := by
    by_cases hσ : 0 < w σ
    · obtain ⟨m, hm⟩ := ordered_of_equiv k hkA (g σ) (hzero σ hσ)
      exact ⟨m, fun q => congrArg (fun r : ℝ => w σ * r) (hm q)⟩
    · have hz : w σ = 0 := le_antisymm (le_of_not_gt hσ) (hw σ)
      exact ⟨(defaultA, defaultB), by simp [hz]⟩
  choose m hm using hm
  let n := Fintype.card (Equiv.Perm L)
  let t : Fin n ≃ Equiv.Perm L := (Fintype.equivFin (Equiv.Perm L)).symm
  refine ⟨n, fun j => m (t j), fun j => w (t j), fun j => hw (t j),
    (t.sum_comp w).trans hw1, fun q => ?_⟩
  calc
    a q = padding a k (.inl q.1) (.inl q.2) := rfl
    _ = ∑ σ : Equiv.Perm L, w σ * (if g σ (.inl q.1) = .inl q.2 then 1 else 0) := hid _ _
    _ = ∑ σ : Equiv.Perm L, w σ * incidence (m σ) q :=
      Finset.sum_congr rfl (fun σ _ => (hm σ q).symm)
    _ = ∑ j : Fin n, w (t j) * incidence (m (t j)) q := (t.sum_comp _).symm

/-- Positive-total flow normalization gives actual subnormalized matching
weights of total `z`. The zero-total endpoint is deliberately handled by an
empty family in the physical protocol, without assuming a size-`k` matching
exists when the local dimensions are too small. -/
theorem flow_decompose {A B : Type} [Fintype A] [Fintype B]
    (x : A × B → ℝ) (z : ℝ) (k : ℕ) (hz : 0 < z) (hk : 0 < k)
    (hx : ∀ e, 0 ≤ x e) (htotal : (∑ e, x e) = z)
    (hrow : ∀ i, (∑ j : B, x (i, j)) ≤ z / k)
    (hcol : ∀ j, (∑ i : A, x (i, j)) ≤ z / k) :
    ∃ (n : ℕ) (m : Fin n → Matching A B k) (w : Fin n → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = z ∧
      ∀ e, x e = (∑ j, w j * incidence (m j) e) / (k : ℝ) := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let a : A × B → ℝ := fun e => (k : ℝ) * x e / z
  have ha : ∀ e, 0 ≤ a e := fun e => div_nonneg (mul_nonneg hk'.le (hx e)) hz.le
  have hsum : (∑ e, a e) = k := by
    simp only [a, ← Finset.sum_div, ← Finset.mul_sum, htotal]
    exact mul_div_cancel_right₀ _ hz.ne'
  have hr : ∀ i, (∑ j : B, a (i, j)) ≤ 1 := by
    intro i
    simp only [a, ← Finset.sum_div, ← Finset.mul_sum]
    calc
      (k : ℝ) * (∑ j : B, x (i, j)) / z ≤ (k : ℝ) * (z / k) / z :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hrow i) hk'.le) hz.le
      _ = 1 := by field_simp [hz.ne', hk'.ne']
  have hc : ∀ j, (∑ i : A, a (i, j)) ≤ 1 := by
    intro j
    simp only [a, ← Finset.sum_div, ← Finset.mul_sum]
    calc
      (k : ℝ) * (∑ i : A, x (i, j)) / z ≤ (k : ℝ) * (z / k) / z :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hcol j) hk'.le) hz.le
      _ = 1 := by field_simp [hz.ne', hk'.ne']
  obtain ⟨n, m, θ, hθ, hθsum, hθinc⟩ := decompose a k ha hsum hr hc
  refine ⟨n, m, fun j => z * θ j, fun j => mul_nonneg hz.le (hθ j), ?_, fun e => ?_⟩
  · rw [← Finset.mul_sum, hθsum, mul_one]
  · simp only [mul_assoc, ← Finset.mul_sum, ← hθinc]
    dsimp [a]
    field_simp [hz.ne', hk'.ne']

end
end Extensions.MatchingFlow
