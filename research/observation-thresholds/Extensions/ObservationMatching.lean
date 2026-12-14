import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Uniform partial matchings and their collision series for Section 17.

A labeled matching of size m consists of two injections from Fin m.
The endpoints of label j form one link. Forgetting the labels gives
the same multiplicity m! for every matching. A prescribed ordered
list of s links is present exactly when one common injection of its
positions into Fin m selects both lists of endpoints. No inclusion
probability or independence between different links is assumed here.
-/

open Finset
open scoped Classical
noncomputable section
namespace Extensions.ObservationMatching

abbrev Pairing (α β : Type) (m : ℕ) := (Fin m ↪ α) × (Fin m ↪ β)

variable {α β : Type} {s m : ℕ}

def extract (p : Pairing α β m) (t : Fin s ↪ Fin m) : Pairing α β s :=
  (t.trans p.1, t.trans p.2)

def selections (s : ℕ) (p : Pairing α β m) : Finset (Pairing α β s) :=
  univ.image (extract p)

theorem selection_count (s : ℕ) (p : Pairing α β m) :
    (selections s p).card = m.descFactorial s := by
  have inj : Function.Injective (extract p (s := s)) := by
    intro x y he
    apply Function.Embedding.ext
    intro i
    exact p.1.injective (congrArg (fun z : Pairing α β s => z.1 i) he)
  rw [selections, card_image_of_injective _ inj, card_univ,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

def relabel (s : ℕ) (u : Equiv.Perm α) (v : Equiv.Perm β) :
    Equiv.Perm (Pairing α β s) :=
  (Equiv.embeddingCongr (Equiv.refl _) u).prodCongr
    (Equiv.embeddingCongr (Equiv.refl _) v)

private lemma relabel_extract (u : Equiv.Perm α) (v : Equiv.Perm β)
    (p : Pairing α β m) (t : Fin s ↪ Fin m) :
    extract (relabel m u v p) t = relabel s u v (extract p t) := by
  apply Prod.ext <;> apply Function.Embedding.ext <;> intro i <;> rfl

theorem relabel_selection (u : Equiv.Perm α) (v : Equiv.Perm β)
    (p : Pairing α β m) (q : Pairing α β s) :
    relabel s u v q ∈ selections s (relabel m u v p) ↔ q ∈ selections s p := by
  simp only [selections, mem_image, mem_univ, true_and, relabel_extract,
    Equiv.apply_eq_iff_eq]

variable [Fintype α] [Fintype β]

def hits (m : ℕ) (q : Pairing α β s) : ℝ :=
  ∑ p : Pairing α β m, if q ∈ selections s p then 1 else 0

def probability (m : ℕ) (q : Pairing α β s) : ℝ :=
  hits m q / Fintype.card (Pairing α β m)

theorem equal_hits (m : ℕ) (q z : Pairing α β s) : hits m q = hits m z := by
  obtain ⟨u,hu⟩ := Equiv.Perm.exists_extending_pair q.1 z.1 q.1.injective z.1.injective
  obtain ⟨v,hv⟩ := Equiv.Perm.exists_extending_pair q.2 z.2 q.2.injective z.2.injective
  have hm : relabel s u v q = z := Prod.ext (Function.Embedding.ext hu)
      (Function.Embedding.ext hv)
  unfold hits
  refine Fintype.sum_equiv (relabel m u v) _ _ ?_
  intro p
  rw [← hm]
  simp only [relabel_selection]

private lemma pool_size (α β : Type) [Fintype α] [Fintype β] (n : ℕ) :
    Fintype.card (Pairing α β n) =
      (Fintype.card α).descFactorial n * (Fintype.card β).descFactorial n := by
  simp only [Pairing, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin]

theorem total_hits (α β : Type) [Fintype α] [Fintype β] (m s : ℕ) :
    (∑ q : Pairing α β s, hits m q) =
      (Fintype.card (Pairing α β m) : ℝ) * m.descFactorial s := by
  unfold hits
  rw [sum_comm]
  have h (p : Pairing α β m) :
      (∑ q : Pairing α β s, if q ∈ selections s p then (1 : ℝ) else 0) =
        (m.descFactorial s : ℝ) := by
    rw [sum_boole]
    simp only [filter_mem_eq_inter, univ_inter, selection_count]
  simp only [h, sum_const, card_univ, nsmul_eq_mul]

theorem inclusion (hl : m ≤ Fintype.card α) (hr : m ≤ Fintype.card β)
    (hs : s ≤ m) (q : Pairing α β s) :
    probability m q =
      (m.descFactorial s : ℝ) /
        ((Fintype.card α).descFactorial s * ((Fintype.card β).descFactorial s : ℝ)) := by
  have pos (j : ℕ) (hj : j ≤ m) : 0 < (Fintype.card (Pairing α β j) : ℝ) := by
    rw [pool_size]
    exact_mod_cast Nat.mul_pos (Nat.descFactorial_pos.mpr (hj.trans hl))
      (Nat.descFactorial_pos.mpr (hj.trans hr))
  have g : (Fintype.card (Pairing α β s) : ℝ) * hits m q =
      (Fintype.card (Pairing α β m) : ℝ) * m.descFactorial s := by
    rw [← total_hits α β]
    conv_rhs => arg 2; ext z; rw [equal_hits m z q]
    simp only [sum_const, card_univ, nsmul_eq_mul]
  have h : probability m q = (m.descFactorial s : ℝ) / Fintype.card (Pairing α β s) := by
    rw [probability,div_eq_div_iff (pos m le_rfl).ne' (pos s hs).ne']
    exact (mul_comm _ _).trans (g.trans (mul_comm _ _))
  rw [h, pool_size, Nat.cast_mul]


/-- One coefficient for each unordered set of s required links.
    Divide out the s! possible orderings. -/
def energy (α β : Type) [Fintype α] [Fintype β] (m s : ℕ) (R : ℝ) : ℝ :=
  (∑ q : Pairing α β s, R^s * (probability m q)^2) / s.factorial

theorem energy_formula (hl : m ≤ Fintype.card α) (hr : m ≤ Fintype.card β)
    (hs : s ≤ m) (R : ℝ) :
    energy α β m s R =
       R^s * (m.descFactorial s : ℝ)^2 /
         ((Fintype.card α).descFactorial s * ((Fintype.card β).descFactorial s : ℝ)) /
         s.factorial := by
  have ha : 0 < ((Fintype.card α).descFactorial s : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (hs.trans hl)
  have hb : 0 < ((Fintype.card β).descFactorial s : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (hs.trans hr)
  unfold energy
  simp only [inclusion hl hr hs, sum_const, card_univ, nsmul_eq_mul, pool_size, Nat.cast_mul]
  congr 1
  field_simp

private lemma scaled_factorial {n m s : ℕ} (hm : m ≤ n) (hs : s ≤ m) :
    m.descFactorial s * n^s ≤ n.descFactorial s * m^s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ m := (Nat.le_succ k).trans hs
    have hc : (m-k)*n ≤ (n-k)*m := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm m n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k hm) _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc
      _ = (m-k)*n * (m.descFactorial k * n^k) := by ring
      _ ≤ (n-k)*m * (n.descFactorial k * m^k) := Nat.mul_le_mul hc (ih hk)
      _ = _ := by ring

theorem ratio_le_pow {l h : ℕ} (hl : m ≤ l) (hr : m ≤ h) (hs : s ≤ m)
    (hL : 0 < l) (hH : 0 < h) :
    (m.descFactorial s : ℝ)^2 / (l.descFactorial s * (h.descFactorial s : ℝ)) ≤
      ((m : ℝ)^2 / (l * (h : ℝ)))^s := by
  have a : 0 < (l.descFactorial s : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (hs.trans hl)
  have b : 0 < (h.descFactorial s : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (hs.trans hr)
  rw [div_pow, div_le_div_iff₀ (mul_pos a b) (by positivity)]
  have g : (m.descFactorial s)^2 * (l*h)^s ≤
      (m^2)^s * (l.descFactorial s * h.descFactorial s) := by
    calc
      _ = (m.descFactorial s*l^s)*(m.descFactorial s*h^s) := by ring
      _ ≤ (l.descFactorial s*m^s)*(h.descFactorial s*m^s) :=
        Nat.mul_le_mul (scaled_factorial hl hs) (scaled_factorial hr hs)
      _ = _ := by ring
  exact_mod_cast g

/-- The normalized second moment over all orders of link constraints,
    including the empty matching of weight one. -/
theorem hidden_matching [Nonempty α] [Nonempty β]
    (hl : m ≤ Fintype.card α) (hr : m ≤ Fintype.card β)
    {R : ℝ} (hR : 0 ≤ R) :
    (∑ s ∈ range (m+1), energy α β m s R) ≤
      Real.exp (R * (m : ℝ)^2 / (Fintype.card α * (Fintype.card β : ℝ))) := by
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by positivity) (m+1))
  apply sum_le_sum
  intro s hs
  have sm : s ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hs)
  rw [energy_formula hl hr sm R, mul_div_assoc, mul_div_assoc R, mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left
    (ratio_le_pow hl hr sm Fintype.card_pos Fintype.card_pos) (pow_nonneg hR s)

end Extensions.ObservationMatching

#print axioms Extensions.ObservationMatching.selection_count
#print axioms Extensions.ObservationMatching.relabel_selection
#print axioms Extensions.ObservationMatching.equal_hits
#print axioms Extensions.ObservationMatching.total_hits
#print axioms Extensions.ObservationMatching.inclusion
#print axioms Extensions.ObservationMatching.energy_formula
#print axioms Extensions.ObservationMatching.ratio_le_pow
#print axioms Extensions.ObservationMatching.hidden_matching
