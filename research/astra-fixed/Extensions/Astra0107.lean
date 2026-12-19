import Extensions.Astra0106

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Local

variable {I V J : Type} {B : Blocks I}
variable {a b H k D s : ℕ} {p : ℕ → ℕ}

def echoOriginAtom (B : Blocks I) (a b : ℕ) (S : Finset J)
    (o : J) (ho : o ∈ S) (v : J → V) (c : J → ℤ) (z : I → ℤ)
    (d : Bool) : Atom B V where
  vars := S.toList.map v
  used := ⟨_,List.mem_map.mpr ⟨o,Finset.mem_toList.mpr ho,rfl⟩⟩
  rad := S.card
  height := 1
  test x ρ := decide (echoSpan S (ρ ∘ v) ∧ (ρ (v o)).block = 0 ∧
    Separation.Row.side d (z x + echoLinear a b S c (ρ ∘ v)))
  depends x ρ σ e := by
    have eq (i) (hi : i ∈ S) : ρ (v i) = σ (v i) :=
      e _ (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩)
    have sums : echoLinear a b S c (ρ ∘ v) = echoLinear a b S c (σ ∘ v) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Function.comp_apply,eq i hi]
    rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff,sums,eq o ho]
    exact and_congr (echoSpan_shift (x := 0) (y := 0)
      fun i hi => by simp only [Function.comp_apply,eq i hi]) Iff.rfl
  narrow _ ρ hit i hi u hu := by
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hi
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hu
    have span := (of_decide_eq_true hit).1
    exact ⟨span m (Finset.mem_toList.mp hm) n (Finset.mem_toList.mp hn),
      span n (Finset.mem_toList.mp hn) m (Finset.mem_toList.mp hm)⟩
  stable _ _ ρ σ e := by
    have h := e (v o) (List.mem_map.mpr ⟨o,Finset.mem_toList.mpr ho,rfl⟩)
    have lo : 1 ≤ (ρ (v o)).block := h.1
    have up : 1 ≤ (σ (v o)).block := h.2.1
    rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
    exact iff_of_false (fun hit => (by omega : (ρ (v o)).block ≠ 0) hit.2.1)
      (fun hit => (by omega : (σ (v o)).block ≠ 0) hit.2.1)

theorem EchoPatch.origin (E : EchoPatch B) (a b : ℕ) (S : Finset J)
    (o : J) (ho : o ∈ S) (v : J → V) (c : J → ℤ) (z : I → ℤ)
    (d : Bool) :
    E.Preserves (.atom (echoOriginAtom B a b S o ho v c z d)) := by
  intro ρ σ images
  have im : E.Image 1 (ρ (v o)) (σ (v o)) :=
    images _ (List.mem_map.mpr ⟨o,Finset.mem_toList.mpr ho,rfl⟩)
  have lo := im.1
  have eq := im.2.2.2.1
  change decide (echoSpan S (ρ ∘ v) ∧ (ρ (v o)).block = 0 ∧
      Separation.Row.side d (z E.src + echoLinear a b S c (ρ ∘ v))) =
    decide (echoSpan S (σ ∘ v) ∧ (σ (v o)).block = 0 ∧
      Separation.Row.side d (z E.dst + echoLinear a b S c (σ ∘ v)))
  rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
  exact iff_of_false (fun hit => (by omega : (ρ (v o)).block ≠ 0) hit.2.1)
    (fun hit => (by omega : (σ (v o)).block ≠ 0) hit.2.1)

def echoLocalSign (B : Blocks I) (a b : ℕ) (S : Finset J)
    (hs : S.Nonempty) (o : J) (v : J → V) (c : J → ℤ) (z : I → ℤ)
    (d : Bool) : Formula B V :=
  if ho : o ∈ S then .atom (echoOriginAtom B a b S o ho v c z d)
  else .atom (echoCoreAtom B S hs v
    (fun ρ => Separation.Row.side d (echoLinear a b S c ρ))
    (echoLinear_dep a b S c d))

def echoAllRows (l : List J) (f : J → Formula B V) : Formula B V :=
  l.foldr (fun i q => .conj (f i) q) (.word .top)

theorem EchoPatch.allRows (E : EchoPatch B) (l : List J)
    (f : J → Formula B V) (safe : ∀ i ∈ l, E.Preserves (f i)) :
    E.Preserves (echoAllRows l f) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    exact ⟨safe i (by simp),ih fun u hu => safe u (List.mem_cons_of_mem _ hu)⟩

theorem EchoPatch.rowCases (E : EchoPatch B) (q : Formula B V)
    (l : List J) (f : J → Formula B V) (base : E.Preserves q)
    (safe : ∀ i ∈ l, E.Preserves (f i)) :
    E.Preserves (q.disj (.neg (echoAllRows l fun i => .neg (f i)))) :=
  ⟨base,E.allRows l (fun i => .neg (f i)) (fun i hi => safe i hi)⟩

def echoGapFormula (B : Blocks I) (v : J → V) (L G : Finset J) :
    Formula B V :=
  echoAllRows L.toList fun i => echoAllRows G.toList fun u =>
    .word (.neg (Word.leAdd (v u) (v i) 1))

theorem EchoPatch.gapFormula (E : EchoPatch B) (v : J → V) (L G : Finset J) :
    E.Preserves (echoGapFormula B v L G) := by
  unfold echoGapFormula
  apply E.allRows
  intro i _
  apply E.allRows
  intro u _
  exact E.leAdd (v u) (v i) 1

def echoParts (S : Finset J) :=
  S.ssubsets.filter (fun L => L.Nonempty ∧ (SDiff.sdiff S L).Nonempty)

def echoRowTree (B : Blocks I) (a b : ℕ) (o : J) (v : J → V)
    (c : J → ℤ) (z : I → ℤ) : ℕ → Finset J → Bool → Formula B V
  | 0, _, _ => .neg (.word .top)
  | n+1, S, d =>
    if hs : S.Nonempty then
      (echoLocalSign B a b S hs o v c z d).disj
        (.neg (echoAllRows (echoParts S).toList fun L =>
          .neg (.conj (echoGapFormula B v L (SDiff.sdiff S L))
            (.conj (echoRowTree B a b o v c z n (SDiff.sdiff S L) d)
              ((Formula.neg (echoRowTree B a b o v c z n (SDiff.sdiff S L) (!d))).disj
                (echoRowTree B a b o v c z n L d))))))
    else .neg (.word .top)

theorem echoRowTree_safe (ha : 2 ≤ a) (hb : 2 ≤ b) (mono : StrictMono p)
    (cells : EchoBaseCells B a b p s) (o : J) (v : J → V)
    (c : J → ℤ) (z : I → ℤ) (n : ℕ) (S : Finset J) (d : Bool)
    (size : S.card ≤ k) (coef : ∀ i ∈ S, (c i).natAbs ≤ H) :
    EchoPatchSafe H k D ha hb cells (echoRowTree B a b o v c z n S d) := by
  intro i u r h j si copy
  let E := copy.patch ha hb (cells.tail si)
  change E.Preserves _
  induction n generalizing S d with
  | zero => rw [echoRowTree]; trivial
  | succ n ih =>
    rw [echoRowTree]
    split
    next hs =>
      apply E.rowCases
      · unfold echoLocalSign
        split
        next ho => exact E.origin a b S o ho v c z d
        next =>
          exact echoLinear_safe (D := D) ha hb mono cells S hs v c d size coef
            i u r h j si copy
      · intro L hL
        have sub := (Finset.mem_ssubsets.mp
          (Finset.mem_filter.mp (Finset.mem_toList.mp hL)).1).1
        have small (T : Finset J) (ht : T ⊆ S) (e : Bool) :
            E.Preserves (echoRowTree B a b o v c z n T e) :=
          ih T e ((Finset.card_le_card ht).trans size)
            (fun m hm => coef m (ht hm))
        exact ⟨E.gapFormula v L (SDiff.sdiff S L),
          small _ Finset.sdiff_subset d,
          small _ Finset.sdiff_subset (!d),small _ sub d⟩
    next => trivial

end
end FixedQuery.Astra
