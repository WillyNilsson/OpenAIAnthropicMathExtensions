import Extensions.Astra0071

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {A Q X : Type}

theorem SparseBlocked.later {δ : A → Q → Q} {D : A → Prop}
    {hit : Q → Prop} {q : Q} {w : ℕ → A} {t : ℕ}
    (h : SparseBlocked δ D hit (Runs.state δ q w t))
    (tail : ∀ j ≥ t, D (w j)) (i : ℕ) (hi : t ≤ i) :
    SparseBlocked δ D hit (Runs.state δ q w i) := by
  induction i, hi using Nat.le_induction with
  | base => exact h
  | succ j hj ih =>
    rw [Runs.state_next]
    exact ih.after (l := [w j]) (by simpa [SparseWord] using tail j hj)

theorem sparseCofinal [Fintype Q] (δ : A → Q → Q) (q : Q)
    (w : ℕ → A) (D : A → Prop) (rich : SparseRich w D)
    (tail : ∃ k, ∀ t ≥ k, D (w t)) (hit : Q → Prop) :
    (∀ n, ∃ t ≥ n, hit (Runs.state δ q w t)) ↔
      ∀ n, ∃ t ≥ n, ¬ SparseBlocked δ D hit (Runs.state δ q w t) := by
  constructor
  · intro often n
    obtain ⟨t,ht,he⟩ := often n
    exact ⟨t,ht,fun hb => hb ⟨[],by simp [SparseWord],he⟩⟩
  · intro often n
    obtain ⟨k,hk⟩ := tail
    obtain ⟨l,hl,force⟩ := sparseForce δ D hit
    obtain ⟨t,ht,ho⟩ := rich l hl (max n k)
    rcases force (Runs.state δ q w t) with ⟨u,v,rfl,hu⟩ | hb
    · have occ : SparseOccurs w t u := by
        intro i hi
        have e := ho i (by rw [List.length_append]; omega)
        rw [List.getElem_append_left hi] at e
        exact e
      rw [sparseRead_occurs δ q occ] at hu
      exact ⟨t+u.length,by omega,hu⟩
    · rw [sparseRead_occurs δ q ho] at hb
      obtain ⟨i,hi,hn⟩ := often (t+l.length)
      exact (hn (hb.later (fun j hj => hk j (by omega)) i hi)).elim

theorem sparseEventual [Fintype Q] (v : ℕ → Q) :
    ∃ N, ∀ t ≥ N, Runs.recurrent v (v t) := by
  have aux (r : Q) : ∃ n, ∀ t ≥ n, v t = r → Runs.recurrent v r := by
    by_cases h : Runs.recurrent v r
    · exact ⟨0,fun _ _ _ => h⟩
    · unfold Runs.recurrent at h
      obtain ⟨n,hn⟩ := not_forall.mp h
      exact ⟨n,fun t ht he => (hn ⟨t,ht,he⟩).elim⟩
  choose k hk using aux
  refine ⟨Finset.univ.sup k,fun t ht => hk (v t) t ?_ rfl⟩
  exact (Finset.le_sup (f := k) (Finset.mem_univ (v t))).trans ht

theorem sparseReach_recurrent [Fintype Q] (δ : A → Q → Q) (q : Q)
    (w : ℕ → A) (D : A → Prop) (rich : SparseRich w D)
    (tail : ∃ k, ∀ t ≥ k, D (w t)) :
    ∃ N, ∀ t ≥ N, ∀ r,
      (∃ l, SparseWord D l ∧ sparseRead δ (Runs.state δ q w t) l = r) ↔
        Runs.recurrent (Runs.state δ q w) r := by
  obtain ⟨k,hk⟩ := tail
  obtain ⟨m,hm⟩ := sparseEventual (Runs.state δ q w)
  refine ⟨max k m,fun t ht r => ?_⟩
  constructor
  · rintro ⟨l,hl,he⟩
    apply (sparseCofinal δ q w D rich ⟨k,hk⟩ (fun s => s = r)).mpr
    intro n
    obtain ⟨i,hi,eq⟩ := hm t (by omega) n
    refine ⟨i,hi,?_⟩
    rw [eq]
    exact fun hb => hb ⟨l,hl,he⟩
  · intro hr
    by_contra h
    have hb : SparseBlocked δ D (fun s => s = r) (Runs.state δ q w t) := h
    obtain ⟨i,hi,he⟩ := hr t
    exact hb.later (fun j hj => hk j (by omega)) i hi
      ⟨[],by simp [SparseWord],he⟩

theorem sparseObservation [Fintype Q] (δ : A → Q → Q) (q : Q)
    (w : ℕ → A) (D : A → Prop) (rich : SparseRich w D)
    (tail : ∃ k, ∀ t ≥ k, D (w t)) (seen : A → Q → Prop) :
    (∀ n, ∃ t ≥ n, seen (w t) (Runs.state δ q w t)) ↔
      ∃ r, Runs.recurrent (Runs.state δ q w) r ∧ ∃ a, D a ∧ seen a r := by
  constructor
  · intro often
    obtain ⟨k,hk⟩ := tail
    obtain ⟨m,hm⟩ := sparseEventual (Runs.state δ q w)
    obtain ⟨t,ht,he⟩ := often (max k m)
    exact ⟨_,hm t (by omega),_,hk t (by omega),he⟩
  · rintro ⟨r,hr,a,ha,hs⟩
    let step (b : A) (s : Q × Bool) := (δ b s.1,decide (seen b s.1))
    let v := Runs.state step (q,false) w
    have proj (t : ℕ) : (v t).1 = Runs.state δ q w t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        change (Runs.state step (q,false) w (t+1)).1 = _
        rw [Runs.state_next,Runs.state_next δ]
        exact congrArg (δ (w t)) ih
    have hv : ∀ n, ∃ t ≥ n, (v t).2 = true := by
      apply (sparseCofinal step (q,false) w D rich tail (fun s => s.2 = true)).mpr
      intro n
      obtain ⟨t,ht,he⟩ := hr n
      refine ⟨t,ht,fun hb => hb ⟨[a],by simpa [SparseWord] using ha,?_⟩⟩
      change decide (seen a (v t).1) = true
      rw [decide_eq_true_iff,proj,he]
      exact hs
    intro n
    obtain ⟨_|t,ht,h⟩ := hv (n+1)
    · omega
    change (Runs.state step (q,false) w (t+1)).2 = true at h
    rw [Runs.state_next] at h
    change decide (seen (w t) (v t).1) = true at h
    rw [decide_eq_true_iff,proj] at h
    exact ⟨t,by omega,h⟩

theorem sparseEdge [Fintype Q] (δ : A → Q → Q) (q : Q)
    (w : ℕ → A) (D : A → Prop) (rich : SparseRich w D)
    (tail : ∃ k, ∀ t ≥ k, D (w t)) (r : Q) (a : A) :
    Runs.recurrent (fun t => (Runs.state δ q w t,w t)) (r,a) ↔
      Runs.recurrent (Runs.state δ q w) r ∧ D a := by
  refine (sparseObservation δ q w D rich tail (fun b s => (s,b) = (r,a))).trans ?_
  constructor
  · rintro ⟨s,hs,b,hb,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨hs,hb⟩
  · exact fun h => ⟨r,h.1,a,h.2,rfl⟩

theorem sparseInterior [Fintype Q] (δ : A → Q → Q) (q : Q)
    (w : ℕ → A) (D : A → Prop) (rich : SparseRich w D)
    (tail : ∃ k, ∀ t ≥ k, D (w t)) (cut : ℕ → ℕ)
    (grow : ∀ t, t ≤ cut t) (v : ℕ → X) (seen : A → Q → X → Prop)
    (spec : ∀ t x, seen (w t) (Runs.state δ q w t) x ↔
      ∃ i, cut t ≤ i ∧ i < cut (t+1) ∧ v i = x) (x : X) :
    Runs.recurrent v x ↔
      ∃ r, Runs.recurrent (Runs.state δ q w) r ∧ ∃ a, D a ∧ seen a r x := by
  refine Iff.trans ?_ (sparseObservation δ q w D rich tail (fun a r => seen a r x))
  constructor
  · intro hr n
    obtain ⟨i,hi,he⟩ := hr (cut n)
    let P (j : ℕ) := cut j ≤ i
    let j := Nat.findGreatest P i
    have hj : n ≤ j := Nat.le_findGreatest (P := P) ((grow n).trans hi) hi
    have lo : cut j ≤ i := Nat.findGreatest_spec (P := P) ((grow n).trans hi) hi
    have up : i < cut (j+1) := by
      by_contra! h
      exact Nat.not_succ_le_self j
        (Nat.le_findGreatest (P := P) ((grow (j+1)).trans h) h)
    exact ⟨j,hj,(spec j x).mpr ⟨i,lo,up,he⟩⟩
  · intro often n
    obtain ⟨t,ht,h⟩ := often n
    obtain ⟨i,hi,_,he⟩ := (spec t x).mp h
    exact ⟨i,(ht.trans (grow t)).trans hi,he⟩

end
end FixedQuery.Astra
