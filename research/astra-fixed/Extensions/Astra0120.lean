import Extensions.Astra0119

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def ThreeColumnBound (l : List ThreeTest) (K : ℕ) : Prop :=
  ∀ a b c s, ThreeTest.sign a b c s ∈ l →
    a.natAbs < 2^K ∧ b.natAbs < 2^K ∧ c.natAbs < 2^K

theorem three_load_by_columns {l : List ThreeTest} {K : ℕ}
    (h : ThreeColumnBound l K) (o : ThreeOrder) :
    (threeLoad (l.map o.relabel)).1 < 2^K := by
  induction l with
  | nil =>
    change (0 : ℕ) < 2^K
    exact Nat.pow_pos (by omega)
  | cons t l ih =>
    have ht := ih (fun a b c s hm =>
      h a b c s (List.mem_cons.mpr (Or.inr hm)))
    cases t with
    | residue a b c r =>
      cases o <;> exact ht
    | sign a b c s =>
      obtain ⟨ha,hb,hc⟩ := h a b c s List.mem_cons_self
      cases o <;>
        simp only [List.map_cons,ThreeOrder.relabel,ThreeOrder.pull,
          threeLoad,max_lt_iff] <;>
        exact ⟨⟨by assumption,by assumption⟩,ht⟩

theorem three_order_load_iff (l : List ThreeTest) (K : ℕ) :
    threeOrderLoad l < 2^K ↔ ThreeColumnBound l K := by
  constructor
  · intro h a b c s hm
    have h₁ := (three_order_load_le l .xyz).trans_lt h
    have h₂ := (three_order_load_le l .yxz).trans_lt h
    have hbc := (three_load_spec (l.map ThreeOrder.xyz.relabel)).2 a b c s
      (List.mem_map.mpr ⟨ThreeTest.sign a b c s,hm,rfl⟩)
    have hac := (three_load_spec (l.map ThreeOrder.yxz.relabel)).2 b a c s
      (List.mem_map.mpr ⟨ThreeTest.sign a b c s,hm,rfl⟩)
    exact ⟨hac.1.trans_lt h₂,hbc.1.trans_lt h₁,hbc.2.1.trans_lt h₁⟩
  · intro h
    have aux (os : List ThreeOrder) :
        os.foldr (fun o k => max (threeLoad (l.map o.relabel)).1 k) 0 < 2^K := by
      induction os with
      | nil => exact Nat.pow_pos (by omega)
      | cons o os ih =>
        rw [List.foldr_cons,max_lt_iff]
        exact ⟨three_load_by_columns h o,ih⟩
    exact aux threeOrders

theorem three_expand_small (o : ThreeOrder) (p : ℕ × ℕ × ℕ)
    {L : ℕ} (h : p.1+p.2.1+p.2.2 < L) :
    (o.expand p).1 < L ∧ (o.expand p).2.1 < L ∧ (o.expand p).2.2 < L := by
  cases o <;> simp only [ThreeOrder.expand,ThreeOrder.place] <;> omega

def threeCollectRuns {α β : Type} (run : α → List β × ℕ) :
    List α → List β × ℕ
  | [] => ([],0)
  | x :: xs =>
      let v := run x
      let w := threeCollectRuns run xs
      (v.1 ++ w.1,v.2 + w.2)

theorem three_collect_runs {α β : Type} (run : α → List β × ℕ)
    (xs : List α) :
    threeCollectRuns run xs =
      (xs.flatMap (fun x => (run x).1),(xs.map fun x => (run x).2).sum) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [threeCollectRuns,ih]

def threeMeasuredOrder (B q K W : ℕ) (l : List ThreeTest) (T : ℕ)
    (o : ThreeOrder) : List (ℕ × ℕ × ℕ) × ℕ :=
  let E := K+q+q*q
  let F := K+K+E+W+q*q*(q*q)
  let rows := l.map o.relabel
  let s := threeTally (threeMeter B q K F T rows)
    (threeRawScan B q K W rows T)
  (s.1.map o.expand,s.2)

def threeSurvey (B q K W : ℕ) (l : List ThreeTest) (T : ℕ) :
    List (ℕ × ℕ × ℕ) × ℕ :=
  threeCollectRuns (threeMeasuredOrder B q K W l T) threeOrders

theorem three_survey_spec {B q K W J T : ℕ} {l : List ThreeTest}
    (hB : 2 ≤ B) (hq : 0 < q) (hJ : B ≤ 2^J)
    (hK : ThreeColumnBound l K) (hT : T < 2^W) :
    let E := K+q+q*q
    let F := K+K+E+W+q*q*(q*q)
    let N := (E+1)*(F+1)*(q+q*q) + (E+1)*(q*(q*q))
    let H := threeIndexBits J K F
    let S := threeSurvey B q K W l T
    S.2 ≤ 6*(N*(3*H)) ∧ S.1.length ≤ 6*N ∧
      (∀ p ∈ S.1, threeFeasibleAt B q T l p ∧
        p.1 < 2^H ∧ p.2.1 < 2^H ∧ p.2.2 < 2^H) ∧
      ((∃ p, threeFeasibleAt B q T l p) ↔ ∃ p, p ∈ S.1) := by
  intro E F N H S
  let run := threeMeasuredOrder B q K W l T
  have spec (o : ThreeOrder) :
      (run o).1 = (threeActualHits B q K W (l.map o.relabel) T).map o.expand ∧
      (∀ p ∈ (run o).1, p.1 < 2^H ∧ p.2.1 < 2^H ∧ p.2.2 < 2^H) ∧
      (run o).2 ≤ N*(3*H) := by
    let rows := l.map o.relabel
    let R := threeRawScan B q K W rows T
    let s := threeTally (threeMeter B q K F T rows) R
    obtain ⟨he,hs,hc⟩ := three_measured_scan hB hq hJ
      (three_load_by_columns hK o) hT
    refine ⟨congrArg (List.map o.expand) he,?_,hc⟩
    intro p hp
    change p ∈ s.1.map o.expand at hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    have hr' : r ∈ R := by
      unfold s at hr
      rw [three_tally_spec] at hr
      exact (List.mem_filter.mp hr).1
    exact three_expand_small o r (hs r hr').1
  have output : S =
      (threeOrders.flatMap (fun o => (run o).1),
       (threeOrders.map fun o => (run o).2).sum) :=
    three_collect_runs run threeOrders
  have cost : S.2 ≤ 6*(N*(3*H)) := by
    rw [output]
    exact three_scan_sum_le threeOrders (fun o => (run o).2)
      (N*(3*H)) (fun o _ => (spec o).2.2)
  have small (p : ℕ × ℕ × ℕ) (hp : p ∈ S.1) :
      p.1 < 2^H ∧ p.2.1 < 2^H ∧ p.2.2 < 2^H := by
    rw [output] at hp
    obtain ⟨o,_,hr⟩ := List.mem_flatMap.mp hp
    exact (spec o).2.1 p hr
  have eq : S.1 = threeUnsortedHits B q K W l T := by
    rw [output]
    exact congrArg (fun f : ThreeOrder → List (ℕ × ℕ × ℕ) =>
      threeOrders.flatMap f) (funext fun o => (spec o).1)
  obtain ⟨hl,hs,he⟩ := three_unsorted_hits hB hq l
    ((three_order_load_iff l K).mpr hK) hT
  rw [eq] at small
  refine ⟨cost,?_⟩
  rw [eq]
  exact ⟨hl,fun p hp => ⟨hs p hp,small p hp⟩,he⟩

end
end FixedQuery.Astra
