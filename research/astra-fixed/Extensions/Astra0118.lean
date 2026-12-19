import Extensions.Astra0117

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem three_gap_floor_ray {B q F E e : ℕ} (l : List ThreeTest) (m : ℕ)
    (he : e ≤ E) (hf : 0 < F) :
    threeGapFloor B m e l ≤ threeRay B (threeLoad l).1 F E q + F := by
  have h := three_gap_floor_bound (B := B) (m := m)
    (Nat.mul_le_mul_left (threeLoad l).1 he)
  unfold threeRay
  rw [Nat.mul_add (threeLoad l).1 F E]
  omega

def threeSharedAtom (B q K F m d e : ℕ) (x y z : ℤ) : ThreeTest → Bool
  | .sign a b c s =>
      if d ≤ F then
        threeSignBool (threeSlope B d e a b c * (m : ℤ) +
          threeIntercept B d e a b) s
      else threeSignBool (threeEdgeSign B K m d e a b c) s
  | .residue a b c r => decide ((q : ℤ) ∣ a*x + b*y + c*z - r)

def threeMeter (B q K F T : ℕ) (l : List ThreeTest)
    (p : ℕ × ℕ × ℕ) : Bool × ℕ :=
  let m := p.1
  let d := p.2.1
  let e := p.2.2
  let x := threePowTrace B q (m+d+e)
  let y := threePowTrace B q (m+d)
  let z := threePowTrace B q m
  (decide (T ≤ m) && l.all (threeSharedAtom B q K F m d e
    (((m+d+e : ℕ) : ℤ) * x.1) (((m+d : ℕ) : ℤ) * y.1) ((m : ℤ) * z.1)),
    x.2 + (y.2 + z.2))

theorem three_meter_check {B : ℕ} (hB : 2 ≤ B)
    (q K F T : ℕ) (l : List ThreeTest) (m d e : ℕ) :
    (threeMeter B q K F T l (m,d,e)).1 =
      (decide (T ≤ m) && (if d ≤ F then threeCheck B q l m d e
        else threeEdgeCheck B q K l m d e)) := by
  let atom := threeSharedAtom B q K F m d e
    (threeModReading B q (m+d+e)) (threeModReading B q (m+d))
    (threeModReading B q m)
  change (decide (T ≤ m) && l.all atom) = _
  apply congrArg (fun b : Bool => decide (T ≤ m) && b)
  split
  · rename_i hd
    have ha (t : ThreeTest) : atom t = true ↔ t.holds B q m d e := by
      cases t with
      | sign a b c s =>
        unfold atom
        rw [threeSharedAtom,if_pos hd,three_sign_bool,ThreeTest.holds,
          ← three_affine_sign hB]
      | residue a b c r =>
        unfold atom
        rw [threeSharedAtom,decide_eq_true_iff,ThreeTest.holds]
        exact three_mod_row B q _ _ _ a b c r
    have eqBool (x y : Bool) (h : x = true ↔ y = true) : x = y := by
      cases x <;> cases y <;> simp at h ⊢
    apply eqBool
    rw [List.all_eq_true,three_check_spec hB]
    exact ⟨fun h t ht => (ha t).mp (h t ht),
      fun h t ht => (ha t).mpr (h t ht)⟩
  · rename_i hd
    have he : atom = threeEdgeAtom B q K m d e := by
      funext t
      cases t with
      | sign a b c s =>
        unfold atom
        rw [threeSharedAtom,if_neg hd,threeEdgeAtom]
      | residue a b c r => rfl
    rw [he,threeEdgeCheck]

def threeTally {α : Type} (run : α → Bool × ℕ) : List α → List α × ℕ
  | [] => ([],0)
  | x :: xs =>
      let v := run x
      let w := threeTally run xs
      (if v.1 then x :: w.1 else w.1, v.2 + w.2)

theorem three_tally_spec {α : Type} (run : α → Bool × ℕ) (s : List α) :
    threeTally run s =
      (s.filter (fun x => (run x).1), (s.map fun x => (run x).2).sum) := by
  induction s with
  | nil => simp [threeTally]
  | cons x xs ih => simp [threeTally,ih,List.filter_cons]

theorem three_measured_scan {B q K W J T : ℕ} {l : List ThreeTest}
    (hB : 2 ≤ B) (hq : 0 < q) (hJ : B ≤ 2^J)
    (hK : (threeLoad l).1 < 2^K) (hT : T < 2^W) :
    let E := K+q+q*q
    let D := K+K+E+W
    let F := D+q*q*(q*q)
    let H := threeIndexBits J K F
    let R := threeRawScan B q K W l T
    let S := threeTally (threeMeter B q K F T l) R
    S.1 = threeActualHits B q K W l T ∧
    (∀ p ∈ R, p.1+p.2.1+p.2.2 < 2^H ∧ p.2.2 ≤ E ∧
      B^(min p.2.1 F+p.2.2) ≤ 2^(J*(F+E))) ∧
    S.2 ≤ ((E+1)*(F+1)*(q+q*q) + (E+1)*(q*(q*q)))*(3*H) := by
  intro E D F H R S
  have hf : 0 < F := by unfold F D E; omega
  have hsize : ∀ p ∈ R, p.1+p.2.1+p.2.2 < 2^H ∧ p.2.2 ≤ E ∧
      B^(min p.2.1 F+p.2.2) ≤ 2^(J*(F+E)) := by
    rintro ⟨m,d,e⟩ hp
    obtain ⟨he,_,h⟩ := three_raw_index_budget hB hJ hK hT hp
    refine ⟨?_,he,?_⟩
    · rcases h with h | ⟨_,_,hbad⟩
      · exact h
      · exact False.elim (not_lt_of_ge
          (three_gap_floor_ray (B := B) (q := q) l m he hf) hbad)
    · rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega : 0 < B)
        (Nat.add_le_add (min_le_right d F) he)).trans (Nat.pow_le_pow_left hJ _)
  unfold S
  rw [three_tally_spec]
  refine ⟨?_,hsize,?_⟩
  · have hkeep : (fun p => (threeMeter B q K F T l p).1) =
        (fun p : ℕ × ℕ × ℕ => decide (T ≤ p.1) &&
          (if p.2.1 ≤ F then threeCheck B q l p.1 p.2.1 p.2.2
           else threeEdgeCheck B q K l p.1 p.2.1 p.2.2)) := by
      funext p
      rcases p with ⟨m,d,e⟩
      exact three_meter_check hB q K F T l m d e
    rw [hkeep]
    rfl
  · let probe (p : ℕ × ℕ × ℕ) :=
      [p.1+p.2.1+p.2.2, p.1+p.2.1, p.1]
    have hc : ∀ p ∈ R, (probe p).length ≤ 3 := by
      intro p _
      exact le_refl 3
    have hi : ∀ p ∈ R, ∀ i ∈ probe p, i ≤ p.1+p.2.1+p.2.2 := by
      intro p _ i h
      simp only [probe,List.mem_cons,List.not_mem_nil,or_false] at h
      omega
    have hb := (three_batch_depth B q H 3 R probe
      (fun p hp => (hsize p hp).1) hc hi).trans
        (Nat.mul_le_mul_right (3*H) (three_raw_scan_length B q K W l T))
    simpa only [threeMeter,probe,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero] using hb

end
end FixedQuery.Astra
