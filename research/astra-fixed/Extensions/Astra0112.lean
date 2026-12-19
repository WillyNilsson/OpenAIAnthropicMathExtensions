import Extensions.Astra0111

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Raw
open Nat.Partrec (Code)

variable {R J : Type} {n B : ℕ}

def AffineBoxData.tall (D : AffineBoxData R J n) :
    AffineBoxData (Option R) J (n+1) where
  matrix z i j := match i with
    | none => Fin.cases (motive := fun _ => ℤ) (-1) (fun _ => 1) j
    | some r => Fin.cases (motive := fun _ => ℤ) 0 (D.matrix z r) j
  col j := (D.col j).succ
  origin z i := match i with
    | none => 0
    | some r => D.origin z r
  slope _ i := match i with
    | none => 1
    | some _ => 0
  matrix_comp i j := by
    cases i with
    | none => exact line_int_const _
    | some r =>
      cases j using Fin.cases with
      | zero => exact line_int_const 0
      | succ j => exact D.matrix_comp r j
  origin_comp i := by
    cases i with
    | none => exact line_int_const 0
    | some r => exact D.origin_comp r
  slope_comp i := line_int_const _

theorem AffineBoxData.tall_mem (D : AffineBoxData R J n)
    (B z b t : ℕ) (x : Vec n) :
    lineCons t x ∈ D.tall.fiber B z b ↔
      x ∈ D.fiber B z 0 ∧ (∑ j, x j) = b + t := by
  have first :
      (∑ j, D.tall.matrix z none j * ((lineCons t x j : ℕ) : ℤ)) =
        D.tall.origin z none + (b : ℤ) * D.tall.slope z none ↔
      (∑ j, x j) = b + t := by
    have cast : (∑ j, (x j : ℤ)) = ((∑ j, x j : ℕ) : ℤ) := by simp
    simp [tall,lineCons,Fin.sum_univ_succ]
    omega
  have old (i : R) :
      (∑ j, D.tall.matrix z (some i) j * ((lineCons t x j : ℕ) : ℤ)) =
        D.tall.origin z (some i) + (b : ℤ) * D.tall.slope z (some i) ↔
      (∑ j, D.matrix z i j * (x j : ℤ)) =
        D.origin z i + ((0 : ℕ) : ℤ) * D.slope z i := by
    simp [tall,lineCons,Fin.sum_univ_succ]
  constructor
  · rintro ⟨rows,cols⟩
    refine ⟨⟨fun i => (old i).mp (rows (some i)),?_⟩,first.mp (rows none)⟩
    intro j
    simpa [tall,lineCons] using cols j
  · rintro ⟨⟨rows,cols⟩,sum⟩
    constructor
    · intro i
      cases i with
      | none => exact first.mpr sum
      | some r => exact (old r).mpr (rows r)
    · intro j
      simpa [tall,lineCons] using cols j

theorem AffineBoxData.tall_expand (D : AffineBoxData R J n)
    (B z b : ℕ) (y : Vec (n+1)) :
    y ∈ D.tall.fiber B z b ↔
      ∃ x ∈ D.fiber B z 0, b ≤ (∑ j, x j) ∧
        lineCons ((∑ j, x j) - b) x = y := by
  constructor
  · intro hy
    let x : Vec n := fun j => y j.succ
    have back : lineCons (y 0) x = y := by
      funext j
      cases j using Fin.cases <;> simp [lineCons,x]
    have mem : lineCons (y 0) x ∈ D.tall.fiber B z b := by
      rwa [back]
    obtain ⟨hx,eq⟩ := (D.tall_mem B z b (y 0) x).mp mem
    refine ⟨x,hx,by omega,?_⟩
    rw [eq,Nat.add_sub_cancel_left,back]
  · rintro ⟨x,hx,le,rfl⟩
    exact (D.tall_mem B z b _ x).mpr ⟨hx,(Nat.add_sub_of_le le).symm⟩

theorem AffineBoxData.tall_finite (D : AffineBoxData R J n) (B z : ℕ) :
    (∀ b, (D.tall.fiber B z b).Finite) ↔ (D.fiber B z 0).Finite := by
  constructor
  · intro h
    refine ((h 0).image (fun (y : Vec (n+1)) (j : Fin n) => y j.succ)).subset ?_
    intro x hx
    refine ⟨lineCons (∑ j, x j) x,
      (D.tall_mem B z 0 _ x).mpr ⟨hx,by simp⟩,?_⟩
    funext j
    simp [lineCons]
  · intro h b
    refine (h.image (fun x => lineCons ((∑ j, x j) - b) x)).subset ?_
    intro y hy
    obtain ⟨x,hx,_,eq⟩ := (D.tall_expand B z b y).mp hy
    exact ⟨x,hx,eq⟩

theorem AffineBoxData.tall_unbounded (D : AffineBoxData R J n) (B z : ℕ) :
    (∀ b, (D.tall.fiber B z b).Nonempty) ↔ (D.fiber B z 0).Infinite := by
  constructor
  · intro all h
    let k := h.toFinset.sup (fun x => ∑ j, x j)
    obtain ⟨y,hy⟩ := all (k+1)
    obtain ⟨x,hx,le,_⟩ := (D.tall_expand B z (k+1) y).mp hy
    have bound : (∑ j, x j) ≤ k :=
      Finset.le_sup (f := fun x => ∑ j, x j) (h.mem_toFinset.mpr hx)
    exact Nat.not_succ_le_self k (le.trans bound)
  · intro inf b
    by_contra miss
    apply inf
    refine line_box_finite (F := fun _ _ => D.fiber B z 0)
      (size := fun _ _ => b) (z := 0) (C := 0) ?_ 0
    intro _ x hx
    by_contra h
    have le := Nat.le_of_not_gt h
    exact miss ⟨_,(D.tall_mem B z b ((∑ j, x j) - b) x).mpr
      ⟨hx,(Nat.add_sub_of_le le).symm⟩⟩

theorem line_domain_tall (hB : 2 ≤ B) :
    ∃ (r d : ℕ) (T : Promise.Template r d), ∀ z,
      ((∀ b, ((boxOfTemplate T).tall.fiber B z b).Finite) ↔
        ¬ Runs.InfDomain (Jump.decodeCode z)) ∧
      ((∀ b, ((boxOfTemplate T).tall.fiber B z b).Nonempty) ↔
        Runs.InfDomain (Jump.decodeCode z)) := by
  obtain ⟨r,d,T,_,ok⟩ := line_domain_template hB
  refine ⟨r,d,T,fun z => ?_⟩
  have hf := (ok z 0).2.2.1
  rw [AffineBoxData.tall_finite,AffineBoxData.tall_unbounded,
    boxOfTemplate_fiber,lineProgramDomain_infinite]
  exact ⟨hf.trans not_not.symm,not_congr hf⟩

theorem line_rejection_test (Q : ℕ → Prop) (c : Code)
    (hc : (¬ ∀ b, Q b) → Compiler.Decides c Q) :
    (∀ b, Q b) ↔
      ((∃ b k, 0 ∈ Code.evaln k c b) →
        ∃ b k, 0 ∈ Code.evaln k c b ∧ Q b) := by
  constructor
  · rintro all ⟨b,k,hb⟩
    exact ⟨b,k,hb,all b⟩
  · intro test
    by_contra miss
    obtain ⟨b,hb⟩ := not_forall.mp miss
    have spec := (hc miss).spec
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp ((spec b).mpr hb)
    obtain ⟨i,t,hi,hit⟩ := test ⟨b,k,hk⟩
    exact (spec i).mp (Code.evaln_complete.mpr ⟨t,hi⟩) hit

end
end FixedQuery.Astra
