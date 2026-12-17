import Extensions.ThinDecoder
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int

/-! The signed pool of the thin-branch decoder is the nonnegative
range of a single monic integral linear recurrence. This proof works
for every exponent, independently of any simultaneous hits. -/
namespace Extensions.ThinRecurrence
open ThinDecoder Submodule

abbrev Seq := ℕ → ℤ

def shift (f : Seq) (k : ℕ) : Seq := fun n => f (n+k)

/-- All translates lie in some finitely generated integral module. -/
def FiniteShifts (f : Seq) : Prop :=
  ∃ S : Submodule ℤ Seq, S.FG ∧ ∀ k, shift f k ∈ S

def Recurrence (f : Seq) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∃ c : Fin r → ℤ, ∀ n : ℕ, f (n+r) = ∑ i, c i * f (n+i.val)

variable {f g : Seq}

theorem FiniteShifts.recurrence (h : FiniteShifts f) : Recurrence f := by
  obtain ⟨S,fg,inc⟩ := h
  let T := span ℤ (Set.range (shift f))
  have p : T ≤ S := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact inc i)
  have noeth : IsNoetherian ℤ S := isNoetherian_of_fg_of_noetherian S fg
  have nt : IsNoetherian ℤ T := isNoetherian_of_le p
  have small : T.FG := by
    have d := (IsNoetherian.noetherian (⊤ : Submodule ℤ T)).map T.subtype
    simpa only [Submodule.map_top,range_subtype] using d
  obtain ⟨s,sub,e⟩ := (fg_span_iff_fg_span_finset_subset (Set.range (shift f))).mp small
  have reach (x : s) : ∃ k, shift f k = x.val := sub x.property
  choose k hk using reach
  obtain ⟨B,hB⟩ := (Set.finite_range k).bddAbove
  let v (i : Fin (B+1)) := shift f i.val
  have a : shift f (B+1) ∈ span ℤ (Set.range v) := by
    have d : shift f (B+1) ∈ span ℤ (Set.range (shift f)) := subset_span (Set.mem_range_self _)
    rw [e] at d
    refine span_mono ?_ d
    intro x hx
    let y : s := ⟨x,hx⟩
    exact ⟨⟨k y,Nat.lt_succ_of_le (hB (Set.mem_range_self y))⟩,hk y⟩
  obtain ⟨c,w⟩ := (mem_span_range_iff_exists_fun ℤ).mp a
  refine ⟨B+1,Nat.succ_pos _,c,fun n => ?_⟩
  have d := congrFun w.symm n
  rw [Finset.sum_apply] at d
  simpa only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id,shift,v] using d

theorem FiniteShifts.add (a : FiniteShifts f) (b : FiniteShifts g) :
    FiniteShifts (fun n => f n + g n) := by
  obtain ⟨S,h,g₁⟩ := a
  obtain ⟨T,k,g₂⟩ := b
  refine ⟨S ⊔ T,h.sup k,fun i => ?_⟩
  exact add_mem (mem_sup_left (g₁ i)) (mem_sup_right (g₂ i))

theorem FiniteShifts.sub (a : FiniteShifts f) (b : FiniteShifts g) :
    FiniteShifts (fun n => f n - g n) := by
  obtain ⟨S,h,g₁⟩ := a
  obtain ⟨T,k,g₂⟩ := b
  refine ⟨S ⊔ T,h.sup k,fun i => ?_⟩
  exact sub_mem (mem_sup_left (g₁ i)) (mem_sup_right (g₂ i))

theorem FiniteShifts.mul (a : FiniteShifts f) (b : FiniteShifts g) :
    FiniteShifts (fun n => f n * g n) := by
  obtain ⟨S,h,g₁⟩ := a
  obtain ⟨T,k,g₂⟩ := b
  exact ⟨S*T,h.mul k,fun i => mul_mem_mul (g₁ i) (g₂ i)⟩

theorem constant (c : ℤ) : FiniteShifts (fun _ => c) :=
  ⟨_,fg_span_singleton (fun _ : ℕ => c),fun _ => subset_span (Set.mem_singleton _)⟩

theorem FiniteShifts.pow (a : FiniteShifts f) (m : ℕ) :
    FiniteShifts (fun n => f n ^ m) := by
  induction m with
  | zero => simpa using constant 1
  | succ m ih => simpa only [pow_succ] using ih.mul a

theorem geo (c : ℤ) : FiniteShifts (fun n => c^n) := by
  let u : Seq := fun n => c^n
  refine ⟨_,fg_span_singleton u,fun k => ?_⟩
  have d : u ∈ span ℤ ({u} : Set Seq) := subset_span (Set.mem_singleton _)
  convert (span ℤ ({u} : Set Seq)).smul_mem (c^k) d using 1
  funext n
  simp [u,shift,pow_add,mul_comm]

theorem index : FiniteShifts (fun n => (n:ℤ)) := by
  let u : Seq := fun i => i
  let e : Seq := fun _ => 1
  let S := span ℤ ({u} : Set Seq) ⊔ span ℤ ({e} : Set Seq)
  refine ⟨S,(fg_span_singleton u).sup (fg_span_singleton e),fun k => ?_⟩
  have hu : u ∈ S := mem_sup_left (subset_span (Set.mem_singleton _))
  have he : e ∈ S := mem_sup_right (subset_span (Set.mem_singleton _))
  convert S.add_mem hu (S.smul_mem (k:ℤ) he) using 1
  funext n
  simp [u,e,shift]

theorem gaussian_real (j : GroupId) :
    FiniteShifts (fun n => (gaussian j n).1) := by
  let r : Seq := fun n => (gaussian j n).1
  let i : Seq := fun n => (gaussian j n).2
  let S := span ℤ ({r} : Set Seq) ⊔ span ℤ ({i} : Set Seq)
  suffices g : ∀ k, shift r k ∈ S ∧ shift i k ∈ S from
    ⟨S,(fg_span_singleton r).sup (fg_span_singleton i),fun k => (g k).1⟩
  intro k
  induction k with
  | zero =>
    exact ⟨mem_sup_left (subset_span (Set.mem_singleton _)),
      mem_sup_right (subset_span (Set.mem_singleton _))⟩
  | succ k ih =>
    constructor
    · convert S.sub_mem (S.smul_mem (re j) ih.1) (S.smul_mem (im j) ih.2) using 1
      funext n
      simp only [shift,r,i,Nat.add_succ,gaussian,Pi.sub_apply,Pi.smul_apply]
      simp only [zsmul_eq_mul,Int.cast_id]
    · convert S.add_mem (S.smul_mem (im j) ih.1) (S.smul_mem (re j) ih.2) using 1
      funext n
      simp only [shift,r,i,Nat.add_succ,gaussian,Pi.add_apply,Pi.smul_apply]
      simp only [zsmul_eq_mul,Int.cast_id]

theorem values_finite (m : ℕ) (j : GroupId) : FiniteShifts (values m j) := by
  have a := (geo ((d j:ℤ)^m)).sub (((constant 2).mul index).mul
    (((geo (d j)).sub (gaussian_real j)).pow m))
  change FiniteShifts (fun n => values m j n)
  simpa only [values,pow_mul] using a

theorem off_finite (q : Slot) : FiniteShifts (fun n => (off q n:ℤ)) := by
  unfold off
  split_ifs
  · simpa using constant 0
  · exact index
  · simpa using (constant 2).mul index
  · simpa using index.pow 2
  · simpa using (constant 2).mul (index.pow 2)

def row (m : ℕ) (j : GroupId) (q : Slot) (n : ℕ) : ℤ :=
  15*((base m:ℤ)^n * values m j n + off q n) + tag j q

theorem row_finite (m : ℕ) (j : GroupId) (q : Slot) : FiniteShifts (row m j q) :=
  ((constant 15).mul (((geo (base m)).mul (values_finite m j)).add
    (off_finite q))).add (constant (tag j q))

/-- Insert fourteen zeros per term and choose the occupied residue. -/
def insertMap (a r : Fin 15) : Seq →ₗ[ℤ] Seq where
  toFun f n := if (n+r.val)%15 = a.val then f ((n+r.val)/15) else 0
  map_add' f g := by funext n; simp only [Pi.add_apply]; split <;> simp
  map_smul' c f := by funext n; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

theorem FiniteShifts.insert (a : Fin 15) (h : FiniteShifts f) :
    FiniteShifts (insertMap a 0 f) := by
  obtain ⟨S,fg,inc⟩ := h
  let T (r : Fin 15) := S.map (insertMap a r)
  refine ⟨⨆ r, T r,fg_iSup T (fun r => fg.map _),fun k => ?_⟩
  let r : Fin 15 := ⟨k%15,by omega⟩
  apply mem_iSup_of_mem r
  refine ⟨shift f (k/15),inc _,?_⟩
  funext n
  have u : (n+r.val)%15 = (n+k)%15 := by unfold r; simp
  have z : (n+r.val)/15 + k/15 = (n+k)/15 := by unfold r; dsimp; omega
  simp [insertMap,shift,u,z]

theorem sum_finite {ι : Type} (s : Finset ι) (u : ι → Seq)
    (h : ∀ i, FiniteShifts (u i)) :
    FiniteShifts (fun n => ∑ i ∈ s, u i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant 0
  | @insert a s e ih =>
    simpa only [Finset.sum_insert e] using (h a).add ih

def pos (j : GroupId) (q : Slot) : Fin 15 := ⟨tag j q,by unfold tag; omega⟩

def sequence (m n : ℕ) : ℤ :=
  ∑ j : GroupId, ∑ q : Slot, insertMap (pos j q) 0 (row m j q) n

theorem recurrence (m : ℕ) : Recurrence (sequence m) := by
  apply FiniteShifts.recurrence
  exact sum_finite Finset.univ
    (fun j n => ∑ q : Slot, insertMap (pos j q) 0 (row m j q) n)
    (fun j => sum_finite Finset.univ
      (fun q => insertMap (pos j q) 0 (row m j q)) (fun q => (row_finite m j q).insert _))

theorem at_row (m n : ℕ) (j : GroupId) (q : Slot) :
    sequence m (15*n+tag j q) = row m j q n := by
  have item (i : GroupId) (s : Slot) :
      insertMap (pos i s) 0 (row m i s) (15*n+tag j q) =
      if i=j ∧ s=q then row m i s n else 0 := by
    have r : (15*n+tag j q)%15 = tag j q := by unfold tag; omega
    have t : (15*n+tag j q)/15 = n := by unfold tag; omega
    have w : tag j q = tag i s ↔ i=j ∧ s=q := by
      unfold tag
      simp only [Fin.ext_iff]
      omega
    simp [insertMap,pos,r,t,w]
  unfold sequence
  simp only [item]
  simp [ite_and]

theorem range_iff (m x : ℕ) :
    pool (base m) (values m) x ↔ ∃ n : ℕ, (x:ℤ) = sequence m n := by
  constructor
  · rintro ⟨j,q,n,h⟩
    exact ⟨15*n+tag j q,by rw [at_row]; exact h⟩
  · rintro ⟨n,h⟩
    let j : GroupId := ⟨n%15/5,by omega⟩
    let q : Slot := ⟨n%5,by omega⟩
    have idx : 15*(n/15)+tag j q = n := by simp only [tag,j,q]; omega
    exact ⟨j,q,n/15,h.trans (by have a := at_row m (n/15) j q; rw [idx] at a; exact a)⟩

theorem realized (m : ℕ) :
    ∃ f : ℕ → ℤ, (∃ r : ℕ, 0 < r ∧ ∃ c : Fin r → ℤ,
      ∀ n : ℕ, f (n+r) = ∑ i, c i * f (n+i.val)) ∧
      ∀ x : ℕ, pool (base m) (values m) x ↔ ∃ n : ℕ, (x:ℤ) = f n :=
  ⟨sequence m,recurrence m,range_iff m⟩

end Extensions.ThinRecurrence
