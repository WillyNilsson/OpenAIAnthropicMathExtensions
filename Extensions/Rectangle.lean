import Extensions.Certificate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! The exact low-rank approximation problem for pairwise row-disjoint and
column-disjoint rectangles of ones, with unrestricted integral multiples
of an integer modulus as an additional correction. The proof uses a
triangular minor after reducing the output modulo the given modulus. -/

namespace Extensions.Rectangle
open Finset Matrix
noncomputable section

variable {I m n : Type*} [LinearOrder I] [Fintype I] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- A choice of rows and columns giving a triangular minor outside a set
of block indices whose total area is paid for by the loss matrix. -/
theorem select_triangle (row : I → Finset m) (col : I → Finset n)
    (hr : ∀ i, (row i).Nonempty)
    (rd : (Set.univ : Set I).PairwiseDisjoint row)
    (cd : (Set.univ : Set I).PairwiseDisjoint col)
    (ord : Monotone fun i => (row i).card) (loss : m → n → ℕ) :
    ∃ S : Finset I,
      (∑ i ∈ univ \ S, (row i).card * (col i).card) ≤ ∑ u, ∑ v, loss u v ∧
      ∃ (r : S → m) (c : S → n),
        (∀ i : S, r i ∈ row i.val) ∧ (∀ i : S, c i ∈ col i.val) ∧ ∀ i j : S, j ≤ i → loss (r i) (c j) = 0 := by
  classical
  choose r hmem hmin using fun i => exists_min_image (row i) (fun u => ∑ v, loss u v) (hr i)
  let score := fun v => ∑ i, (row i).card * loss (r i) v
  have total : (∑ v, score v) ≤ ∑ u, ∑ v, loss u v := by
    unfold score
    rw [sum_comm]
    refine le_trans (b := ∑ i, ∑ u ∈ row i, ∑ v, loss u v) (sum_le_sum ?_) ?_
    · intro i _
      rw [← mul_sum]
      have h := sum_le_sum (s := row i) (fun u hu => hmin i u hu)
      simpa only [sum_const, smul_eq_mul] using h
    · have h : (↑(univ : Finset I) : Set I).PairwiseDisjoint row := by simpa using rd
      rw [← sum_biUnion h]
      exact sum_le_sum_of_subset (subset_univ _)
  let S := univ.filter (fun j => ∃ v ∈ col j, ∀ i, j ≤ i → loss (r i) v = 0)
  have pay : ∀ j ∈ univ \ S, (row j).card * (col j).card ≤ ∑ v ∈ col j, score v := by
    intro j hj
    have no := (mem_sdiff.mp hj).2
    have b : ∀ v ∈ col j, (row j).card ≤ score v := by
      intro v hv
      have fail : ¬∀ i, j ≤ i → loss (r i) v = 0 :=
        fun all => no (mem_filter.mpr ⟨mem_univ _,v,hv,all⟩)
      push Not at fail
      obtain ⟨i,hij,hi⟩ := fail
      have ht : (row i).card ≤ (row i).card * loss (r i) v := by
        simpa using Nat.mul_le_mul_left (row i).card (Nat.one_le_iff_ne_zero.mpr hi)
      exact (ord hij).trans (ht.trans (single_le_sum (f := fun l => (row l).card * loss (r l) v)
        (fun _ _ => Nat.zero_le _) (mem_univ i)))
    rw [mul_comm]
    simpa only [sum_const, smul_eq_mul] using sum_le_sum b
  refine ⟨S, ?_, ?_⟩
  · have dis : (↑(univ \ S) : Set I).PairwiseDisjoint col := cd.subset (Set.subset_univ _)
    apply le_trans (sum_le_sum pay)
    rw [← sum_biUnion dis]
    exact (sum_le_sum_of_subset (subset_univ _)).trans total
  have pick : ∀ j : S, ∃ v ∈ col j.val, ∀ i, j.val ≤ i → loss (r i) v = 0 :=
    fun j => (mem_filter.mp j.property).2
  choose c hc hzero using pick
  exact ⟨fun i => r i.val,c,fun i => hmem i.val,hc,fun i j h => hzero j i.val h⟩

omit [Fintype I] [DecidableEq m] [DecidableEq n] [Fintype m] in
/-- Over any nontrivial residue ring, upper triangularity with diagonal
one certifies a nonzero real minor of the original integral matrix. -/
theorem lift_rank (Z : Matrix m n ℤ) {L : Type*} [CommRing L] [Nontrivial L]
    (φ : ℤ →+* L) (S : Finset I) (r : S → m) (c : S → n)
    (diag : ∀ i : S, φ (Z (r i) (c i)) = 1)
    (low : ∀ i j : S, j < i → φ (Z (r i) (c j)) = 0) :
    S.card ≤ (Z.map (Int.castRingHom ℝ)).rank := by
  let B := Z.submatrix r c
  have upper : (φ.mapMatrix B).IsUpperTriangular := fun i j h => low i j h
  have d : φ B.det = 1 := by
    rw [RingHom.map_det, det_of_isUpperTriangular upper]
    exact prod_eq_one fun i _ => diag i
  have nz : B.det ≠ 0 := by
    intro he
    rw [he,map_zero] at d
    exact zero_ne_one d
  let R := Int.castRingHom ℝ
  have dn : (R.mapMatrix B).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr nz
  have le := rank_submatrix_le (Z.map R) r c
  change (R.mapMatrix B).rank ≤ _ at le
  rw [rank_of_det_ne_zero dn,Fintype.card_coe] at le
  exact le

/-- A rank lower bound from arbitrary nonnegative integer losses.
Only the entries on and below the diagonal of blocks are constrained. -/
theorem residue_lower (row : I → Finset m) (col : I → Finset n)
    (hr : ∀ i, (row i).Nonempty)
    (rd : (Set.univ : Set I).PairwiseDisjoint row)
    (cd : (Set.univ : Set I).PairwiseDisjoint col)
    (ord : Monotone fun i => (row i).card) (loss : m → n → ℕ)
    (Z : Matrix m n ℤ) {L : Type*} [CommRing L] [Nontrivial L] (φ : ℤ →+* L)
    (honest : ∀ i j, j ≤ i → ∀ u ∈ row i, ∀ v ∈ col j, loss u v = 0 →
                          φ (Z u v) = if i = j then 1 else 0) :
    ∃ S : Finset I, S.card ≤ (Z.map (Int.castRingHom ℝ)).rank ∧
      (∑ i ∈ univ \ S, (row i).card * (col i).card) ≤ ∑ u, ∑ v, loss u v := by
  obtain ⟨S,paid,r,c,hr',hc',hz⟩ := select_triangle row col hr rd cd ord loss
  refine ⟨S, lift_rank Z φ S r c ?_ ?_, paid⟩
  · intro i
    simpa using honest i.val i.val le_rfl _ (hr' i) _ (hc' i) (hz i i le_rfl)
  · intro i j h
    have ne : i.val ≠ j.val := ne_of_gt h
    simpa only [if_neg ne] using honest i.val j.val h.le _ (hr' i) _ (hc' j) (hz i j h.le)

def cell (row : I → Finset m) (col : I → Finset n) (i : I) (u : m) (v : n) : ℤ :=
  if u ∈ row i ∧ v ∈ col i then 1 else 0

def blocks (row : I → Finset m) (col : I → Finset n) (S : Finset I) : Matrix m n ℤ :=
  Matrix.of fun u v => ∑ i ∈ S, cell row col i u v

def cost (Y Z : Matrix m n ℤ) := ∑ u, ∑ v, (Y u v - Z u v).natAbs ^ 2

omit [Fintype I] [Fintype m] [Fintype n] in
private lemma unit_cell (row : I → Finset m) (col : I → Finset n)
    (rd : (Set.univ : Set I).PairwiseDisjoint row)
    (S : Finset I) (i : I) {u : m} {v : n} (hu : u ∈ row i) :
    blocks row col S u v = if i ∈ S ∧ v ∈ col i then 1 else 0 := by
  simp only [blocks, Matrix.of_apply]
  have z : ∀ a ∈ S, a ≠ i → cell row col a u v = 0 := by
    intro a _ ne
    have d := rd (Set.mem_univ a) (Set.mem_univ i) ne
    have h : u ∉ row a := fun x => disjoint_left.mp d x hu
    simp [cell,h]
  by_cases hi : i ∈ S
  · rw [sum_eq_single_of_mem i hi z]
    simp [cell,hu,hi]
  rw [sum_eq_zero (fun a ha => z a ha (fun e => hi (e ▸ ha)))]
  simp [hi]

omit [LinearOrder I] [Fintype I] [Fintype m] in
/-- Keeping any set of rectangles gives a product through that many columns. -/
theorem rank_blocks (row : I → Finset m) (col : I → Finset n) (S : Finset I) :
    ((blocks row col S).map (Int.castRingHom ℝ)).rank ≤ S.card := by
  let L : Matrix m S ℝ := Matrix.of fun u i => if u ∈ row i.val then 1 else 0
  let R : Matrix S n ℝ := Matrix.of fun i v => if v ∈ col i.val then 1 else 0
  have fac : (blocks row col S).map (Int.castRingHom ℝ) = L * R := by
    ext u v
    rw [Matrix.map_apply, Matrix.mul_apply]
    simp only [blocks, Matrix.of_apply, map_sum]
    rw [← sum_attach S]
    apply sum_congr rfl
    intro i _
    simp only [cell,L,R,Matrix.of_apply]
    split_ifs <;> simp_all
  rw [fac]
  have le := (rank_mul_le_left L R).trans (rank_le_card_width L)
  simpa using le

omit [Fintype m] [Fintype n] in
private lemma residual (row : I → Finset m) (col : I → Finset n)
    (rd : (Set.univ : Set I).PairwiseDisjoint row)
    (S : Finset I) (u : m) (v : n) :
    ((blocks row col univ u v - blocks row col S u v).natAbs ^ 2 : ℤ)
    = ∑ i ∈ univ \ S, cell row col i u v := by
  have e : blocks row col univ u v - blocks row col S u v = blocks row col (univ \ S) u v := by
    simp only [blocks, Matrix.of_apply, sub_eq_iff_eq_add]
    exact (sum_sdiff (subset_univ S)).symm
  rw [e]
  change ((blocks row col (univ \ S) u v).natAbs ^ 2 : ℤ) = blocks row col (univ \ S) u v
  by_cases h : ∃ i, u ∈ row i
  · obtain ⟨i,hi⟩ := h
    rw [unit_cell row col rd _ i hi]
    split <;> simp
  have z : blocks row col (univ \ S) u v = 0 := by
    apply sum_eq_zero
    intro i _
    simp [cell,show u ∉ row i from fun hu => h ⟨i,hu⟩]
  rw [z]
  simp

omit [LinearOrder I] [Fintype I] in
private lemma cell_area (row : I → Finset m) (col : I → Finset n) (i : I) :
    (∑ u, ∑ v, cell row col i u v) = ((row i).card:ℤ) * (col i).card := by
  have f : ∀ u, (∑ v, cell row col i u v) = if u ∈ row i then ((col i).card:ℤ) else 0 := by
    intro u
    by_cases h : u ∈ row i
    · simp [cell,h]
    · simp [cell,h]
  simp_rw [f]
  simp

/-- At the matching upper bound, the squared error is precisely the sum
of the omitted block areas. -/
theorem truncation_cost (row : I → Finset m) (col : I → Finset n)
    (rd : (Set.univ : Set I).PairwiseDisjoint row) (S : Finset I) :
    cost (blocks row col univ) (blocks row col S) =
      ∑ i ∈ univ \ S, (row i).card * (col i).card := by
  unfold cost
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul]
  simp_rw [residual row col rd S]
  calc
    _ = ∑ u, ∑ i ∈ univ \ S, ∑ v, cell row col i u v := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i ∈ univ \ S, ∑ u, ∑ v, cell row col i u v := sum_comm
    _ = _ := sum_congr rfl fun i _ => cell_area row col i

/-- Uniform in the modulus, including composite moduli. Rank is real
rank. Cost is the exact sum of squares in the integers. -/
theorem integer_lower (row : I → Finset m) (col : I → Finset n)
    (hr : ∀ i, (row i).Nonempty)
    (rd : (Set.univ : Set I).PairwiseDisjoint row)
    (cd : (Set.univ : Set I).PairwiseDisjoint col)
    (ord : Monotone fun i => (row i).card)
    (d : ℕ) (hd : 1 < d) (Z G : Matrix m n ℤ) :
    ∃ S : Finset I, S.card ≤ (Z.map (Int.castRingHom ℝ)).rank ∧
      (∑ i ∈ univ \ S, (row i).card * (col i).card) ≤
          cost (blocks row col univ) (Z + (d:ℤ) • G) := by
  have : Fact (1 < d) := ⟨hd⟩
  let φ := Int.castRingHom (ZMod d)
  let Y := blocks row col univ
  let X := Z + (d:ℤ) • G
  let loss := fun u v => (Y u v - X u v).natAbs ^ 2
  apply residue_lower row col hr rd cd ord loss Z φ
  intro i j _ u hu v hv hz
  have eq : Y u v = X u v := by
    simp only [loss, pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0), Int.natAbs_eq_zero, sub_eq_zero] at hz
    exact hz
  have e : φ (X u v) = φ (Z u v) := by
    simp [X,φ]
  rw [← e, ← eq]
  unfold Y
  rw [unit_cell row col rd _ i hu]
  by_cases h : i = j
  · subst j
    simp [hv]
  have no : v ∉ col i := fun hi => disjoint_left.mp (cd (Set.mem_univ _) (Set.mem_univ _) h) hi hv
  simp [no,h]

/-- Exact error/rank tradeoff with an unrestricted d-divisible correction.
The right side is a finite block-selection problem and involves no matrices. -/
theorem integer_optimum (row : I → Finset m) (col : I → Finset n)
    (hr : ∀ i, (row i).Nonempty)
    (rd : (Set.univ : Set I).PairwiseDisjoint row)
    (cd : (Set.univ : Set I).PairwiseDisjoint col)
    (ord : Monotone fun i => (row i).card) (d : ℕ) (hd : 1 < d)
    (R budget : ℕ) :
    (∃ Z G : Matrix m n ℤ, (Z.map (Int.castRingHom ℝ)).rank ≤ R ∧
        cost (blocks row col univ) (Z + (d:ℤ) • G) ≤ budget) ↔
    (∃ S : Finset I, S.card ≤ R ∧
        (∑ i ∈ univ \ S, (row i).card * (col i).card) ≤ budget) := by
  constructor
  · rintro ⟨Z,G,hz,hg⟩
    obtain ⟨S,hs,paid⟩ := integer_lower row col hr rd cd ord d hd Z G
    exact ⟨S,hs.trans hz,paid.trans hg⟩
  rintro ⟨S,hs,paid⟩
  refine ⟨blocks row col S,0,(rank_blocks row col S).trans hs,?_⟩
  rw [smul_zero,add_zero,truncation_cost row col rd S]
  exact paid

end
end Extensions.Rectangle
