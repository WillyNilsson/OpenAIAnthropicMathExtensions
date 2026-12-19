import Extensions.Astra0024

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def agePeriodFactor (i : ℕ) : ℕ :=
  (ageReadTest i).1 + (1 - (ageReadTest i).1)

def agePeriod (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i q => agePeriodFactor i * q) n

theorem agePeriod_computable : Computable agePeriod := by
  have hm := fst.comp ageReadTest_computable
  have hf : Computable agePeriodFactor :=
    Primrec.nat_add.to_comp.comp hm
      (Primrec.nat_sub.to_comp.comp (const 1) hm)
  let step (_ : ℕ) (p : ℕ × ℕ) := agePeriodFactor p.1 * p.2
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact Primrec.nat_mul.to_comp.comp (hf.comp (fst.comp snd)) (snd.comp snd)
  exact Computable.nat_rec Computable.id (const 1) hs

theorem agePeriod_pos (n : ℕ) : 0 < agePeriod n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    change 0 < agePeriodFactor n * agePeriod n
    exact Nat.mul_pos (by unfold agePeriodFactor; omega) ih

theorem agePeriod_dvd {i n : ℕ} (hi : i < n) (hm : (ageReadTest i).1 ≠ 0) :
    (ageReadTest i).1 ∣ agePeriod n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (ageReadTest i).1 ∣ agePeriodFactor n * agePeriod n
    by_cases he : i = n
    · subst i
      have hf : agePeriodFactor n = (ageReadTest n).1 := by
        unfold agePeriodFactor
        omega
      rw [hf]
      exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

theorem ageIndexSat_bounded_congr (b : ℕ) (a c : ℕ → List ℕ → Prop)
    (xs : List ℕ)
    (ha : ∀ i, i ≤ b → ∀ us : List ℕ, us.length ≤ b →
      (a i (us ++ xs) ↔ c i (us ++ xs)))
    (z : ℕ) (us : List ℕ) (hz : us.length + z ≤ b) :
    ageIndexSat a z (us ++ xs) ↔ ageIndexSat c z (us ++ xs) := by
  induction z using Nat.strong_induction_on generalizing us with
  | h z ih =>
    cases z with
    | zero =>
      unfold ageIndexSat
      rw [ageTree,ageTree]
      exact ha 0 (by omega) us (by omega)
    | succ k =>
      have d := Nat.lt_succ_of_le (Nat.unpair_right_le k)
      have l := (Nat.unpair_left_le _).trans_lt d
      have r := (Nat.unpair_right_le _).trans_lt d
      unfold ageIndexSat
      rw [ageTree_succ a,ageTree_succ c]
      unfold ageNode
      split
      · exact not_congr (ih _ d us (by omega))
      · split
        · exact and_congr (ih _ l us (by omega)) (ih _ r us (by omega))
        · split
          · apply exists_congr
            intro i
            exact ih _ d (i :: us) (by rw [List.length_cons]; omega)
          · exact ha (k+1) (by omega) us (by omega)

def ageCrosses (a b : ℤ) (y q : ℕ) : Prop :=
  ¬ (0 ≤ a * y + b ↔ 0 ≤ a * y + b - a * q)

theorem ageTestSat_period (B x y q : ℕ) (p : AgeTest) (xs : List ℕ)
    (hq : q ≤ y) (hd : p.1 ≠ 0 → p.1 ∣ q)
    (hc : p.1 = 0 →
      ¬ ageCrosses (ageDiff (ageAffineHead p.2.1))
        (ageMixedEval B (ageMixedTail p.2) x xs) y q) :
    ageTestSat B p (Nat.pair y x) xs ↔
      ageTestSat B p (Nat.pair (y-q) x) xs := by
  have he : ageMixedEval B p.2 (Nat.pair (y-q) x) xs =
      ageDiff (ageAffineHead p.2.1) * y +
        ageMixedEval B (ageMixedTail p.2) x xs -
          ageDiff (ageAffineHead p.2.1) * q := by
    rw [ageMixedEval_split,Nat.cast_sub hq]
    ring
  unfold ageTestSat
  rw [he,ageMixedEval_split]
  by_cases hm : p.1 = 0
  · simp only [hm,if_true]
    exact not_not.mp (hc hm)
  · simp only [hm,if_false]
    have hd' : (p.1 : ℤ) ∣ (q : ℤ) := by
      obtain ⟨k,hk⟩ := hd hm
      exact ⟨(k : ℤ),by rw [hk,Nat.cast_mul]⟩
    have hmul := dvd_mul_of_dvd_right hd' (ageDiff (ageAffineHead p.2.1))
    constructor
    · intro hp
      exact dvd_sub hp hmul
    · intro hp
      simpa only [sub_add_cancel] using dvd_add hp hmul

theorem ageMixed_boundary (B x z y : ℕ) (xs : List ℕ)
    (hq : agePeriod (z+1) ≤ y)
    (h : ¬ (ageMixedSat B (Nat.pair y x) z xs ↔
      ageMixedSat B (Nat.pair (y - agePeriod (z+1)) x) z xs)) :
    ∃ i ≤ z, ∃ us : List ℕ, us.length ≤ z ∧ (ageReadTest i).1 = 0 ∧
      ageCrosses (ageDiff (ageAffineHead (ageReadTest i).2.1))
        (ageMixedEval B (ageMixedTail (ageReadTest i).2) x (us ++ xs))
        y (agePeriod (z+1)) := by
  by_contra hn
  apply h
  refine ageIndexSat_bounded_congr z (ageMixedAtom B (Nat.pair y x))
    (ageMixedAtom B (Nat.pair (y - agePeriod (z+1)) x)) xs ?_ z [] (by simp)
  intro i hi us hu
  refine ageTestSat_period B x y (agePeriod (z+1)) (ageReadTest i)
    (us ++ xs) hq ?_ ?_
  · exact agePeriod_dvd (Nat.lt_succ_of_le hi)
  · intro hm hc
    exact hn ⟨i,hi,us,hu,hm,hc⟩

theorem ageCrosses_residual (s : ℕ × ℕ) (b : ℤ) (y q : ℕ)
    (h : ageCrosses (ageDiff s) b y q) :
    (0 < s.1 - s.2 ∧ ∃ r : ℕ, r ≤ (s.1 - s.2) * q ∧
      (r : ℤ) - b = ((s.1 - s.2 : ℕ) : ℤ) * y) ∨
    (0 < s.2 - s.1 ∧ ∃ r : ℕ, r ≤ (s.2 - s.1) * q ∧
      (r : ℤ) + b = ((s.2 - s.1 : ℕ) : ℤ) * y) := by
  unfold ageCrosses at h
  have hn : ageDiff s ≠ 0 := by
    intro he
    simp [he] at h
  by_cases hp : 0 < ageDiff s
  · have ha : ((s.1 - s.2 : ℕ) : ℤ) = ageDiff s := by
      unfold ageDiff at *
      omega
    have hm := Int.mul_nonneg hp.le (Int.natCast_nonneg q)
    have hv : 0 ≤ ageDiff s * y + b := by
      by_contra hv
      exact h (iff_of_false hv (by omega))
    have hu : ¬ 0 ≤ ageDiff s * y + b - ageDiff s * q :=
      fun hu => h (iff_of_true hv hu)
    left
    refine ⟨by omega,(ageDiff s * y + b).toNat,?_,?_⟩
    · apply Int.ofNat_le.mp
      rw [Int.toNat_of_nonneg hv,Nat.cast_mul,ha]
      omega
    · rw [Int.toNat_of_nonneg hv,ha]
      ring
  · have ha : ((s.2 - s.1 : ℕ) : ℤ) = -ageDiff s := by
      unfold ageDiff at *
      omega
    have hm := Int.mul_nonneg (by omega : 0 ≤ -ageDiff s) (Int.natCast_nonneg q)
    rw [neg_mul] at hm
    have hv : ¬ 0 ≤ ageDiff s * y + b := by
      intro hv
      exact h (iff_of_true hv (by omega))
    have hu : 0 ≤ ageDiff s * y + b - ageDiff s * q := by
      by_contra hu
      exact h (iff_of_false hv hu)
    have hw : 0 ≤ -(ageDiff s * y + b) := by omega
    right
    refine ⟨by omega,(-(ageDiff s * y + b)).toNat,?_,?_⟩
    · apply Int.ofNat_le.mp
      rw [Int.toNat_of_nonneg hw,Nat.cast_mul,ha,neg_mul]
      omega
    · rw [Int.toNat_of_nonneg hw,ha]
      ring

end
end FixedQuery.Astra
