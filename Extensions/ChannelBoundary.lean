import Extensions.ChannelOptimality

/-!
The actual output at capacity charges every reachable output column.
The proof handles zero transitions by an explicit admissible perturbation.
Information quantities use natural logarithms. Unused columns remain zero.
-/
namespace Extensions.ChannelBoundary
open Finset Real Laws
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

private lemma term_nonneg (v q : ℝ) (hv : 0 ≤ v) (hq : 0 ≤ q)
    (support : q = 0 → v = 0) : 0 ≤ v * log (v / q) - v + q := by
  by_cases hz : q = 0
  · simp [hz, support hz]
  have qp : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
  have h := mul_nonneg hq (Dispersion.phi_nonneg (v / q) (div_nonneg hv hq))
  unfold Dispersion.phi at h
  rw [mul_add, mul_sub, mul_one, ← mul_assoc, mul_div_cancel₀ _ qp.ne'] at h
  exact h

private lemma relative_nonneg {v q : Y → ℝ} (hv : Prob v) (hq : Prob q)
    (support : ∀ y, q y = 0 → v y = 0) : 0 ≤ rowD q v := by
  have total : (∑ y, (v y * log (v y / q y) - v y + q y)) = rowD q v := by
    simp only [sum_add_distrib, sum_sub_distrib, hv.2, hq.2, sub_add_cancel, rowD]
  rw [← total]
  exact sum_nonneg fun y _ => term_nonneg _ _ (hv.1 y) (hq.1 y) (support y)

private lemma relative_lower {v q : Y → ℝ} (hv : Prob v) (hq : Prob q)
    (support : ∀ y, q y = 0 → v y = 0) (y : Y) :
    v y * log (v y / q y) - v y + q y ≤ rowD q v := by
  have total : (∑ y, (v y * log (v y / q y) - v y + q y)) = rowD q v := by
    simp only [sum_add_distrib, sum_sub_distrib, hv.2, hq.2, sub_add_cancel, rowD]
  rw [← total]
  exact single_le_sum (fun z _ => term_nonneg _ _ (hv.1 z) (hq.1 z) (support z))
    (mem_univ y)

private lemma center_supported {p : X → ℝ} {W : X → Y → ℝ}
    (hp : Prob p) (rows : ∀ x, Prob (W x)) (q : Y → ℝ)
    (support : ∀ y, q y = 0 → out p W y = 0) :
    information p W + rowD q (out p W) = ∑ x, p x * rowD q (W x) := by
  have cell : ∀ x y, p x * (W x y * log (W x y / out p W y)) +
      p x * W x y * log (out p W y / q y) =
      p x * (W x y * log (W x y / q y)) := by
    intro x y
    by_cases h : p x * W x y = 0
    · simp only [← mul_assoc, h, zero_mul, add_zero]
    have wn : W x y ≠ 0 := right_ne_zero_of_mul h
    have op : 0 < out p W y := lt_of_lt_of_le
      ((mul_nonneg (hp.1 x) ((rows x).1 y)).lt_of_ne (Ne.symm h))
      (single_le_sum (f := fun z => p z * W z y)
        (fun z _ => mul_nonneg (hp.1 z) ((rows z).1 y)) (mem_univ x))
    have qn : q y ≠ 0 := fun hz => op.ne' (support y hz)
    rw [log_div wn op.ne', log_div op.ne' qn, log_div wn qn]
    ring
  have eq : rowD q (out p W) = ∑ x, ∑ y, p x * W x y * log (out p W y / q y) := by
    rw [sum_comm]
    unfold rowD
    exact sum_congr rfl fun y _ => by rw [← sum_mul]; rfl
  rw [eq]
  unfold information rowD
  simp only [mul_sum, ← sum_add_distrib, cell]

private def mix {D : Type} (p r : D → ℝ) (t : ℝ) (x : D) : ℝ :=
  (1 - t) * p x + t * r x

private lemma mix_prob {p r : X → ℝ} (hp : Prob p) (hr : Prob r)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : Prob (mix p r t) := by
  constructor
  · intro x
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hp.1 x)) (mul_nonneg ht (hr.1 x))
  simp only [mix, sum_add_distrib, ← mul_sum, hp.2, hr.2, mul_one, sub_add_cancel]

private lemma mix_score (p r : X → ℝ) (score : X → ℝ) (t : ℝ) :
    (∑ x, mix p r t x * score x) =
      (1 - t) * (∑ x, p x * score x) + t * (∑ x, r x * score x) := by
  simp only [mix, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]

omit [Fintype Y] in
private lemma mix_output (p r : X → ℝ) (W : X → Y → ℝ) (t : ℝ) :
    out (mix p r t) W = mix (out p W) (out r W) t := by
  funext y
  exact mix_score p r (fun x => W x y) t

private def pointPrior (x : X) : X → ℝ := by
  classical
  exact fun z => if z = x then 1 else 0

private lemma point_prob (x : X) : Prob (pointPrior x) := by
  classical
  constructor
  · intro z
    simp only [pointPrior]
    split_ifs <;> norm_num
  simp [pointPrior]

private lemma point_score (x : X) (score : X → ℝ) :
    (∑ z, pointPrior x z * score z) = score x := by
  classical
  simp [pointPrior, ite_mul]

omit [Fintype Y] in
private lemma point_output (x : X) (W : X → Y → ℝ) : out (pointPrior x) W = W x := by
  funext y
  exact point_score x (fun z => W z y)

/-- Every reachable output has positive mass at every actual maximizing
prior. Zero transitions are allowed. The explicit point-prior perturbation
would otherwise increase information strictly above the actual capacity. -/
theorem optimal_output_support [Nonempty Y] (W : X → Y → ℝ)
    (rows : ∀ x, Prob (W x)) (p : X → ℝ) (hp : Prob p)
    (optimal : information p W = capacity W) (y : Y) :
    0 < out p W y ↔ ∃ x, 0 < W x y := by
  constructor
  · intro pos
    by_contra! none
    have zero (x : X) : W x y = 0 := le_antisymm (none x) ((rows x).1 y)
    have : out p W y = 0 := by simp [out, zero]
    linarith
  rintro ⟨x, positive⟩
  have qprob := out_prob hp rows
  by_contra h
  have missing : out p W y = 0 := le_antisymm (not_lt.mp h) (qprob.1 y)
  let C := capacity W
  let v := W x y
  have vp : 0 < v := positive
  have vle : v ≤ 1 :=
    (single_le_sum (fun z _ => (rows x).1 z) (mem_univ y)).trans_eq (rows x).2
  have Cnonneg : 0 ≤ C := by
    change 0 ≤ capacity W
    rw [← optimal]
    exact CapacityZero.information_nonneg hp rows
  let a := (C + 2) / v
  have apos : 0 < a := div_pos (by linarith) vp
  let t := exp (-a)
  have tp : 0 < t := exp_pos _
  have tlt : t < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr apos)
  let r := mix p (pointPrior x) t
  have rp : Prob r := mix_prob hp (point_prob x) tp.le tlt.le
  let q := out r W
  have qp : Prob q := out_prob rp rows
  have qeq (z : Y) : q z = (1 - t) * out p W z + t * W x z := by
    change out (mix p (pointPrior x) t) W z = _
    rw [mix_output, point_output]
    rfl
  have supportp : ∀ z, q z = 0 → out p W z = 0 := by
    intro z hz
    have first := qprob.1 z
    have second : 0 ≤ t * W x z := mul_nonneg tp.le ((rows x).1 z)
    have product : (1 - t) * out p W z = 0 := by
      rw [qeq] at hz
      have nonnegative := mul_nonneg (sub_nonneg.mpr tlt.le) first
      linarith only [hz, second, nonnegative]
    exact (mul_eq_zero.mp product).resolve_left (sub_pos.mpr tlt).ne'
  have supportx : ∀ z, q z = 0 → W x z = 0 := by
    intro z hz
    have first : 0 ≤ (1 - t) * out p W z :=
      mul_nonneg (sub_nonneg.mpr tlt.le) (qprob.1 z)
    have second := (rows x).1 z
    have product : t * W x z = 0 := by
      rw [qeq] at hz
      have nonnegative := mul_nonneg tp.le second
      linarith only [hz, first, nonnegative]
    exact (mul_eq_zero.mp product).resolve_left tp.ne'
  have qy : q y = t * v := by simp [qeq, missing, v]
  have logarithm : v * log (v / q y) = C + 2 := by
    rw [qy, show v / (t * v) = t⁻¹ from by field_simp, log_inv]
    change v * -log (exp (-a)) = C + 2
    rw [log_exp, neg_neg]
    dsimp [a]
    field_simp
  have divbound := relative_lower (rows x) qp supportx y
  change v * log (v / q y) - v + q y ≤ rowD q (W x) at divbound
  rw [logarithm, qy] at divbound
  have strict : C < rowD q (W x) := by
    linarith only [divbound, vle, mul_pos tp vp]
  have entropy := center_supported hp rows q supportp
  rw [optimal] at entropy
  have balance : information r W =
      (1 - t) * (C + rowD q (out p W)) + t * rowD q (W x) := by
    change (∑ z, mix p (pointPrior x) t z * rowD q (W z)) = _
    rw [mix_score, point_score, ← entropy]
  have nonneg := relative_nonneg qprob qp supportp
  have upper := Endpoints.information_le W rows rp
  rw [balance] at upper
  change (1 - t) * (C + rowD q (out p W)) + t * rowD q (W x) ≤ C at upper
  nlinarith only [upper, mul_nonneg (sub_nonneg.mpr tlt.le) nonneg,
    mul_pos tp (sub_pos.mpr strict)]

/-- The used output alphabet of a finite channel. -/
def Reachable (W : X → Y → ℝ) (y : Y) : Prop := ∃ x, 0 < W x y

private noncomputable instance reachableFintype (W : X → Y → ℝ) :
    Fintype {y // Reachable W y} := by
  classical
  exact Subtype.fintype (Reachable W)

omit [Fintype X] in
private lemma unused_zero (W : X → Y → ℝ) (rows : ∀ x, Prob (W x))
    (y : Y) (unused : ¬ Reachable W y) (x : X) : W x y = 0 := by
  exact le_antisymm (not_lt.mp (fun h => unused ⟨x, h⟩)) ((rows x).1 y)

omit [Fintype X] in
private lemma sum_reachable (W : X → Y → ℝ) (f : Y → ℝ)
    (zero : ∀ y, ¬ Reachable W y → f y = 0) :
    (∑ y : {y // Reachable W y}, f y.val) = ∑ y, f y := by
  classical
  have split := Fintype.sum_subtype_add_sum_subtype (Reachable W) f
  have tail : (∑ y : {y // ¬ Reachable W y}, f y.val) = 0 :=
    sum_eq_zero fun y _ => zero y.val y.property
  simpa only [tail, add_zero] using split

private lemma output_unused (W : X → Y → ℝ) (rows : ∀ x, Prob (W x))
    (p : X → ℝ) (y : Y) (unused : ¬ Reachable W y) : out p W y = 0 := by
  simp [out, unused_zero W rows y unused]

omit [Fintype X] in
private lemma restricted_rows (W : X → Y → ℝ) (rows : ∀ x, Prob (W x)) :
    ∀ x, Prob (fun y : {y // Reachable W y} => W x y.val) := by
  intro x
  refine ⟨fun y => (rows x).1 y.val, ?_⟩
  rw [sum_reachable W _ (fun y h => unused_zero W rows y h x)]
  exact (rows x).2

omit [Fintype X] in
private lemma restricted_divergence (W : X → Y → ℝ) (rows : ∀ x, Prob (W x))
    (q : Y → ℝ) (x : X) :
    rowD (fun y : {y // Reachable W y} => q y.val) (fun y => W x y.val) = rowD q (W x) := by
  unfold rowD
  exact sum_reachable W (fun y => W x y * log (W x y / q y))
    (fun y h => by simp [unused_zero W rows y h x])

private lemma restricted_information (W : X → Y → ℝ) (rows : ∀ x, Prob (W x))
    (p : X → ℝ) :
    information p (fun x (y : {y // Reachable W y}) => W x y.val) = information p W := by
  unfold information
  exact sum_congr rfl fun x _ => congrArg (fun z => p x * z)
    (restricted_divergence W rows (out p W) x)

private lemma restricted_capacity (W : X → Y → ℝ) (rows : ∀ x, Prob (W x)) :
    capacity (fun x (y : {y // Reachable W y}) => W x y.val) = capacity W := by
  unfold capacity
  simp_rw [restricted_information W rows]

/-- Complete optimizer characterization for an arbitrary finite stochastic
channel, including zero transition entries and identically unused columns.
Output positivity on every reachable column is derived from optimality.
No positivity of the channel matrix is assumed. -/
theorem optimality [Nonempty Y] (W : X → Y → ℝ) (rows : ∀ x, Prob (W x))
    (p : X → ℝ) (hp : Prob p) (optimal : information p W = capacity W) :
    (∀ y, 0 < out p W y ↔ Reachable W y) ∧
    (∀ x, rowD (out p W) (W x) ≤ capacity W) ∧
    ∀ r : X → ℝ, Prob r → (information r W = capacity W ↔
      out r W = out p W ∧ ∀ x, 0 < r x → rowD (out p W) (W x) = capacity W) := by
  classical
  have support := optimal_output_support W rows p hp optimal
  have any : ∃ y, 0 < out p W y := by
    by_contra! none
    have bound := sum_nonpos (s := (univ : Finset Y)) (fun y _ => none y)
    rw [(out_prob hp rows).2] at bound
    norm_num at bound
  obtain ⟨y, hy⟩ := any
  let : Nonempty {y // Reachable W y} := ⟨⟨y, (support y).mp hy⟩⟩
  let V := fun x (y : {y // Reachable W y}) => W x y.val
  have vp := restricted_rows W rows
  have opt : information p V = capacity V := by
    rw [restricted_information W rows, restricted_capacity W rows]
    exact optimal
  have pos : ∀ y : {y // Reachable W y}, 0 < out p V y :=
    fun y => (support y.val).mpr y.property
  have certificate := ChannelOptimality.optimality_of_positive_output V vp p hp opt pos
  have cap : capacity V = capacity W := restricted_capacity W rows
  have div (x : X) : rowD (out p V) (V x) = rowD (out p W) (W x) :=
    restricted_divergence W rows (out p W) x
  refine ⟨support, ?_, ?_⟩
  · intro x
    simpa only [div, cap] using certificate.1 x
  intro r hr
  have eq := certificate.2 r hr
  rw [restricted_information W rows, cap] at eq
  simp_rw [div] at eq
  rw [eq]
  constructor
  · rintro ⟨same, active⟩
    refine ⟨?_, active⟩
    funext y
    by_cases h : Reachable W y
    · exact congrFun same ⟨y, h⟩
    rw [output_unused W rows r y h, output_unused W rows p y h]
  · rintro ⟨same, active⟩
    refine ⟨?_, active⟩
    funext y
    exact congrFun same y.val

/-- Every finite stochastic channel has one actual capacity-achieving output
law with the full row-divergence certificate. Its support is exactly the used
output alphabet; the input maximizer need not be unique. -/
theorem channel_certificate [Nonempty X] [Nonempty Y] (W : X → Y → ℝ)
    (rows : ∀ x, Prob (W x)) :
    ∃! q : Y → ℝ, Prob q ∧ (∀ y, 0 < q y ↔ Reachable W y) ∧
      (∀ x, rowD q (W x) ≤ capacity W) ∧
      ∀ p : X → ℝ, Prob p → (information p W = capacity W ↔
        out p W = q ∧ ∀ x, 0 < p x → rowD q (W x) = capacity W) := by
  obtain ⟨p, hp, opt⟩ := CapacityZero.capacity_attained W rows
  have cert := optimality W rows p hp opt
  refine ⟨out p W, ⟨out_prob hp rows, cert.1, cert.2.1, cert.2.2⟩, ?_⟩
  intro q hq
  exact ((hq.2.2.2 p hp).mp opt).1.symm

end
end Extensions.ChannelBoundary
