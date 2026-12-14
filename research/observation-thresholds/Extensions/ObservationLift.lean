import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Finite group coefficients in the hidden assignment comparison.

Projection off the representation kernel controls coefficient energy even when
the representation omits irreducible blocks. This avoids assuming that an
arbitrary decomposition of a bounded physical test has small coefficients.
-/

open Matrix Finset
open scoped Matrix ComplexConjugate InnerProductSpace Classical
noncomputable section
namespace Extensions.ObservationLift

abbrev Mat (n : Type) := Matrix n n ℂ
abbrev Vec (G : Type) := EuclideanSpace ℂ G

variable {G n : Type} [Fintype G]

def rep (U : G → Mat n) : Vec G →ₗ[ℂ] Mat n where
  toFun x := ∑ g, x g • U g
  map_add' x y := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [PiLp.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, smul_eq_mul]

variable [Group G]

def shift (g : G) (x : Vec G) : Vec G :=
  WithLp.toLp 2 fun h => x (g⁻¹ * h)

def conv (a x : Vec G) : Vec G := ∑ g, a g • shift g x

def convAdj (a y : Vec G) : Vec G := ∑ g, star (a g) • shift g⁻¹ y

private lemma shift_ip (g : G) (x y : Vec G) :
    ⟪shift g x, y⟫_ℂ = ⟪x,shift g⁻¹ y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ ?_
  intro h
  change ⟪x (g⁻¹ * h), y h⟫_ℂ =
    ⟪x (g⁻¹ * h), y ((g⁻¹)⁻¹ * (g⁻¹ * h))⟫_ℂ
  rw [inv_mul_cancel_left]

theorem conv_ip (a x y : Vec G) :
    ⟪conv a x,y⟫_ℂ = ⟪x,convAdj a y⟫_ℂ := by
  rw [conv, convAdj, sum_inner, inner_sum]
  apply sum_congr rfl
  intro g _
  rw [inner_smul_left,inner_smul_right,shift_ip]
  rfl

variable [Fintype n]

private lemma shift_rep (U : G → Mat n) (hm : ∀ g h, U (g*h) = U g * U h)
    (g : G) (x : Vec G) : rep U (shift g x) = U g * rep U x := by
  change (∑ h, x (g⁻¹*h) • U h) = U g * (∑ h, x h • U h)
  rw [Matrix.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ ?_
  intro h
  change _ = U g * x (g⁻¹*h) • U (g⁻¹*h)
  rw [Matrix.mul_smul, ← hm, mul_inv_cancel_left]

theorem conv_rep (U : G → Mat n) (hm : ∀ g h, U (g*h) = U g * U h)
    (a x : Vec G) : rep U (conv a x) = rep U a * rep U x := by
  rw [conv, map_sum]
  change _ = (∑ g, a g • U g) * rep U x
  simp only [Matrix.sum_mul, map_smul, shift_rep U hm, Matrix.smul_mul]

theorem adj_rep (U : G → Mat n) (hm : ∀ g h, U (g*h) = U g * U h)
    (hi : ∀ g, U g⁻¹ = (U g)ᴴ) (a x : Vec G) :
    rep U (convAdj a x) = (rep U a)ᴴ * rep U x := by
  rw [convAdj, map_sum]
  change _ = (∑ g, a g • U g)ᴴ * rep U x
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Matrix.sum_mul,
    map_smul, shift_rep U hm, Matrix.smul_mul,hi]

variable [DecidableEq n]

/-- Lift the product of a represented unitary with a supplied matrix.
No faithfulness or lower bound on the physical dimension is required. -/
theorem lift_control (U : G → Mat n) (hm : ∀ g h, U (g*h) = U g * U h)
    (hi : ∀ g, U g⁻¹ = (U g)ᴴ) (a e : Vec G)
    (ha : (rep U a)ᴴ * rep U a = 1) :
    ∃ b : Vec G, rep U b = rep U a * rep U e ∧ ‖b‖^2 ≤ ‖e‖^2 := by
  let W := LinearMap.ker (rep U)
  let p := e - W.starProjection e
  have hp : p ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal e
  have hW : W.starProjection e ∈ W := (W.orthogonalProjectionOnto e).2
  have hker : rep U (W.starProjection e) = 0 := LinearMap.mem_ker.mp hW
  have hpres : rep U p = rep U e := by unfold p; rw [map_sub, hker, sub_zero]
  have hnorm : ‖p‖^2 ≤ ‖e‖^2 := by
    have hz := (Submodule.mem_orthogonal W _).mp hp _ hW
    have hx := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz
    rw [show W.starProjection e + p = e by unfold p; abel] at hx
    nlinarith [sq_nonneg ‖W.starProjection e‖]
  refine ⟨conv a p, by rw [conv_rep U hm, hpres], ?_⟩
  have hd : convAdj a (conv a p) - p ∈ W := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub, adj_rep U hm hi, conv_rep U hm, ← Matrix.mul_assoc,
        ha, Matrix.one_mul, sub_self]
  have hi' : ⟪conv a p, conv a p⟫_ℂ = ⟪p,p⟫_ℂ := by
    rw [conv_ip]
    exact (inner_eq_zero_symm.mp ((Submodule.mem_orthogonal W _).mp hp _ hd) |>
      fun h => sub_eq_zero.mp (by simpa only [inner_sub_right] using h))
  have he : ‖conv a p‖^2 = ‖p‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ) p, hi']
  exact he.le.trans hnorm


/-- Control an actual matrix trace on a supported input using the array of
    its traces against the group, with no restriction on the dimension. -/
theorem trace_control (U : G → Mat n) (hm : ∀ g h, U (g*h) = U g * U h)
    (hi : ∀ g, U g⁻¹ = (U g)ᴴ) (a e : Vec G) (X : Mat n)
    (ha : (rep U a)ᴴ * rep U a = 1) (he : rep U e * X = X) :
    ‖(rep U a * X).trace‖^2 ≤ ‖e‖^2 * ∑ g, ‖(U g * X).trace‖^2 := by
  obtain ⟨b,hb,hb'⟩ := lift_control U hm hi a e ha
  have ht : (rep U a * X).trace = ∑ g, b g * (U g * X).trace := by
    have hu : rep U b * X = rep U a * X := by rw [hb,Matrix.mul_assoc,he]
    rw [← hu]
    change ((∑ g, b g • U g) * X).trace = _
    simp only [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
  have hk := norm_sum_le univ (fun g => b g * (U g * X).trace)
  simp only [norm_mul] at hk
  rw [ht]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) hk 2)
  apply le_trans (sum_mul_sq_le_sq_mul_sq univ (fun g => ‖b g‖)
    (fun g => ‖(U g * X).trace‖))
  rw [← EuclideanSpace.norm_sq_eq]
  exact mul_le_mul_of_nonneg_right hb' (sum_nonneg fun _ _ => sq_nonneg _)


/-- The diagonal calculus for a Hermitian element of a unital group span.
    Proved by finite interpolation without a density hypothesis. -/
theorem diag_calculus (U : G → Mat n) (hm : ∀ g h, U (g*h) = U g * U h)
    (hu : U 1 = 1) {X : Mat n} (hx : X.IsHermitian) (hr : X ∈ (rep U).range)
    (f : ℝ → ℂ) :
    Unitary.conjStarAlgAut ℂ _ hx.eigenvectorUnitary
      (diagonal (f ∘ hx.eigenvalues)) ∈ (rep U).range := by
  let V := Unitary.conjStarAlgAut ℂ _ hx.eigenvectorUnitary
  let lam := hx.eigenvalues
  let A := (rep U).range
  let P := fun t : n → ℂ => V (diagonal t) ∈ A
  have one : (1 : Mat n) ∈ A := by
    refine LinearMap.mem_range.mpr ⟨WithLp.toLp 2 (fun g : G => if g = 1 then 1 else 0), ?_⟩
    change (∑ g : G, (if g = 1 then (1:ℂ) else 0) • U g) = 1
    simp [ite_smul,hu]
  have pc (z : ℂ) : P (fun _ => z) := by
    have d : diagonal (fun _ : n => z) = z • (1 : Mat n) := by
      conv_rhs => rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
      congr 1
      ext i
      simp
    unfold P
    rw [d,map_smul,map_one]
    exact A.smul_mem z one
  have pe : P (fun i => (lam i : ℂ)) := by
    change V (diagonal (RCLike.ofReal ∘ hx.eigenvalues)) ∈ A
    rw [← hx.spectral_theorem]
    exact hr
  have mul (a b : n → ℂ) (ha : P a) (hb : P b) : P (a*b) := by
    obtain ⟨x,hx'⟩ := LinearMap.mem_range.mp ha
    obtain ⟨y,hy'⟩ := LinearMap.mem_range.mp hb
    refine LinearMap.mem_range.mpr ⟨conv x y, ?_⟩
    rw [conv_rep U hm,hx',hy',← map_mul,Matrix.diagonal_mul_diagonal]
    rfl
  have sub (a b : n → ℂ) (ha : P a) (hb : P b) : P (a-b) := by
    change V (diagonal fun i => a i - b i) ∈ A
    rw [← Matrix.diagonal_sub,map_sub]
    exact A.sub_mem ha hb
  have add (a b : n → ℂ) (ha : P a) (hb : P b) : P (a+b) := by
    change V (diagonal fun i => a i + b i) ∈ A
    rw [← Matrix.diagonal_add,map_add]
    exact A.add_mem ha hb
  let S := univ.image lam
  let piece := fun (t w : ℝ) (i : n) =>
    ((lam i : ℂ) - w) * ((t : ℂ) - w)⁻¹
  let term := fun (t : ℝ) => (fun _ : n => f t) * (∏ w ∈ S.erase t, piece t w)
  have terms (t : ℝ) : P (term t) := by
    refine mul _ _ (pc (f t)) (prod_induction _ P mul (pc 1) ?_)
    intro w _
    exact mul _ _ (sub _ _ pe (pc w)) (pc ((t : ℂ) - w)⁻¹)
  have agree : (∑ t ∈ S, term t) = f ∘ hx.eigenvalues := by
    ext i
    rw [Finset.sum_apply]
    have hi : lam i ∈ S := mem_image_of_mem lam (mem_univ i)
    rw [sum_eq_single_of_mem (lam i) hi]
    · simp only [term, Pi.mul_apply, prod_apply, Function.comp_apply]
      have h : ∏ w ∈ S.erase (lam i), piece (lam i) w i = 1 := by
        apply prod_eq_one
        intro w hw
        have hne : (lam i : ℂ) ≠ w := by exact_mod_cast (mem_erase.mp hw).1.symm
        exact mul_inv_cancel₀ (sub_ne_zero.mpr hne)
      rw [h, mul_one]
    · intro t _ ht
      simp only [term, Pi.mul_apply, prod_apply]
      have h : ∏ w ∈ S.erase t, piece t w i = 0 := by
        apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm ht,hi⟩)
        simp [piece]
      rw [h, mul_zero]
  change P (f ∘ hx.eigenvalues)
  rw [← agree]
  exact sum_induction _ P add (pc 0) (fun t _ => terms t)


/-- Control the squared Hermitian trace norm itself, with no supplied
    witness for a Helstrom test or for the sign of the input. -/
theorem regular_norm (U : G → Mat n) (hm : ∀ g h, U (g*h) = U g * U h)
    (hi : ∀ g, U g⁻¹ = (U g)ᴴ) (hu : U 1 = 1) (e : Vec G) {X : Mat n}
    (hx : X.IsHermitian) (hr : X ∈ (rep U).range) (he : rep U e * X = X) :
    (∑ i, |hx.eigenvalues i|)^2 ≤ ‖e‖^2 * ∑ g, ‖(U g * X).trace‖^2 := by
  let V := Unitary.conjStarAlgAut ℂ _ hx.eigenvectorUnitary
  let f := fun t : ℝ => if t < 0 then (-1 : ℂ) else 1
  let D : Mat n := diagonal (f ∘ hx.eigenvalues)
  obtain ⟨a,ha⟩ := LinearMap.mem_range.mp (diag_calculus U hm hu hx hr f)
  change rep U a = V D at ha
  have hh : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [D, Matrix.conjTranspose_apply, f, apply_ite (star : ℂ → ℂ)]
    · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hid : D * D = 1 := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    simp only [Function.comp_apply, f]
    split <;> simp
  have hi' : (rep U a)ᴴ * rep U a = 1 := by
    rw [ha, ← star_eq_conjTranspose, ← map_star, ← map_mul, star_eq_conjTranspose, hh, hid,
      map_one]
  have htrace : (rep U a * X).trace = ((∑ i, |hx.eigenvalues i| : ℝ) : ℂ) := by
    have H : X = V (diagonal (RCLike.ofReal ∘ hx.eigenvalues)) := hx.spectral_theorem
    rw [ha]
    conv_lhs => arg 1; rhs; rw [H]
    rw [← map_mul,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self,Matrix.one_mul]
    unfold D
    rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, f]
    split
    · rename_i h
      rw [abs_of_neg h, Complex.ofReal_neg, neg_one_mul]
    · rename_i h
      rw [abs_of_nonneg (le_of_not_gt h),one_mul]
  have h := trace_control U hm hi a e X hi' he
  rw [htrace, Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at h
  exact h


/-- The probability law is the law *before* selecting a set of cuts.
    The weight retained on a history can depend on its hidden assignment. -/
structure Packet (G α τ : Type) [Fintype α] where
  prob : α → ℝ
  keep : α → ℝ
  target : α → τ
  links : α → Finset G
  prob_nonneg : ∀ i, 0 ≤ prob i
  prob_sum : ∑ i, prob i ≤ 1
  keep_nonneg : ∀ i, 0 ≤ keep i
  keep_le_one : ∀ i, keep i ≤ 1
  identifies : ∀ i j g, keep i ≠ 0 → keep j ≠ 0 →
    g ∈ links i → g ∈ links j → target i = target j

namespace Packet

variable {α τ : Type} [Fintype α]

def coeff (P : Packet G α τ) (g : G) : ℝ :=
  ∑ i, if g ∈ P.links i then P.prob i * P.keep i else 0

def sparse (P : Packet G α τ) (η B : ℝ) : Prop :=
  (∀ t, (∑ i, if P.target i = t then P.prob i else 0) ≤ η) ∧
  (∀ i, P.keep i ≠ 0 → ((P.links i).card : ℝ) ≤ B)

end Packet

variable {α τ : Type} [Fintype α]

omit [Fintype G] [Group G] in
theorem coefficient_bound (P : Packet G α τ) {η B : ℝ} (h : P.sparse η B)
    (he : 0 ≤ η) (g : G) : P.coeff g ≤ η := by
  by_cases hh : ∃ i, P.keep i ≠ 0 ∧ g ∈ P.links i
  · obtain ⟨i,hi,hg⟩ := hh
    apply le_trans _ (h.1 (P.target i))
    unfold Packet.coeff
    apply sum_le_sum
    intro j _
    by_cases hj : P.keep j = 0
    · simp only [hj,mul_zero,ite_self]
      split
      · exact P.prob_nonneg j
      · exact le_rfl
    by_cases he' : g ∈ P.links j
    · rw [if_pos he', if_pos (P.identifies j i g hj hi he' hg)]
      exact mul_le_of_le_one_right (P.prob_nonneg j) (P.keep_le_one j)
    · rw [if_neg he']
      split
      · exact P.prob_nonneg j
      · exact le_rfl
  · have eq : P.coeff g = 0 := by
      unfold Packet.coeff
      apply sum_eq_zero
      intro i _
      split
      · rename_i hg
        have h0 : P.keep i = 0 := by
          by_contra hn
          exact hh ⟨i, hn, hg⟩
        rw [h0,mul_zero]
      · rfl
    rw [eq]
    exact he

omit [Group G] in
theorem second_moment (P : Packet G α τ) {η B : ℝ} (h : P.sparse η B)
    (he : 0 ≤ η) (hb : 0 ≤ B) :
    (∑ g, P.coeff g ^ 2) ≤ η * B := by
  have hn (g : G) : 0 ≤ P.coeff g := by
    unfold Packet.coeff
    refine sum_nonneg fun i _ => ?_
    split
    · exact mul_nonneg (P.prob_nonneg i) (P.keep_nonneg i)
    · exact le_rfl
  have htotal : (∑ g, P.coeff g) ≤ B := by
    unfold Packet.coeff
    rw [sum_comm]
    apply le_trans _ (show (∑ i, P.prob i * B) ≤ B by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hb P.prob_sum)
    refine sum_le_sum fun i _ => ?_
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    by_cases hh : P.keep i = 0
    · rw [hh,mul_zero,mul_zero]
      exact mul_nonneg (P.prob_nonneg i) hb
    rw [mul_comm]
    exact mul_le_mul (mul_le_of_le_one_right (P.prob_nonneg i) (P.keep_le_one i))
      (h.2 i hh) (by positivity) (P.prob_nonneg i)
  apply le_trans _ (mul_le_mul_of_nonneg_left htotal he)
  rw [Finset.mul_sum]
  exact sum_le_sum fun g _ => by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (coefficient_bound P h he g) (hn g)

def average (H : Finset G) : Vec G :=
  WithLp.toLp 2 fun g => if g ∈ H then ((H.card : ℂ)⁻¹) else 0

omit [Group G] in
theorem average_norm (H : Finset G) (hh : H.Nonempty) :
    ‖average H‖^2 = (H.card : ℝ)⁻¹ := by
  have hp : (0 : ℝ) < H.card := by exact_mod_cast card_pos.mpr hh
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ g, ‖if g ∈ H then ((H.card : ℂ)⁻¹) else 0‖^2) = _
  simp only [apply_ite norm, norm_inv, Complex.norm_natCast, norm_zero,
    ite_pow, zero_pow (by decide : 2 ≠ 0), sum_ite_mem, univ_inter,
    sum_const, nsmul_eq_mul]
  field_simp

/-- A trace-norm bound for a Hermitian difference whose surviving
    coefficients come from the two masked ensembles. The hypothesis on
    target probabilities is under the original laws, not renormalized
    on a positive answer to the mask. -/
theorem hidden_assignment {α β τ : Type} [Fintype α] [Fintype β]
    (U : G → Mat n) (hm : ∀ g h, U (g*h) = U g * U h)
    (hi : ∀ g, U g⁻¹ = (U g)ᴴ) (hu : U 1 = 1)
    (H : Finset G) (hh : H.Nonempty)
    {X : Mat n} (hx : X.IsHermitian) (hr : X ∈ (rep U).range)
    (hs : rep U (average H) * X = X)
    (P : Packet G α τ) (Q : Packet G β τ)
    {η C : ℝ} (he : 0 ≤ η) (hc : 0 ≤ C)
    (hp : P.sparse η (H.card * C)) (hq : Q.sparse η (H.card * C))
    (trace_rule : ∀ g, (U g * X).trace = ((P.coeff g - Q.coeff g : ℝ) : ℂ)) :
    (∑ i, |hx.eigenvalues i|)^2 ≤ 4 * C * η := by
  have hB : 0 ≤ (H.card : ℝ) * C := by positivity
  have p := second_moment P hp he hB
  have q := second_moment Q hq he hB
  have a : (∑ g, ‖(U g * X).trace‖^2) ≤ 4 * (H.card : ℝ) * C * η := by
    calc
      _ ≤ ∑ g, (2 * P.coeff g^2 + 2 * Q.coeff g^2) := by
        apply sum_le_sum
        intro g _
        rw [trace_rule,Complex.norm_real,Real.norm_eq_abs,sq_abs]
        nlinarith [sq_nonneg (P.coeff g + Q.coeff g)]
      _ ≤ _ := by
        rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        linarith
  have ht := regular_norm U hm hi hu (average H) hx hr hs
  rw [average_norm H hh] at ht
  apply ht.trans
  have hcard : (0 : ℝ) < H.card := by exact_mod_cast card_pos.mpr hh
  rw [inv_mul_le_iff₀ hcard]
  linarith

/-! Counting the positions moved between groups in Section 18. -/

section Columns

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

def internal (c : ι → κ) : Finset (Equiv.Perm ι) :=
  univ.filter (fun h => ∀ i, c (h i) = c i)

def cross (c : ι → κ) (g : Equiv.Perm ι) : Finset ι :=
  univ.filter (fun i => c (g i) ≠ c i)

def canonical (c : ι → κ) (g : Equiv.Perm ι) : Prop :=
  ∀ i, c (g i) = c i → g i = i

def lifts (c : ι → κ) (g : Equiv.Perm ι) : ℕ :=
  ((internal c).filter fun h => canonical c (h*g)).card

theorem internal_nonempty (c : ι → κ) : (internal c).Nonempty :=
  ⟨1, mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩⟩

theorem canonical_cross (c : ι → κ) (g : Equiv.Perm ι) (hg : canonical c g) :
    cross c g = g.support := by
  ext i
  simp only [cross,mem_filter,mem_univ,true_and,Equiv.Perm.mem_support]
  exact ⟨fun h h' => h (congrArg c h'), fun h he => h (hg i he)⟩

theorem count_lifts (c : ι → κ) (f : ℕ → ℝ) :
    (∑ g : Equiv.Perm ι, (lifts c g : ℝ) * f (cross c g).card) =
      (internal c).card * ∑ g : Equiv.Perm ι,
        if canonical c g then f g.support.card else 0 := by
  have prefix_sum (g : Equiv.Perm ι) :
      (lifts c g : ℝ) * f (cross c g).card =
      ∑ h ∈ internal c, if canonical c (h*g) then f (cross c g).card else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, lifts]
  simp_rw [prefix_sum]
  rw [sum_comm]
  set z := ∑ g : Equiv.Perm ι, if canonical c g then f g.support.card else (0 : ℝ)
  rw [show (internal c).card * z = ∑ _ ∈ internal c, z by simp]
  apply sum_congr rfl
  intro h hh
  have hin := (mem_filter.mp hh).2
  unfold z
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
  intro g
  have e : cross c (h*g) = cross c g := by
    ext x
    simp only [cross, mem_filter, Equiv.Perm.mul_apply, hin]
  change _ = if canonical c (h*g) then f (h*g).support.card else 0
  by_cases hn : canonical c (h*g)
  · rw [if_pos hn, if_pos hn, ← canonical_cross c _ hn, e]
  · rw [if_neg hn, if_neg hn]


theorem support_count (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (univ.filter fun p : Equiv.Perm ι => p.support.card = k).card ≤
      (Fintype.card ι)^k := by
  let extS := fun t : Finset ι =>
    (univ : Finset (Equiv.Perm t)).image
      (fun p => (Equiv.Perm.ofSubtype p : Equiv.Perm ι))
  let C := (univ : Finset ι).powersetCard k
  have hc : (univ.filter fun p : Equiv.Perm ι => p.support.card = k) ⊆
      C.biUnion extS := by
    intro p hp
    have pk := (mem_filter.mp hp).2
    refine mem_biUnion.mpr ⟨p.support,
      mem_powersetCard.mpr ⟨subset_univ _,pk⟩, ?_⟩
    let r : Equiv.Perm p.support := p.subtypePerm
      (Equiv.Perm.isInvariant_of_support_le (Subset.rfl : p.support ⊆ p.support))
    refine mem_image.mpr ⟨r, mem_univ _, ?_⟩
    apply Equiv.ext
    intro x
    by_cases h : x ∈ p.support
    · exact Equiv.Perm.ofSubtype_apply_of_mem r h
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem r h]
      exact (Equiv.Perm.notMem_support.mp h).symm
  have hcard : ∀ t ∈ C, (extS t).card ≤ k.factorial := by
    intro t ht
    apply le_trans card_image_le
    rw [card_univ, Fintype.card_perm, Fintype.card_coe, (mem_powersetCard.mp ht).2]
  apply le_trans (card_le_card hc)
  apply le_trans card_biUnion_le
  apply le_trans (sum_le_sum hcard)
  rw [sum_const, smul_eq_mul, show C.card = (Fintype.card ι).choose k by
         unfold C; rw [card_powersetCard, card_univ],
      Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow _ _

def tailWeight (x : ℝ) (k : ℕ) := if 2 ≤ k then x^k else 0

private lemma finite_tail (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ 1/2) (N : ℕ) :
    (∑ j ∈ range N, tailWeight x j) ≤ 2*x^2 := by
  have ext : range N ⊆ range (2+N) := range_mono (Nat.le_add_left N 2)
  have hn (j : ℕ) : 0 ≤ tailWeight x j := by unfold tailWeight; split <;> positivity
  apply le_trans (sum_le_sum_of_subset_of_nonneg ext (fun j _ _ => hn j))
  rw [sum_range_add]
  have hz : (∑ j ∈ range 2, tailWeight x j) = 0 := by
    apply sum_eq_zero
    intro j hj
    exact if_neg (not_le_of_gt (mem_range.mp hj))
  have small : (∑ j ∈ range N, x^j) ≤ 2 := by
    have h := geom_sum_mul x N
    have prod_le := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ ∑ j ∈ range N, x^j by exact sum_nonneg fun _ _ => by positivity)
    nlinarith [pow_nonneg hx N]
  rw [hz,zero_add]
  calc
    _ = x^2 * ∑ j ∈ range N, x^j := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      rw [tailWeight, if_pos (Nat.le_add_right 2 j),pow_add]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right small (sq_nonneg _)


theorem column_count (c : ι → κ) (z : ℝ)
    (hz : 0 ≤ z) (hb : Fintype.card ι * z ≤ 1/2) :
    (∑ g : Equiv.Perm ι, (lifts c g : ℝ) * tailWeight z (cross c g).card) ≤
      (internal c).card * (2*(Fintype.card ι * z)^2) := by
  rw [count_lifts]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hc : ∀ g ∈ (univ : Finset (Equiv.Perm ι)),
      g.support.card ∈ range (Fintype.card ι + 1) := by
    intro g _
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_univ g.support))
  calc
    _ ≤ ∑ g : Equiv.Perm ι, tailWeight z g.support.card := by
      apply sum_le_sum
      intro g _
      by_cases hg : canonical c g
      · rw [if_pos hg]
      · rw [if_neg hg]
        unfold tailWeight
        split <;> positivity
    _ ≤ ∑ j ∈ range (Fintype.card ι + 1), tailWeight (Fintype.card ι * z) j := by
      rw [← sum_fiberwise_of_maps_to (g := fun g : Equiv.Perm ι => g.support.card) hc]
      refine sum_le_sum fun j _ => ?_
      calc
        _ = ((univ.filter fun g : Equiv.Perm ι => g.support.card = j).card : ℝ) *
            tailWeight z j := by
          rw [← nsmul_eq_mul,← sum_const]
          exact sum_congr rfl fun g hg => congrArg (tailWeight z) (mem_filter.mp hg).2
        _ ≤ _ := by
          unfold tailWeight
          split
          · rw [mul_pow]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast support_count ι j) (pow_nonneg hz _)
          · simp
    _ ≤ _ := finite_tail _ (by positivity) hb _

/-- After the squared overlap bound per canonical representative, the
    dimension factor depends on total positions, not the number of groups
    times total positions. The trace and representation hypotheses are
    supplied by the two physical experiments in the paper. -/
theorem column_norm {ν : Type} [Fintype ν] [DecidableEq ν] (c : ι → κ)
    (U : Equiv.Perm ι → Mat ν) (hm : ∀ g h, U (g*h) = U g * U h)
    (hi : ∀ g, U g⁻¹ = (U g)ᴴ) (hu : U 1 = 1)
    {X : Mat ν} (hx : X.IsHermitian) (hr : X ∈ (rep U).range)
    (hs : rep U (average (internal c)) * X = X)
    (z : ℝ) (hz : 0 ≤ z) (hb : Fintype.card ι * z ≤ 1/2)
    (trace_zero : ∀ g, cross c g = ∅ → (U g * X).trace = 0)
    (overlap : ∀ g, (cross c g).Nonempty →
        ‖(U g * X).trace‖^2 ≤ (lifts c g : ℝ) * z^(cross c g).card) :
    (∑ i, |hx.eigenvalues i|)^2 ≤ 2*(Fintype.card ι * z)^2 := by
  have hh := internal_nonempty c
  have hp : (0 : ℝ) < (internal c).card := by exact_mod_cast card_pos.mpr hh
  have h := regular_norm U hm hi hu _ hx hr hs
  rw [average_norm _ hh] at h
  apply h.trans
  rw [inv_mul_le_iff₀ hp]
  apply le_trans _ (column_count c z hz hb)
  refine sum_le_sum fun g _ => ?_
  by_cases hn : (cross c g).Nonempty
  · have hpos := card_pos.mpr hn
    by_cases htwo : 2 ≤ (cross c g).card
    · rw [tailWeight, if_pos htwo]
      exact overlap g hn
    have he : (cross c g).card = 1 := by omega
    have hzero : lifts c g = 0 := by
      unfold lifts
      rw [card_eq_zero]
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro h hh'
      have h1 := (mem_filter.mp hh').2
      have h2 := (mem_filter.mp (mem_filter.mp hh').1).2
      have eq : cross c (h*g) = cross c g := by
        ext x
        simp only [cross,mem_filter,Equiv.Perm.mul_apply,h2]
      exact (h*g).card_support_ne_one (by rw [← canonical_cross c _ h1, eq, he])
    simpa only [hzero,Nat.cast_zero,zero_mul] using overlap g hn
  · have h0 := trace_zero g (not_nonempty_iff_eq_empty.mp hn)
    rw [h0,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    unfold tailWeight
    split <;> positivity

end Columns

end Extensions.ObservationLift

#print axioms Extensions.ObservationLift.conv_ip
#print axioms Extensions.ObservationLift.conv_rep
#print axioms Extensions.ObservationLift.adj_rep
#print axioms Extensions.ObservationLift.lift_control
#print axioms Extensions.ObservationLift.trace_control
#print axioms Extensions.ObservationLift.diag_calculus
#print axioms Extensions.ObservationLift.regular_norm
#print axioms Extensions.ObservationLift.coefficient_bound
#print axioms Extensions.ObservationLift.second_moment
#print axioms Extensions.ObservationLift.average_norm
#print axioms Extensions.ObservationLift.hidden_assignment
#print axioms Extensions.ObservationLift.internal_nonempty
#print axioms Extensions.ObservationLift.canonical_cross
#print axioms Extensions.ObservationLift.count_lifts
#print axioms Extensions.ObservationLift.support_count
#print axioms Extensions.ObservationLift.column_count
#print axioms Extensions.ObservationLift.column_norm
