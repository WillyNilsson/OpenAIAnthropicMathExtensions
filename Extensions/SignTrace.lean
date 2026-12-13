import Extensions.Frame
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.NoncommRing

/-! A dimension-free trace moment bound on a finite sign cube. The proof
uses only sign flips and the convexity of paired trace moments. It works
over complex matrices and does not require Gaussian integration. -/
namespace Extensions.SignTrace
open Finset Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

abbrev Mat (d : Type*) := Matrix d d ℂ
variable {d : Type*} [Fintype d] [DecidableEq d]

def rt (d : Type*) [Fintype d] : Mat d →ₗ[ℝ] ℝ where
  toFun X := X.trace.re
  map_add' X Y := by simp
  map_smul' c X := by simp

omit [DecidableEq d] in
theorem hs (A B : Mat d) :
    2 * rt d (Aᴴ * B) ≤ rt d (Aᴴ * A) + rt d (Bᴴ * B) := by
  have p := (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self (A-B)).trace_nonneg).1
  have s : rt d (Bᴴ * A) = rt d (Aᴴ * B) := by
    change (Bᴴ * A).trace.re = _
    rw [← conjTranspose_conjTranspose A,← conjTranspose_mul,trace_conjTranspose,conjTranspose_conjTranspose]
    rfl
  change 0 ≤ rt d ((A-B)ᴴ * (A-B)) at p
  rw [conjTranspose_sub,sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub,s] at p
  linarith

def z (D X Y : Mat d) (m k : ℕ) :=
  rt d (D * X^k * D * Y^(2*m-k))

def v (D X Y : Mat d) (m a : ℕ) := X^a * D * Y^(m-a)

theorem gram {D X Y : Mat d} (hd : D.IsHermitian) (hx : X.IsHermitian)
    (hy : Y.IsHermitian) {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    rt d ((v D X Y m a)ᴴ * (v D X Y m b)) = z D X Y m (a+b) := by
  unfold v z
  rw [conjTranspose_mul,conjTranspose_mul,(hy.pow _).eq,(hx.pow _).eq,hd.eq]
  have h : (Y^(m-a)*(D*X^a))*(X^b*D*Y^(m-b)) =
      Y^(m-a)*(D*X^(a+b)*D*Y^(m-b)) := by
    rw [pow_add]
    simp only [mul_assoc]
  rw [h]
  change ((Y^(m-a)*(D*X^(a+b)*D*Y^(m-b))).trace).re = _
  rw [trace_mul_comm, mul_assoc (D*X^(a+b)*D),← pow_add,
      show m-b+(m-a)=2*m-(a+b) by omega]
  rfl

/-- Pair the k-th term with the reflected term. A maximum principle
reduces the inequality to Hilbert-Schmidt Cauchy-Schwarz. -/
theorem paired {D X Y : Mat d} (hd : D.IsHermitian) (hx : X.IsHermitian)
    (hy : Y.IsHermitian) (m k : ℕ) (hk : k ≤ 2*m) :
    z D X Y m k + z D X Y m (2*m-k) ≤ z D X Y m 0 + z D X Y m (2*m) := by
  let f := fun j => z D X Y m j + z D X Y m (2*m-j)
  have ex : (range (2*m+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨j,hj,best⟩ := exists_max_image _ f ex
  have hj' := mem_range.mp hj
  let l := min j (2*m-j)
  have small : l ≤ m := by unfold l; omega
  have eq : f j = f l := by
    unfold f l
    rcases le_total j (2*m-j) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,show 2*m-(2*m-j)=j by omega,add_comm]
  have zero : 0 ≤ m := Nat.zero_le _
  have sub : m-l ≤ m := Nat.sub_le _ _
  have a := hs (v D X Y m 0) (v D X Y m l)
  have b := hs (v D X Y m m) (v D X Y m (m-l))
  rw [gram hd hx hy zero small,gram hd hx hy zero zero,gram hd hx hy small small,
    zero_add,zero_add] at a
  rw [gram hd hx hy le_rfl sub,gram hd hx hy le_rfl le_rfl,gram hd hx hy sub sub,
      show m+(m-l)=2*m-l by omega,show m+m=2*m by omega,
      show m-l+(m-l)=2*m-(l+l) by omega] at b
  have h := best (l+l) (mem_range.mpr (by omega))
  rw [eq] at h
  have g := best k (mem_range.mpr (by omega))
  rw [eq] at g
  unfold f at h g
  linarith only [a,b,h,g]


theorem telescope (X Y : Mat d) (n : ℕ) :
    (∑ k ∈ range (n+1), X^k * (X-Y) * Y^(n-k)) = X^(n+1)-Y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have h : (∑ k ∈ range (n+1), X^k * (X-Y) * Y^(n+1-k)) =
        (∑ k ∈ range (n+1), X^k * (X-Y) * Y^(n-k)) * Y := by
      rw [sum_mul]
      refine sum_congr rfl ?_
      intro k hk
      have := mem_range.mp hk
      rw [show n+1-k=n-k+1 by omega, pow_succ, mul_assoc (X^k * (X-Y))]
    rw [h,ih,pow_succ X (n+1),pow_succ Y (n+1)]
    noncomm_ring

/-- Average a trace summand with the one obtained after flipping its sign. -/
theorem one_flip {D X Y : Mat d} (hd : D.IsHermitian) (hx : X.IsHermitian)
    (hy : Y.IsHermitian) (h : X-Y = D+D) (m : ℕ) :
    rt d (D * X^(2*m+1)) + rt d ((-D) * Y^(2*m+1)) ≤
      (2*(m:ℝ)+1) * (rt d (D^2 * X^(2*m)) + rt d ((-D)^2 * Y^(2*m))) := by
  have main := sum_le_sum (s:=range (2*m+1))
    (fun k hk => paired hd hx hy m k (Nat.le_of_lt_succ (mem_range.mp hk)))
  rw [sum_add_distrib, show (∑ k ∈ range (2*m+1), z D X Y m (2*m-k)) =
    ∑ k ∈ range (2*m+1), z D X Y m k from sum_range_reflect (z D X Y m) (2*m+1),
    sum_const,card_range,nsmul_eq_mul] at main
  push_cast at main
  have a : z D X Y m 0 = rt d ((-D)^2 * Y^(2*m)) := by
    simp [z,sq]
  have b : z D X Y m (2*m) = rt d (D^2 * X^(2*m)) := by
    simp only [z, Nat.sub_self,pow_zero,mul_one,sq]
    change (D * X^(2*m) * D).trace.re = _
    rw [trace_mul_cycle]
    rfl
  rw [a,b,add_comm (rt d ((-D)^2 * Y^(2*m)))] at main
  rw [neg_mul,map_neg,← sub_eq_add_neg,← map_sub,← mul_sub,← telescope,
      Finset.mul_sum,map_sum]
  refine le_trans (le_of_eq ?_) main
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro k _
  rw [h,mul_add,add_mul,mul_add,map_add]
  simp only [z,mul_assoc]

open Cube
variable {n : ℕ}

def flipAt (i : Fin n) (x : Bits n) : Bits n :=
  fun j => if j = i then !(x j) else x j

def flipEquiv (i : Fin n) : Bits n ≃ Bits n where
  toFun := flipAt i
  invFun := flipAt i
  left_inv x := by ext j; by_cases h : j=i <;> simp [flipAt,h]
  right_inv x := by ext j; by_cases h : j=i <;> simp [flipAt,h]

def term (A : Fin n → Mat d) (x : Bits n) (i : Fin n) := vector x i • A i

def W (A : Fin n → Mat d) (x : Bits n) := ∑ i, term A x i

def variance (A : Fin n → Mat d) := ∑ i, (A i)^2

omit [Fintype d] [DecidableEq d] in
theorem term_herm {A : Fin n → Mat d} (ha : ∀ i, (A i).IsHermitian)
    (x : Bits n) (i : Fin n) : (term A x i).IsHermitian := by
  exact (ha i).smul (by simp [IsSelfAdjoint])

omit [Fintype d] [DecidableEq d] in
theorem W_herm {A : Fin n → Mat d} (ha : ∀ i, (A i).IsHermitian)
    (x : Bits n) : (W A x).IsHermitian := by
  unfold Matrix.IsHermitian W
  rw [conjTranspose_sum]
  exact sum_congr rfl fun i _ => (term_herm ha x i).eq

omit [Fintype d] [DecidableEq d] in
theorem term_flip (A : Fin n → Mat d) (x : Bits n) (i : Fin n) :
    term A (flipEquiv i x) i = -term A x i := by
  cases h : x i <;> simp [term,vector,sgn,flipEquiv,flipAt,h]

theorem term_sq (A : Fin n → Mat d) (x : Bits n) (i : Fin n) :
    (term A x i)^2 = (A i)^2 := by
  cases h : x i <;> simp [term,vector,sgn,h,sq]

omit [Fintype d] [DecidableEq d] in
theorem W_flip (A : Fin n → Mat d) (x : Bits n) (i : Fin n) :
    W A x - W A (flipEquiv i x) = term A x i + term A x i := by
  unfold W
  rw [← sum_sub_distrib, sum_eq_single i]
  · rw [term_flip,sub_neg_eq_add]
  · intro j _ hj
    simp [term,vector,flipEquiv,flipAt,hj]
  · simp

theorem flip_average {A : Fin n → Mat d} (ha : ∀ i, (A i).IsHermitian)
    (i : Fin n) (m : ℕ) :
    (∑ x, rt d (term A x i * W A x ^ (2*m+1))) ≤
      (2*(m:ℝ)+1) * (∑ x, rt d ((A i)^2 * W A x ^ (2*m))) := by
  let f (x : Bits n) := rt d (term A x i * W A x ^ (2*m+1))
  let g (x : Bits n) := rt d ((A i)^2 * W A x ^ (2*m))
  have p (x : Bits n) : f x + f (flipEquiv i x) ≤
      (2*(m:ℝ)+1) * (g x + g (flipEquiv i x)) := by
    have q := one_flip (term_herm ha x i) (W_herm ha x) (W_herm ha (flipEquiv i x))
      (W_flip A x i) m
    unfold f g
    rw [term_flip]
    rwa [neg_sq,term_sq] at q
  have p' := sum_le_sum (s:=univ) (fun x _ => p x)
  rw [sum_add_distrib,← Finset.mul_sum,sum_add_distrib,
      (flipEquiv i).sum_comp f, (flipEquiv i).sum_comp g] at p'
  change (∑ x, f x) ≤ _ * (∑ x, g x)
  linarith

theorem recurrence {A : Fin n → Mat d} (ha : ∀ i, (A i).IsHermitian)
    (m : ℕ) :
    (∑ x, rt d (W A x ^ (2*m+2))) ≤
      (2*(m:ℝ)+1) * (∑ x, rt d (variance A * W A x ^ (2*m))) := by
  have p := sum_le_sum (s:=univ) (fun i _ => flip_average ha i m)
  rw [sum_comm, ← Finset.mul_sum,sum_comm (s:=univ) (t:=univ)
    (f:=fun i x => rt d ((A i)^2 * W A x ^ (2*m)))] at p
  simp_rw [← map_sum,← Finset.sum_mul] at p
  rw [map_sum,map_sum] at p
  change (∑ x, rt d (W A x * W A x ^ (2*m+1))) ≤ _ at p
  simp_rw [← pow_succ'] at p
  exact p

theorem even_nonneg {X : Mat d} (hx : X.IsHermitian) (m : ℕ) :
    0 ≤ rt d (X^(2*m)) := by
  have p := (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self (X^m)).trace_nonneg).1
  rw [(hx.pow _).eq,← pow_add,← two_mul] at p
  exact p

theorem variance_bound {X V : Mat d} {t : ℝ} (hx : X.IsHermitian)
    (hv : (t • (1 : Mat d) - V).PosSemidef) (m : ℕ) :
    rt d (V * X^(2*m)) ≤ t * rt d (X^(2*m)) := by
  have p := (Complex.nonneg_iff.mp
    (hv.conjTranspose_mul_mul_same (X^m)).trace_nonneg).1
  rw [(hx.pow _).eq,trace_mul_cycle,← pow_add,← two_mul,trace_mul_comm] at p
  change 0 ≤ rt d ((t • (1 : Mat d) - V) * X^(2*m)) at p
  rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul] at p
  exact sub_nonneg.mp p

theorem moment_step {A : Fin n → Mat d} {t : ℝ}
    (ha : ∀ i, (A i).IsHermitian) (hv : (t • (1 : Mat d) - variance A).PosSemidef)
    (m : ℕ) :
    av (fun x => rt d (W A x ^ (2*m+2))) ≤
      ((2*(m:ℝ)+1)*t) * av (fun x => rt d (W A x ^ (2*m))) := by
  have p := sum_le_sum (s:=univ) (fun x _ => variance_bound (W_herm ha x) hv m)
  rw [← Finset.mul_sum] at p
  unfold av
  rw [← mul_div_assoc, mul_assoc (2*(m:ℝ)+1)]
  exact div_le_div_of_nonneg_right
    ((recurrence ha m).trans (mul_le_mul_of_nonneg_left p (by positivity))) (by positivity)

theorem second_moment {A : Fin n → Mat d}
    (ha : ∀ i, (A i).IsHermitian) (htr : rt d (variance A) ≤ 2) :
    av (fun x => rt d (W A x ^ 2)) ≤ 2 := by
  have p := recurrence ha 0
  simp only [Nat.cast_zero,mul_zero,zero_add,one_mul,pow_zero,mul_one] at p
  exact (div_le_div_of_nonneg_right p (show (0:ℝ) ≤ 2^n by positivity)).trans
    ((avg_const (n:=n) (rt d (variance A))).le.trans htr)

/-- For moment order m the sharper product of odd factors could be
retained. A uniform factor 2m already suffices for the frame. -/
theorem moment {A : Fin n → Mat d} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ i, (A i).IsHermitian) (hv : (t • (1 : Mat d) - variance A).PosSemidef)
    (htr : rt d (variance A) ≤ 2) (m : ℕ) (hm : 1 ≤ m) :
    av (fun x => rt d (W A x ^ (2*m))) ≤ 2 * (2*(m:ℝ)*t)^(m-1) := by
  have bound (j : ℕ) (hj : j+1 ≤ m) :
      av (fun x => rt d (W A x ^ (2*(j+1)))) ≤ 2 * (2*(m:ℝ)*t)^j := by
    induction j with
    | zero => simpa using second_moment ha htr
    | succ j ih =>
      have p := (moment_step ha hv (j+1)).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
      rw [show 2*(j+1)+2=2*(j+1+1) by omega] at p
      refine p.trans ?_
      have c : (2*((j+1:ℕ):ℝ)+1)*t ≤ 2*(m:ℝ)*t := by
        apply mul_le_mul_of_nonneg_right _ ht
        have h : (↑(j+1:ℕ) : ℝ)+1 ≤ m := by exact_mod_cast hj
        linarith
      refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
      rw [pow_succ]
      ring
  simpa only [Nat.sub_add_cancel hm] using bound (m-1) (by omega)

theorem power_spectrum {X : Mat d} (hx : X.IsHermitian) (k : ℕ) :
    rt d (X^k) = ∑ i, hx.eigenvalues i ^ k := by
  let U := hx.eigenvectorUnitary
  have spec : X ^ k = (U.val * diagonal ((RCLike.ofReal ∘ hx.eigenvalues : d → ℂ) ^ k))
      * star U.val := by
    conv_lhs => lhs; rw [hx.spectral_theorem]
    rw [← map_pow,diagonal_pow,Unitary.conjStarAlgAut_apply]
  rw [spec]
  change ((U.val * _ * star U.val).trace).re = _
  rw [trace_mul_cycle,U.property.1,one_mul,trace_diagonal,Complex.re_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [Pi.pow_apply,Function.comp_apply]
  change (((hx.eigenvalues i : ℂ)^k).re) = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem square_bound {X : Mat d} (hx : X.IsHermitian) {m : ℕ} (hm : 1 ≤ m)
    {s : ℝ} (hs : 0 ≤ s) (h : rt d (X^(2*m)) ≤ s^m) :
    (s • (1 : Mat d) - X^2).PosSemidef := by
  have each (i : d) : hx.eigenvalues i ^ 2 ≤ s := by
    have q : (hx.eigenvalues i ^ 2)^m ≤ s^m := by
      rw [← pow_mul]
      rw [power_spectrum hx] at h
      refine (single_le_sum ?_ (mem_univ i)).trans h
      intro j _
      rw [pow_mul]
      positivity
    exact le_of_pow_le_pow_left₀ (by omega : m ≠ 0) hs q
  let U := hx.eigenvectorUnitary
  let v : d → ℂ := RCLike.ofReal ∘ hx.eigenvalues
  have diag : (s • (1 : Mat d) - diagonal v ^ 2).PosSemidef := by
    rw [diagonal_pow,← diagonal_one,← diagonal_smul,diagonal_sub]
    refine posSemidef_diagonal_iff.mpr (fun i => ?_)
    rw [Pi.smul_apply,Pi.pow_apply]
    change 0 ≤ s • (1:ℂ) - (hx.eigenvalues i : ℂ)^2
    rw [← Complex.ofReal_pow,Complex.real_smul,mul_one,← Complex.ofReal_sub]
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (each i),rfl⟩
  have out := diag.mul_mul_conjTranspose_same U.val
  have spec : X^2 = U.val * (diagonal v ^ 2) * star U.val := by
    conv_lhs => lhs; rw [hx.spectral_theorem]
    rw [← map_pow,Unitary.conjStarAlgAut_apply]
  rw [spec]
  rw [← Matrix.star_eq_conjTranspose,mul_sub,sub_mul,mul_smul_comm,mul_one,
    smul_mul_assoc,U.property.2] at out
  exact out

theorem scale {c t : ℝ} (ht : 0 < t) (m : ℕ) (hm : 1 ≤ m)
    (hc : 256 * c ≤ t * 2^m) :
    c * (2 * (2*(m:ℝ)*t)^(m-1)) ≤ 1/128 * (8*(m:ℝ)*t)^m := by
  have large : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  let s := 2*(m:ℝ)*t
  have h : t ≤ s := by unfold s; nlinarith
  have p := hc.trans
    (mul_le_mul h (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) m)
      (by positivity) (ht.le.trans h))
  have j := mul_le_mul_of_nonneg_right p (pow_nonneg (ht.le.trans h) (m-1))
  have eq : s * 4^m * s^(m-1) = (8*(m:ℝ)*t)^m := by
    rw [mul_comm s,mul_assoc,← pow_succ',Nat.sub_add_cancel hm,← mul_pow]
    unfold s
    ring
  rw [eq] at j
  change c * (2 * s^(m-1)) ≤ _
  linarith

theorem finite_markov (g : Bits n → ℝ) (nn : ∀ x, 0 ≤ g x)
    {s : ℝ} (hs : 0 < s) (h : av g ≤ 1/128 * s) :
    av (fun x => if g x ≤ s then 0 else 1) ≤ 1/128 := by
  apply (mul_le_mul_iff_left₀ hs).mp
  refine le_trans ?_ h
  unfold av
  rw [div_mul_eq_mul_div,Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum ?_
  intro x _
  split_ifs with h
  · simpa using nn x
  · simpa using (le_of_not_ge h)

/-- A common exact resolution of the identity supported exclusively on
simultaneously bounded Hermitian series, with cut-dependent matrix sizes. -/
theorem common_frame {C : Type*} [Fintype C] {dims : C → Type*}
    [∀ c, Fintype (dims c)] [∀ c, DecidableEq (dims c)]
    (A : ∀ c, Fin n → Mat (dims c)) {t : ℝ} (ht : 0 < t)
    (ha : ∀ c i, (A c i).IsHermitian)
    (hv : ∀ c, (t • (1 : Mat (dims c)) - variance (A c)).PosSemidef)
    (htr : ∀ c, rt (dims c) (variance (A c)) ≤ 2)
    (m : ℕ) (hm : 1 ≤ m) (hc : 256 * (Fintype.card C : ℝ) ≤ t * 2^m) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (z : J → Bits n),
      (∀ j c, ((8*(m:ℝ)*t) • (1 : Mat (dims c)) - (W (A c) (z j))^2).PosSemidef) ∧
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∀ a b, (∑ j, w j * (vector (z j) a * vector (z j) b)) = if a=b then 1 else 0 := by
  let f (c : C) (x : Bits n) := rt (dims c) (W (A c) x ^ (2*m))
  let g (x : Bits n) := ∑ c, f c x
  let s := (8*(m:ℝ)*t)^m
  have pos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have nong (c : C) (x : Bits n) : 0 ≤ f c x := even_nonneg (W_herm (ha c) x) m
  have avg : av g ≤ 1/128 * s := by
    have swap : av g = ∑ c, av (f c) := by
      unfold av g
      rw [sum_comm,Finset.sum_div]
    rw [swap]
    apply le_trans _ (scale ht m hm hc)
    have h := sum_le_sum (s:=univ) (fun c _ => moment ht.le (ha c) (hv c) (htr c) m hm)
    rw [sum_const,card_univ,nsmul_eq_mul] at h
    exact h
  have bad := finite_markov g (fun x => sum_nonneg (fun c _ => nong c x))
    (show 0 < s by unfold s; positivity) avg
  obtain ⟨J,inst,w,z,ok,nn,total,id⟩ := @Frame.finite_sign_frame n
    {x | g x ≤ s} (fun x => (g x).decidableLE s) bad
  refine ⟨J,inst,w,z,?_,nn,total,id⟩
  intro j c
  apply square_bound (W_herm (ha c) (z j)) hm (by positivity)
  have h : g (z j) ≤ s := ok j
  exact (single_le_sum (s:=univ) (f:=fun a => f a (z j))
     (fun a _ => nong a _) (mem_univ c)).trans h

section Rectangles
variable {r b : Type*}

def dilation (N : Matrix r b ℂ) : Mat (r ⊕ b) :=
  fromBlocks 0 N Nᴴ 0

def series (N : Fin n → Matrix r b ℂ) (x : Bits n) : Matrix r b ℂ :=
  ∑ i, vector x i • N i

theorem dilation_herm (N : Matrix r b ℂ) : (dilation N).IsHermitian := by
  simp [dilation,IsHermitian,fromBlocks_conjTranspose]

theorem series_dilation (N : Fin n → Matrix r b ℂ) (x : Bits n) :
    W (fun i => dilation (N i)) x = dilation (series N x) := by
  ext i j
  cases i <;> cases j <;>
    simp [W,term,dilation,series,Matrix.sum_apply,conjTranspose_sum,conjTranspose_smul]

variable [Fintype r] [Fintype b]

theorem diagonal_psd {X : Mat r} {Y : Mat b} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    (fromBlocks X 0 0 Y).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨IsHermitian.fromBlocks hx.1 (by simp) hy.1,?_⟩
  intro u
  rw [fromBlocks_mulVec,zero_mulVec,zero_mulVec,zero_add,add_zero]
  have h : star u = Sum.elim (star (u ∘ Sum.inl)) (star (u ∘ Sum.inr)) := by
    ext (i | j) <;> rfl
  rw [h,sumElim_dotProduct_sumElim]
  exact add_nonneg ((posSemidef_iff_dotProduct_mulVec.mp hx).2 _)
    ((posSemidef_iff_dotProduct_mulVec.mp hy).2 _)

theorem diagonal_trace (X : Mat r) (Y : Mat b) :
    rt (r ⊕ b) (fromBlocks X 0 0 Y) = rt r X + rt b Y := by
  change (fromBlocks X 0 0 Y).trace.re = X.trace.re + Y.trace.re
  simp [trace,Fintype.sum_sum_type]

variable [DecidableEq r] [DecidableEq b]

theorem dilation_square (N : Matrix r b ℂ) :
    dilation N ^ 2 = fromBlocks (N * Nᴴ) 0 0 (Nᴴ * N) := by
  simp [sq,dilation,fromBlocks_multiply]

theorem dilation_variance (N : Fin n → Matrix r b ℂ) :
    variance (fun i => dilation (N i)) =
      fromBlocks (∑ i, N i * (N i)ᴴ) 0 0 (∑ i, (N i)ᴴ * N i) := by
  ext i j
  cases i <;> cases j <;> simp [variance,dilation_square,Matrix.sum_apply]

omit [Fintype r] [Fintype b] in
theorem diagonal_gap (X : Mat r) (Y : Mat b) (s : ℝ) :
    s • (1 : Mat (r ⊕ b)) - fromBlocks X 0 0 Y =
      fromBlocks (s • 1 - X) 0 0 (s • 1 - Y) := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

theorem dilation_trace (N : Fin n → Matrix r b ℂ) :
    rt (r ⊕ b) (variance (fun i => dilation (N i))) =
      2 * ∑ i, rt b ((N i)ᴴ * N i) := by
  rw [dilation_variance,diagonal_trace,map_sum,map_sum,two_mul]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  change (N i * (N i)ᴴ).trace.re = _
  rw [trace_mul_comm]
  rfl
end Rectangles

/-- A measurement for complex rectangular matrices with bounded row and
column variance and unit total squared Hilbert-Schmidt norm at each cut.
All support points simultaneously control both Gram matrices. -/
theorem rectangular_frame {C : Type*} [Fintype C] {R B : C → Type*}
    [∀ c, Fintype (R c)] [∀ c, DecidableEq (R c)]
    [∀ c, Fintype (B c)] [∀ c, DecidableEq (B c)]
    (N : ∀ c, Fin n → Matrix (R c) (B c) ℂ) {t : ℝ} (ht : 0 < t)
    (hr : ∀ c, (t • (1 : Mat (R c)) - ∑ i, N c i * (N c i)ᴴ).PosSemidef)
    (hb : ∀ c, (t • (1 : Mat (B c)) - ∑ i, (N c i)ᴴ * N c i).PosSemidef)
    (hn : ∀ c, (∑ i, rt (B c) ((N c i)ᴴ * N c i)) ≤ 1)
    (m : ℕ) (hm : 1 ≤ m) (hc : 256 * (Fintype.card C : ℝ) ≤ t * 2^m) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (z : J → Bits n),
      (∀ j c, let H := series (N c) (z j)
              ((8*(m:ℝ)*t) • 1 - H * Hᴴ).PosSemidef ∧
              ((8*(m:ℝ)*t) • 1 - Hᴴ * H).PosSemidef) ∧
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∀ a b, (∑ j, w j * (vector (z j) a * vector (z j) b)) = if a=b then 1 else 0 := by
  let A (c : C) (i : Fin n) := dilation (N c i)
  have hv (c : C) : (t • (1 : Mat (R c ⊕ B c)) - variance (A c)).PosSemidef := by
    unfold A
    rw [dilation_variance,diagonal_gap]
    exact diagonal_psd (hr c) (hb c)
  have ht' (c : C) : rt (R c ⊕ B c) (variance (A c)) ≤ 2 := by
    unfold A
    rw [dilation_trace]
    linarith only [hn c]
  obtain ⟨J,inst,w,z,ok,nn,total,id⟩ :=
    common_frame (dims:=fun c => R c ⊕ B c) A ht (fun _ _ => dilation_herm _) hv ht' m hm hc
  refine ⟨J,inst,w,z,?_,nn,total,id⟩
  intro j c
  have p := ok j c
  unfold A at p
  rw [series_dilation,dilation_square,diagonal_gap] at p
  exact ⟨p.submatrix Sum.inl, p.submatrix Sum.inr⟩
end
end Extensions.SignTrace
