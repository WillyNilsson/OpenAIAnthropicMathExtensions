import Extensions.SignTrace

/-! A one-step spectral-tail estimate for an arbitrary finite collection
of complex flattenings. The construction uses no stochastic independence
of the signs after choosing a common resolution of the identity. -/
namespace Extensions.CutStep
open Finset Matrix SignTrace Cube
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {d r b : Type*} [Fintype d] [DecidableEq d] [Fintype r] [Fintype b]
variable {n : ℕ}

def tail {X : Mat d} (hx : X.IsHermitian) (s : ℝ) :=
  ∑ i, if s < hx.eigenvalues i then hx.eigenvalues i else 0

def proj (P : Mat d) := P.IsHermitian ∧ P * P = P

def row (N : Fin n → Matrix r b ℂ) := ∑ i, N i * (N i)ᴴ
def col (N : Fin n → Matrix r b ℂ) := ∑ i, (N i)ᴴ * N i

def mass (A : Matrix r b ℂ) := rt b (Aᴴ * A)

def func (u : unitary (Mat d)) (f : d → ℝ) :=
  Unitary.conjStarAlgAut ℂ (Mat d) u (diagonal (fun i => (f i : ℂ)))

theorem func_herm (u : unitary (Mat d)) (f : d → ℝ) : (func u f).IsHermitian := by
  have h : (diagonal (fun i => (f i : ℂ))).IsHermitian := by
    ext i j
    by_cases h : i=j
    · subst j; simp
    simp [h,Ne.symm h]
  unfold func
  rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose]
  change (_ * diagonal _ * _)ᴴ = _
  rw [conjTranspose_mul,conjTranspose_mul,h.eq,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem func_psd (u : unitary (Mat d)) {f : d → ℝ} (h : ∀ i, 0 ≤ f i) :
    (func u f).PosSemidef := by
  unfold func
  rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose]
  exact ((posSemidef_diagonal_iff (d:=fun i => (f i : ℂ))).mpr
    (fun i => Complex.nonneg_iff.mpr ⟨h i,rfl⟩)).mul_mul_conjTranspose_same _

theorem func_mul (u : unitary (Mat d)) (f g : d → ℝ) :
    func u f * func u g = func u (fun i => f i * g i) := by
  unfold func
  rw [← map_mul,diagonal_mul_diagonal]
  simp

theorem func_sub (u : unitary (Mat d)) (f g : d → ℝ) :
    func u f - func u g = func u (fun i => f i - g i) := by
  unfold func
  rw [← map_sub,diagonal_sub]
  simp

theorem func_const (u : unitary (Mat d)) (t : ℝ) :
    t • (1 : Mat d) = func u (fun _ => t) := by
  have e : diagonal (fun _ : d => (t:ℂ)) = t • (1 : Mat d) := by
    rw [← diagonal_one,← diagonal_smul]
    congr 1
    ext i
    simp [Complex.real_smul]
  unfold func
  rw [e,Unitary.conjStarAlgAut_apply,mul_smul_comm,mul_one,smul_mul_assoc,u.property.2]

theorem func_trace (u : unitary (Mat d)) (f : d → ℝ) :
    rt d (func u f) = ∑ i, f i := by
  change (func u f).trace.re = _
  unfold func
  rw [Unitary.conjStarAlgAut_apply,trace_mul_cycle,u.property.1,one_mul,
      trace_diagonal,Complex.re_sum]
  simp

/-- The complementary projection removes precisely the spectral tail.
The last inequality will control the rank of the rejected part. -/
theorem split_cut {X : Mat d} (hx : X.IsHermitian) {s : ℝ} (hs : 0 ≤ s) :
    ∃ P : Mat d, proj P ∧ (s • 1 - P * X * P).PosSemidef ∧
      rt d ((1-P) * X) = tail hx s ∧ s * rt d (1-P) ≤ tail hx s := by
  let u := hx.eigenvectorUnitary
  let l := hx.eigenvalues
  let f (i : d) : ℝ := if s < l i then 0 else 1
  have x : X = func u l := hx.spectral_theorem
  have p : func u f * func u f = func u f := by
    rw [func_mul]
    congr 1
    ext i
    unfold f
    split <;> simp
  have q : 1 - func u f = func u (fun i => 1 - f i) := by
    have j := func_const u 1
    rw [one_smul] at j
    rw [j,func_sub]
  refine ⟨func u f,⟨func_herm u f,p⟩,?_,?_,?_⟩
  · rw [x,func_mul,func_mul,func_const,func_sub]
    apply func_psd
    intro i
    dsimp [f]
    split_ifs with h
    · simpa using hs
    simpa using le_of_not_gt h
  · rw [q]
    conv_lhs => rw [x]
    rw [func_mul,func_trace]
    unfold tail
    refine sum_congr rfl ?_
    intro i _
    change (1-f i)*l i = if s < l i then l i else 0
    unfold f
    split_ifs <;> simp
  · rw [q,func_trace,Finset.mul_sum]
    refine sum_le_sum ?_
    intro i _
    change s * (1-f i) ≤ if s < l i then l i else 0
    unfold f
    split_ifs with h
    · simpa using h.le
    simp

omit [DecidableEq d] in
theorem trace_nn {X : Mat d} (h : X.PosSemidef) : 0 ≤ rt d X :=
  (Complex.nonneg_iff.mp h.trace_nonneg).1

theorem mass_nn (M : Matrix r b ℂ) : 0 ≤ mass M :=
  trace_nn (posSemidef_conjTranspose_mul_self M)

theorem mass_left (M : Matrix r b ℂ) : mass M = rt r (M * Mᴴ) := by
  change (Mᴴ * M).trace.re = _
  rw [trace_mul_comm]
  rfl

theorem adj_mass (M : Matrix r b ℂ) : mass Mᴴ = mass M := by
  rw [mass_left]
  simp [mass]

theorem proj.comp {P : Mat d} (h : proj P) : proj (1-P) := by
  constructor
  · rw [IsHermitian,conjTranspose_sub,conjTranspose_one,h.1.eq]
  rw [sub_mul,one_mul,mul_sub,h.2,mul_one,sub_self,sub_zero]

omit [DecidableEq d] in
theorem proj.psd {P : Mat d} (h : proj P) : P.PosSemidef := by
  have p := posSemidef_conjTranspose_mul_self P
  rwa [h.1.eq,h.2] at p

theorem proj.mass_left_eq {P : Mat r} (h : proj P) (M : Matrix r b ℂ) :
    mass (P * M) = rt r (P * (M * Mᴴ)) := by
  rw [CutStep.mass_left,conjTranspose_mul,h.1.eq,← Matrix.mul_assoc,
    Matrix.mul_assoc P M]
  change ((P * (M * Mᴴ)) * P).trace.re = _
  rw [trace_mul_cycle,h.2]
  rfl

theorem proj.mass_right_eq {Q : Mat b} (h : proj Q) (M : Matrix r b ℂ) :
    mass (M * Q) = rt b (Q * (Mᴴ * M)) := by
  rw [← adj_mass,conjTranspose_mul,h.1.eq,h.mass_left_eq,conjTranspose_conjTranspose]

theorem proj.mass_split [DecidableEq r] {P : Mat r} (h : proj P) (M : Matrix r b ℂ) :
    mass (P * M) + mass ((1-P) * M) = mass M := by
  rw [h.mass_left_eq,h.comp.mass_left_eq,← map_add,← Matrix.add_mul,add_sub_cancel,one_mul,
      CutStep.mass_left]

theorem proj.contract [DecidableEq r] {P : Mat r} (h : proj P) (M : Matrix r b ℂ) :
    mass (P * M) ≤ mass M := by
  exact le_of_le_of_eq (le_add_of_nonneg_right (mass_nn _)) (h.mass_split M)

theorem proj.contract_right [DecidableEq b] {Q : Mat b} (h : proj Q) (M : Matrix r b ℂ) :
    mass (M * Q) ≤ mass M := by
  rw [← adj_mass,conjTranspose_mul,h.1.eq]
  exact (h.contract _).trans_eq (adj_mass M)

omit [Fintype r] in
theorem row_herm (M : Fin n → Matrix r b ℂ) : (row M).IsHermitian := by
  simp [row,IsHermitian,conjTranspose_sum]

omit [Fintype b] in
theorem col_herm (M : Fin n → Matrix r b ℂ) : (col M).IsHermitian := by
  simp [col,IsHermitian,conjTranspose_sum]

variable [DecidableEq r] [DecidableEq b]

theorem residual (M : Matrix r b ℂ) {P : Mat r} {Q : Mat b} (hp : proj P) (hq : proj Q) :
    mass (M-P*M*Q) ≤ rt r ((1-P)*(M*Mᴴ)) + rt b ((1-Q)*(Mᴴ*M)) := by
  have a : P * (M-P*M*Q) = P * (M*(1-Q)) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,hp.2,Matrix.mul_sub M,
        Matrix.mul_one,Matrix.mul_sub,Matrix.mul_assoc]
  have b : (1-P) * (M-P*M*Q) = (1-P)*M := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.sub_mul _ _ P,
      Matrix.one_mul,hp.2,sub_self,Matrix.zero_mul,Matrix.zero_mul,sub_zero]
  rw [← hp.mass_split,a,b,add_comm,← hp.comp.mass_left_eq,← hq.comp.mass_right_eq]
  exact add_le_add le_rfl (hp.contract _)

omit [DecidableEq r] [DecidableEq b] [Fintype b] in
theorem adj_row (M : Fin n → Matrix r b ℂ) : row (fun i => (M i)ᴴ) = col M := by
  simp [row,col]

omit [DecidableEq r] in
theorem row_drop (M : Fin n → Matrix r b ℂ) {P : Mat r} {Q : Mat b}
    (hp : proj P) (hq : proj Q) :
    row (fun i => P*M i*Q) ≤ P * row M * P := by
  unfold row
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply sum_le_sum
  intro i _
  rw [Matrix.le_iff]
  have q := hq.comp.psd.mul_mul_conjTranspose_same (P*M i)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,conjTranspose_mul,hp.1.eq] at q
  rw [conjTranspose_mul,conjTranspose_mul,hp.1.eq,hq.1.eq,
      ← Matrix.mul_assoc (P*M i*Q),Matrix.mul_assoc (P*M i) Q Q,hq.2]
  simpa only [Matrix.mul_assoc] using q

omit [DecidableEq b] in
theorem col_drop (M : Fin n → Matrix r b ℂ) {P : Mat r} {Q : Mat b}
    (hp : proj P) (hq : proj Q) :
    col (fun i => P*M i*Q) ≤ Q * col M * Q := by
  rw [← adj_row,← adj_row M]
  simp only [conjTranspose_mul,hp.1.eq,hq.1.eq,← Matrix.mul_assoc]
  exact row_drop (fun i => (M i)ᴴ) hq hp

/-- Simultaneous analytic truncation, using one projection on each
side. This does not impose a common physical operation across cuts. -/
theorem truncate (M : Fin n → Matrix r b ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ N : Fin n → Matrix r b ℂ, (t • 1 - row N).PosSemidef ∧
        (t • 1 - col N).PosSemidef ∧
        (∑ i, mass (N i)) ≤ (∑ i, mass (M i)) ∧
        (∑ i, mass (M i-N i)) ≤ tail (row_herm M) t + tail (col_herm M) t := by
  obtain ⟨P,hp,pr,rp,_⟩ := split_cut (row_herm M) ht
  obtain ⟨Q,hq,qr,rq,_⟩ := split_cut (col_herm M) ht
  refine ⟨(fun i => P*M i*Q),?_,?_,?_,?_⟩
  · exact Matrix.le_iff.mp ((row_drop M hp hq).trans (Matrix.le_iff.mpr pr))
  · exact Matrix.le_iff.mp ((col_drop M hp hq).trans (Matrix.le_iff.mpr qr))
  · exact sum_le_sum (fun i _ => (hq.contract_right _).trans (hp.contract (M i)))
  rw [← rp,← rq]
  unfold row col
  rw [Matrix.mul_sum,Matrix.mul_sum,map_sum,map_sum,← sum_add_distrib]
  exact sum_le_sum (fun i _ => residual (M i) hp hq)

omit [DecidableEq r] [DecidableEq b] in
theorem mass_sum (A B : Matrix r b ℂ) :
    mass (A+B) ≤ 2 * mass A + 2 * mass B := by
  have p := mass_nn (A-B)
  unfold mass at *
  rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,map_add,map_add,map_add]
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,map_sub,map_sub,
      map_sub] at p
  linarith

omit [DecidableEq b] in
theorem mass_bound {N : Matrix r b ℂ} {s : ℝ} (h : (s • 1 - N*Nᴴ).PosSemidef)
    {P : Mat r} (hp : proj P) : mass (P*N) ≤ s * rt r P := by
  have e := trace_nn (h.mul_mul_conjTranspose_same P)
  rw [hp.1.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,hp.2,map_sub,map_smul,smul_eq_mul] at e
  have e' : rt r (P*(N*Nᴴ)*P) = mass (P*N) := by
    rw [mass_left,conjTranspose_mul,hp.1.eq,← Matrix.mul_assoc,
        ← Matrix.mul_assoc]
  rw [e'] at e
  exact sub_nonneg.mp e

omit [Fintype r] [DecidableEq r] [DecidableEq b] in
theorem output_herm (M : Matrix r b ℂ) : (M*Mᴴ).IsHermitian := by
  simp [IsHermitian]

omit [DecidableEq b] in
theorem transfer (M N : Matrix r b ℂ) {s : ℝ} (hs : 0 ≤ s)
    (h : (s • 1 - N*Nᴴ).PosSemidef) :
    tail (output_herm M) (4*s) ≤ 4 * mass (M-N) := by
  obtain ⟨P,hp,_,hr,hj⟩ := split_cut (output_herm M) (show 0 ≤ 4*s by positivity)
  have a := mass_sum ((1-P)*N) ((1-P)*(M-N))
  rw [← Matrix.mul_add,add_sub_cancel,hp.comp.mass_left_eq,hr] at a
  have b := mass_bound h hp.comp
  have c := hp.comp.contract (M-N)
  linarith

omit [DecidableEq r] [DecidableEq b] in
theorem series_mass (E : Fin n → Matrix r b ℂ) (x : Bits n) :
    mass (series E x) =
      ∑ i, ∑ k, (vector x i * vector x k) * rt b ((E i)ᴴ * E k) := by
  unfold mass series
  rw [conjTranspose_sum,Matrix.sum_mul,map_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [Matrix.mul_sum,map_sum]
  refine sum_congr rfl ?_
  intro k _
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    map_smul,smul_eq_mul]

omit [DecidableEq r] [DecidableEq b] in
theorem orth_mass (E : Fin n → Matrix r b ℂ)
    (orth : ∀ i k, i ≠ k → rt b ((E i)ᴴ * E k) = 0) (x : Bits n) :
    mass (series E x) = ∑ i, mass (E i) := by
  rw [series_mass]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_eq_single i]
  · cases h : x i <;> simp [vector,sgn,h,mass]
  · intro j _ hj
    rw [orth i j (Ne.symm hj),mul_zero]
  · simp

omit [DecidableEq r] [DecidableEq b] in
theorem mass_frame {J : Type} [Fintype J] (w : J → ℝ) (z : J → Bits n)
    (id : ∀ a b, (∑ j, w j * (vector (z j) a * vector (z j) b)) = if a=b then 1 else 0)
    (E : Fin n → Matrix r b ℂ) :
    (∑ j, w j * mass (series E (z j))) = ∑ i, mass (E i) := by
  let pair (i k : Fin n) := rt b ((E i)ᴴ * E k)
  have f (x : Bits n) : mass (series E x) =
      ∑ i, ∑ k, (vector x i * vector x k) * pair i k := series_mass E x
  simp_rw [f,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm]
  have group (k : Fin n) (j : J) :
      w j * (vector (z j) i * vector (z j) k * pair i k) =
      w j * (vector (z j) i * vector (z j) k) * pair i k := (mul_assoc _ _ _).symm
  simp_rw [group,← Finset.sum_mul,id]
  simp [ite_mul,pair,mass]

/-- For any finite collection of cuts, only the total input mass
bound and the numerical threshold are assumed. The same measurement
simultaneously propagates the spectral tail estimates for every cut. -/
theorem one_helper {C : Type*} [Fintype C] {R B : C → Type*}
    [∀ c, Fintype (R c)] [∀ c, DecidableEq (R c)]
    [∀ c, Fintype (B c)] [∀ c, DecidableEq (B c)]
    (M : ∀ c, Fin n → Matrix (R c) (B c) ℂ)
    (hu : ∀ c, (∑ i, mass (M c i)) ≤ 1) {t : ℝ} (ht : 0 < t)
    (m : ℕ) (hm : 1 ≤ m) (hc : 256 * (Fintype.card C : ℝ) ≤ t * 2^m) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (z : J → Bits n),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      (∀ a b, (∑ j, w j * (vector (z j) a * vector (z j) b)) = if a=b then 1 else 0) ∧
      ∀ c, (∑ j, w j * tail (output_herm (series (M c) (z j))) (4*(8*m*t))) ≤
        4 * (tail (row_herm (M c)) t + tail (col_herm (M c)) t) := by
  choose N rr cc cost res using fun c => truncate (M c) ht.le
  obtain ⟨J,inst,w,z,ok,nn,total,id⟩ :=
    rectangular_frame N ht rr cc (fun c => (cost c).trans (hu c)) m hm hc
  refine ⟨J,inst,w,z,nn,total,id,?_⟩
  intro c
  let E := fun i => M c i - N c i
  have eq (x : Bits n) : series (M c) x - series (N c) x = series E x := by
    simp [series,E,smul_sub,sum_sub_distrib]
  have h (j : J) := transfer (series (M c) (z j)) (series (N c) (z j))
     (show 0 ≤ 8*(m:ℝ)*t by positivity) (ok j c).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (res c) (by norm_num : (0:ℝ) ≤ 4))
  rw [← mass_frame w z id,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm 4 (w j)]
  apply mul_le_mul_of_nonneg_left _ (nn j)
  exact (h j).trans_eq (by rw [eq])
end
end Extensions.CutStep
