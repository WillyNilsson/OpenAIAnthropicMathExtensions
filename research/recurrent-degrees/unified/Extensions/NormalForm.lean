import Extensions.TwoRoots

/-! Any order, including repeated roots. A split equation is specified
by the list of its linear factors. Such a list gives a conventional
monic recurrence. For nonnegative roots a single signed integer read
from the initial vector selects the visible canonical solution. -/
namespace Extensions.NormalForm
open Recurrences Content Solutions FixedQuery Jump Substitution Clipping TwoRoots Pooling Clock

abbrev Seq := ℕ → ℤ
def diff (a : ℤ) (u : Seq) : Seq := fun n => u (n+1) - a*u n
def applyRoots : List ℤ → Seq → Seq
  | [], u => u
  | a::l, u => applyRoots l (diff a u)
def run (l : List ℕ) (u : Seq) := applyRoots (l.map (fun x : ℕ => (x:ℤ))) u
def Split (l : List ℕ) (b : ℕ) (u : Seq) := diff b (run l u) = 0
def lead (l : List ℕ) (u : Seq) := run l u 0

def Ordered (l : List ℕ) (b : ℕ) := (l++[b]).Pairwise (· ≤ ·)
def Tall (l : List ℕ) (b : ℕ) := 2 ≤ b ∨ (b = 1 ∧ 1 ∈ l)

variable {u v : Seq} {l : List ℕ} {a b k : ℕ}

theorem diff_swap (a b : ℤ) (u : Seq) : diff a (diff b u) = diff b (diff a u) := by
  funext n; unfold diff; ring

theorem commute (a : ℤ) (s : List ℤ) (u : Seq) :
    diff a (applyRoots s u) = applyRoots s (diff a u) := by
  induction s generalizing u with
  | nil => rfl
  | cons b s ih => rw [applyRoots,ih,diff_swap,applyRoots]

theorem permute {s t : List ℤ} (h : s.Perm t) (u : Seq) :
    applyRoots s u = applyRoots t u := by
  induction h generalizing u with
  | nil => rfl
  | cons a _ ih => exact ih _
  | swap a b t => simp only [applyRoots,diff_swap a b]
  | trans _ _ f g => exact (f u).trans (g u)

theorem run_append (l : List ℕ) (b : ℕ) (u : Seq) :
    run (l++[b]) u = diff b (run l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih => exact ih _

private def extend (c : Fin k → ℤ) (a : ℤ) (i : Fin (k+1)) :=
  (Fin.cons 0 c : Fin (k+1) → ℤ) i + a * (Fin.snoc (fun j => -c j) 1 : Fin (k+1) → ℤ) i

private theorem extend_sum (c : Fin k → ℤ) (a : ℤ) (u : Seq) (n : ℕ) :
    (∑ i, extend c a i * u (n+i.val)) =
    a*u (n+k) + ∑ i, c i * diff a u (n+i.val) := by
  simp only [extend,add_mul,Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun i =>
    a*(Fin.snoc (fun j => -c j) 1 : Fin (k+1) → ℤ) i * u (n+i.val))]
  simp only [Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add,Fin.snoc_castSucc,
    Fin.snoc_last,Fin.val_last,mul_one,Fin.val_succ,Fin.val_castSucc]
  rw [← add_assoc,← Finset.sum_add_distrib,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [diff,add_assoc]
  ring

theorem expansion (s : List ℤ) : ∃ c : Fin s.length → ℤ, ∀ (u : Seq) n,
    applyRoots s u n = u (n+s.length) - ∑ i, c i * u (n+i.val) := by
  induction s with
  | nil => exact ⟨Fin.elim0,by simp [applyRoots]⟩
  | cons a s ih =>
    obtain ⟨c,e⟩ := ih
    refine ⟨extend c a,fun u n => ?_⟩
    simp only [List.length_cons]
    rw [applyRoots,e,extend_sum,diff,add_assoc]
    ring

theorem equation (l : List ℕ) (b : ℕ) : ∃ c : Fin (l.length+1) → ℤ,
    ∀ u, Split l b u ↔ Equation c u := by
  have g (t : List ℤ) (k : ℕ) (e : t.length = k) :
      ∃ c : Fin k → ℤ, ∀ u, applyRoots t u = 0 ↔ Equation c u := by
    subst k
    obtain ⟨c,h⟩ := expansion t
    exact ⟨c,fun u => by simp only [funext_iff,h,Pi.zero_apply,sub_eq_zero,Equation]⟩
  obtain ⟨c,f⟩ := g ((l++[b]).map (fun x : ℕ => (x:ℤ))) (l.length+1) (by simp)
  refine ⟨c,fun u => ?_⟩
  rw [Split,← run_append,run,f]

def solve (a : ℕ) (v : Seq) : Seq
  | 0 => 0
  | i+1 => (a:ℤ)*solve a v i + v i

/-- The order d+1 reference sequence starts with d zeros and one.
Its generating function is X^d divided by the product of 1-aX. -/
def model (b : ℕ) : List ℕ → Seq
  | [] => fun n => (b:ℤ)^n
  | a::l => solve a (model b l)

theorem output (b : ℕ) (l : List ℕ) : run l (model b l) = fun n => (b:ℤ)^n := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : diff a (model b (a::l)) = model b l := by
      funext i; simp [diff,model,solve]
    change run l (diff a (model b (a::l))) = _
    rw [e,ih]

theorem valid (b : ℕ) (l : List ℕ) : Split l b (model b l) := by
  rw [Split,output]; funext i; simp [diff,pow_succ,mul_comm]

theorem impulse (b : ℕ) (l : List ℕ) : model b l l.length = 1 ∧ ∀ j < l.length, model b l j = 0 := by
  induction l with
  | nil => simp [model]
  | cons a l ih =>
    have z (i : ℕ) (p : i ≤ l.length) : solve a (model b l) i = 0 := by
      induction i with
      | zero => rfl
      | succ i e => simp [solve,e (by omega),ih.2 _ p]
    exact ⟨by simp [model,solve,z _ le_rfl,ih.1],fun j t => z j (Nat.le_of_lt_succ t)⟩

theorem minimal (b : ℕ) (l : List ℕ) : Content.Minimal (l.length+1) (model b l) := by
  intro j hj a ha s
  have z {w} (k : Span (model b l) (· < j) w) : w (l.length-j) = 0 := by
    induction k with
    | nil => rfl
    | shift t => exact (impulse b l).2 _ (by omega)
    | sub _ _ ih ih' => simp [ih,ih']
    | scale _ _ ih => simp [ih]
  have h := z s
  rw [Nat.sub_add_cancel (by omega),(impulse b l).1,mul_one] at h
  exact ha h

theorem isolate (s : Split l b u) (n : ℕ) :
    run l u n = (b:ℤ)^n * lead l u := by
  induction n with
  | zero => simp [lead]
  | succ n ih =>
    have f : run l u (n+1) - (b:ℤ)*run l u n = 0 := congrFun s n
    rw [sub_eq_zero.mp f,ih,pow_succ]; ring

/-- The selected coordinate can be read from a finite prefix. -/
theorem finite_test (l : List ℕ) (u v : Seq) (e : ∀ i ≤ l.length, u i = v i) :
    lead l u = lead l v := by
  induction l generalizing u v with
  | nil => exact e 0 le_rfl
  | cons a l ih =>
    change lead l (diff a u) = lead l (diff a v)
    apply ih
    intro i hi
    rw [diff,diff,e (i+1) (Nat.succ_le_succ hi),e i (Nat.le_succ_of_le hi)]

theorem active (s : Split l b u) (m : Content.Minimal (l.length+1) u) : lead l u ≠ 0 := by
  intro z
  obtain ⟨c,h⟩ := equation l b
  obtain ⟨t,nt,ht⟩ := generate ((h u).mp s) m ((h _).mp (valid b l))
  have g : run l u = 0 := funext fun n => by rw [isolate s,z,mul_zero]; rfl
  have zero {w} (k : Span u (fun _ => True) w) : run l w = 0 := by
    obtain ⟨d,f⟩ := expansion (l.map (fun x : ℕ => (x:ℤ)))
    have eq (v : Seq) : run l v = 0 ↔ Equation d v := by
      simp only [run,funext_iff,f,Pi.zero_apply,sub_eq_zero,Equation]
    exact (eq w).mpr (inherit_eq ((eq u).mp g) k)
  have scalar (v : Seq) (l : List ℕ) : run l (fun n => t*v n) = fun n => t*run l v n := by
    induction l generalizing v with
    | nil => rfl
    | cons a l ih =>
      change run l (diff a (fun n => t*v n)) = fun n => t*run l (diff a v) n
      rw [show diff a (fun n => t*v n) = fun n => t*diff a v n by funext n; unfold diff; ring,ih]
  have q := zero ht
  rw [scalar,output] at q
  exact nt (by simpa using congrFun q 0)

private theorem pump (p : 0 < a) (e : ∀ i ≥ k, (a:ℤ)^i ≤ diff a u i) :
    ∃ t, ∀ n ≥ t, (a:ℤ)^n ≤ u n ∧ u n < u (n+1) := by
  have big (j : ℕ) : (a:ℤ)^j*(a*u k+(j:ℤ)) ≤ a*u (k+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have t := mul_le_mul_of_nonneg_left ih (Int.natCast_nonneg a)
      have v : (a:ℤ)^j ≤ diff a u (k+j) :=
        (pow_le_pow_right₀ (by omega : (1:ℤ) ≤ a) (by omega : j ≤ k+j)).trans (e _ (by omega))
      have g := mul_le_mul_of_nonneg_left v (Int.natCast_nonneg a)
      unfold diff at g
      rw [pow_succ,Nat.cast_succ,← add_assoc k j]
      nlinarith only [t,g]
  refine ⟨k+((a:ℤ)^(k+1)-a*u k).toNat,fun n h => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  have l : (a:ℤ)^(k+j) ≤ u (k+j) := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < a by omega)
    apply le_trans _ (big j)
    calc
      _ = (a:ℤ)^j * a^(k+1) := by rw [pow_add,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have z := (pow_pos (show (0:ℤ) < a by omega) (k+j)).trans_le l
  have w := e (k+j) (by omega)
  unfold diff at w
  exact ⟨l,by nlinarith [show (1:ℤ) ≤ a by omega,pow_pos (show (0:ℤ) < a by omega) (k+j)]⟩

theorem growth (s : Split l b u) (o : Ordered l b) (p : 0 < lead l u) (t : Tall l b) :
    Growing u := by
  suffices general : ∀ (j : List ℕ) (v : Seq), Split j b v → Ordered j b → 0 < lead j v →
      (∀ a : ℕ, (∀ x ∈ j++[b], a ≤ x) → 0 < a → ∃ k, ∀ n ≥ k, (a:ℤ)^n ≤ v n) ∧
      (Tall j b → Growing v) from (general l u s o p).2 t
  intro j
  induction j with
  | nil =>
    intro v h _ g
    have e (n : ℕ) : v n = (b:ℤ)^n * lead [] v := isolate h _
    constructor
    · exact fun a k _ => ⟨0,fun n _ => by
        rw [e n]
        exact (pow_le_pow_left₀ (Int.natCast_nonneg a)
          (Int.ofNat_le.mpr (k b (by simp))) n).trans
          (le_mul_of_one_le_right (by positivity) (by omega))⟩
    · intro l
      have m : 2 ≤ b := by simpa [Tall] using l
      refine ⟨0,fun n _ => ?_⟩
      rw [e (n+1),e n,pow_succ]
      exact mul_lt_mul_of_pos_right (lt_mul_of_one_lt_right
        (pow_pos (by omega : (0:ℤ) < b) _) (by omega)) g
  | cons a j ih =>
    intro v h f g
    obtain ⟨d,r⟩ := List.pairwise_cons.mp f
    obtain ⟨lower,inc⟩ := ih (diff a v) h r g
    rcases Nat.eq_zero_or_pos a with rfl|a
    · constructor
      · intro w e k; have := e 0 (by simp); omega
      · intro t
        have t' : Tall j b := by simpa [Tall] using t
        obtain ⟨k,z⟩ := inc t'
        refine ⟨k+1,fun n h => ?_⟩
        obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
        simpa [diff] using z i (by omega)
    · obtain ⟨k,hk⟩ := lower _ d a
      obtain ⟨n,l⟩ := pump a hk
      refine ⟨fun w e _ => ⟨n,fun i hi => ?_⟩,fun _ => ⟨n,fun i hi => (l i hi).2⟩⟩
      exact (pow_le_pow_left₀ (Int.natCast_nonneg w)
        (Int.ofNat_le.mpr (e _ (by simp))) i).trans (l i hi).1

private theorem flip (u : Seq) (l : List ℕ) : run l (-u) = -run l u := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih =>
    change run l (diff a (-u)) = -run l (diff a u)
    rw [show diff a (-u) = -diff a u by funext i; simp [diff]; ring,ih]

theorem dies (s : Split l b u) (o : Ordered l b) (p : lead l u < 0) (t : Tall l b) :
    ∃ k, ∀ i ≥ k, u i < 0 := by
  have g : Split l b (-u) := by
    rw [Split,flip,show diff b (-run l u) = -diff b (run l u) by funext i; simp [diff]; ring]
    rw [show diff b (run l u) = 0 from s,neg_zero]
  have z : 0 < lead l (-u) := by simpa [lead,flip] using p
  obtain ⟨k,h⟩ := records (growth g o z t)
  refine ⟨k+1,fun i e => ?_⟩
  have a := (h k le_rfl).1
  have r := (h i (by omega)).2 k (by omega)
  simp only [Pi.neg_apply] at a r
  omega

def Range (u : Seq) : Set ℕ := {x | ∃ n, (x:ℤ) = u n}

theorem finite_of_bound {B : ℤ} (e : ∃ k, ∀ n ≥ k, u n ≤ B) :
    (Range u).Finite := by
  obtain ⟨k,g⟩ := e
  apply ((Set.finite_range (fun i : Fin k => (u i.val).toNat)).union (Set.finite_Iic B.toNat)).subset
  rintro x ⟨i,f⟩
  rcases lt_or_ge i k with l|l
  · exact .inl ⟨⟨i,l⟩,by simp [← f]⟩
  · have := g i l
    exact .inr (show x ≤ B.toNat by omega)

theorem infinite_of_growth (h : Growing u) : (Range u).Infinite := by
  intro f
  obtain ⟨b,e⟩ := f.bddAbove
  obtain ⟨n,k⟩ := records h
  have g (i : ℕ) : (i:ℤ) ≤ u (n+i) := by
    induction i with
    | zero => simpa using (k n le_rfl).1
    | succ i ih =>
      have := (k (n+(i+1)) (by omega)).2 (n+i) (by omega)
      omega
  let y := u (n+(b+1))
  have p : (b:ℤ) < y := by unfold y; have := g (b+1); omega
  have := e (show y.toNat ∈ Range u from ⟨n+(b+1),Int.toNat_of_nonneg (by omega : 0 ≤ y)⟩)
  omega

theorem short (s : Split l b u) (o : Ordered l b) (t : ¬Tall l b) :
    (Range u).Finite := by
  have bm : b ≤ 1 := by unfold Tall at t; omega
  have z : ∀ i ∈ l, i = 0 := by
    intro i f
    have e := (List.pairwise_append.mp o).2.2 i f b (by simp)
    exact (by by_contra v; exact t (.inr ⟨by omega,by rwa [← show i = 1 by omega]⟩))
  have eq (j : List ℕ) (g : ∀ i ∈ j, i = 0) (v : Seq) (n) :
      run j v n = v (n+j.length) := by
    induction j generalizing v with
    | nil => rfl
    | cons a j ih =>
      obtain rfl := g a (by simp)
      change run j (diff 0 v) n = _
      rw [ih (fun i h => g i (by simp [h]))]
      simp [diff,add_assoc]
  apply finite_of_bound (B := max 0 (lead l u))
  refine ⟨l.length+1,fun n h => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show l.length ≤ n by omega)
  rw [← eq _ z u i,isolate s]
  have p : 0 < i := by omega
  rcases show b = 0 ∨ b = 1 by omega with rfl|rfl <;> simp [p.ne']

theorem finite_easy (h : (Range u).Finite) : Easy (observed u) := by
  obtain ⟨b,e⟩ := h.bddAbove
  have m : Masked.Periodic (fun x => ∃ n, (x:ℤ) = u n) :=
    ⟨b+1,1,by decide,fun x a y d _ =>
      ⟨fun f => (a.not_gt (Nat.lt_succ_of_le (e (show x ∈ Range u from f)))).elim,
        fun f => (d.not_gt (Nat.lt_succ_of_le (e (show y ∈ Range u from f)))).elim⟩⟩
  exact easy_of (by decide : 2 ≤ 2) (single_tr (Clock.close (Masked.periodic_form m _)))

def Visible (l : List ℕ) (b : ℕ) (u : Seq) := Tall l b ∧ 0 < lead l u

theorem infinite_iff (s : Split l b u) (o : Ordered l b) (m : Content.Minimal (l.length+1) u) :
    (Range u).Infinite ↔ Visible l b u := by
  refine ⟨fun e => ?_,fun h => infinite_of_growth (growth s o h.2 h.1)⟩
  have f : Tall l b := by by_contra t; exact e (short s o t)
  refine ⟨f,?_⟩
  rcases (active s m).lt_or_gt with t|t
  · obtain ⟨k,g⟩ := dies s o t f
    exact (e (finite_of_bound (B := 0) ⟨k,fun i h => (g i h).le⟩)).elim
  exact t

theorem equivalent (s : Split l b u) (o : Ordered l b)
    (m : Content.Minimal (l.length+1) u) (h : Visible l b u) :
    Masked.Equivalent (observed u) (observed (model b l)) := by
  obtain ⟨c,e⟩ := equation l b
  have a := (e _).mp s
  have v := valid b l
  have f := (e _).mp v
  have g := growth s o h.2 h.1
  have w := growth v o (by simp [lead,output]) h.1
  exact ⟨Recovery.transfer f (minimal b l) w a,Recovery.transfer a m g f⟩

/-- An arbitrary-order normal form for a minimal nonnegative split
equation. Both oracle comparisons use the same test and language. -/
theorem classify (s : Split l b u) (o : Ordered l b)
    (m : Content.Minimal (l.length+1) u) (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (observed u)) ↔
      (Visible l b u → Nat.RecursiveIn O (truth (observed (model b l))))) ∧
    (Compiles O (holds (observed u)) ↔
      (Visible l b u → Compiles O (holds (observed (model b l))))) := by
  by_cases h : Visible l b u
  · obtain ⟨a,b⟩ := equivalent s o m h
    exact ⟨⟨fun g _ => b.decide g,fun g => a.decide (g h)⟩,
      ⟨fun g _ => b.compiler g,fun g => a.compiler (g h)⟩⟩
  · have finite : (Range u).Finite := by
      by_contra e
      exact h ((infinite_iff s o m).mp e)
    obtain ⟨a,b⟩ := finite_easy finite O
    exact ⟨⟨fun _ a => (h a).elim,fun _ => b⟩,⟨fun _ a => (h a).elim,fun _ => a⟩⟩

end Extensions.NormalForm
