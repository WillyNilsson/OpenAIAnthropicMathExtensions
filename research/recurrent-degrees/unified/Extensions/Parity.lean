import Extensions.Trim
import Extensions.SignedRoots

/-! Any order and arbitrary signs. Squaring can create collisions, so
cancel inactive factors independently on each parity before testing.
The last two theorems use no restriction on characteristic roots. -/
namespace Extensions.Parity
open NormalForm Recurrences Clipping TwoRoots
open SignedRoots (sq square part)

variable {s : List ℤ} {u : Seq}

theorem stride (a : ℤ) (u : Seq) (i : ℕ) :
    diff (sq a) (part u i) = part (diff (-a) (diff a u)) i := by
  funext n
  unfold diff part
  rw [square,show 2*(n+1)+i = 2*n+i+1+1 by omega]
  ring

theorem squares (e : applyRoots s u = 0) (i : ℕ) :
    run (s.map sq) (part u i) = 0 := by
  induction s generalizing u with
  | nil => change u = 0 at e; rw [e]; rfl
  | cons a s ih =>
    change run (s.map sq) (diff (sq a) (part u i)) = 0
    rw [stride]
    apply ih
    rw [← commute,show applyRoots s (diff a u) = 0 from e]
    funext n
    simp [diff]

def test (s : List ℤ) (u : Seq) :=
  Trim.test (s.map sq) (part u 0) || Trim.test (s.map sq) (part u 1)

theorem finite_input (s : List ℤ) (u v : Seq) (e : ∀ i < 2*s.length, u i = v i) :
    test s u = test s v := by
  have g (i : ℕ) (h : i < 2) := (Trim.finite_input (s.map sq) (part u i) (part v i)
    (fun j p => e _ (by rw [List.length_map] at p; omega))).2
  rw [test,test,g 0 (by decide),g 1 (by decide)]

theorem infinite_iff (o : (s.map sq).Pairwise (· ≤ ·)) (e : applyRoots s u = 0) :
    (Range u).Infinite ↔ test s u = true := by
  have g : Range u = Range (part u 0) ∪ Range (part u 1) :=
    Set.ext (SignedRoots.split u)
  rw [g,Set.infinite_union,test,Bool.or_eq_true,
    (Trim.reduce o (squares e 0)).1,(Trim.reduce o (squares e 1)).1]

theorem finite_case (o : (s.map sq).Pairwise (· ≤ ·)) (e : applyRoots s u = 0)
    (h : test s u = false) : Easy (observed u) := by
  apply finite_easy
  by_contra x
  have := (infinite_iff o e).mp x
  simp [h] at this

/-- Finiteness of the nonnegative range can encode ultimate positivity.
This transformation changes the recurrence and its degree need not change. -/
def boost (u : Seq) : Seq := fun n => - (2:ℤ)^n * u n

theorem boost_equation {r : ℕ} {c : Fin r → ℤ} (e : Equation c u) :
    Equation (fun j : Fin r => (2:ℤ)^(r-j.val)*c j) (boost u) := by
  intro n
  unfold boost
  rw [e n,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show n+r = (r-j.val)+(n+j.val) by omega,pow_add]
  ring

theorem ultimate (u : Seq) :
    (Range (boost u)).Finite ↔ ∃ k, ∀ n ≥ k, 0 ≤ u n := by
  constructor
  · intro f
    obtain ⟨b,h⟩ := f.bddAbove
    refine ⟨b,fun n p => ?_⟩
    by_contra! a
    have q : (n:ℤ) < (2:ℤ)^n := by exact_mod_cast Nat.lt_two_pow_self
    have y : (2:ℤ)^n ≤ boost u n := by
      unfold boost
      nlinarith [mul_nonneg (show (0:ℤ) ≤ 2^n by positivity) (show 0 ≤ -u n - 1 by omega)]
    have := h (show (boost u n).toNat ∈ Range (boost u) from
      ⟨n,Int.toNat_of_nonneg (by omega)⟩)
    omega
  · rintro ⟨k,g⟩
    exact finite_of_bound (B := 0)
      ⟨k,fun n h => mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) (g n h)⟩
end Extensions.Parity
