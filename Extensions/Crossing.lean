import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Dimension bookkeeping at the crossed seven-site example. The local
dimension assumptions, including the two different projections onto
the common label subspace, come from the alternating-form argument.
This file proves the resulting linear inequality, not those hypotheses.
-/

namespace Extensions.Crossing

/-- Sums of dimensions on the incidence pairs, two crossing triples and
the common X space force a loss of at least n/14 whole GHZ bits before
rounding. All variables are real so that no floor assumption enters. -/
theorem obstruction (n k r s w sw rw d0 d1 d2 d3 d4 d5 e f : ℝ)
    (rmax : r ≤ 6*n-2*k+d0+d5)
    (smax : s ≤ 6*n-2*k+d1+d2)
    (wmax : w ≤ 6*n-2*k+d3+d4)
    (intSW : sw ≤ s+w-d2-d3+(4*n-k))
    (intRW : rw ≤ r+w-d4-d5+(4*n-k))
    (rmin : d1 ≤ r) (smin : d0 ≤ s)
    (d0max : d0 ≤ 2*n) (d1max : d1 ≤ 2*n)
    (d3max : d3 ≤ 2*n) (d4max : d4 ≤ 2*n)
    (emin : d0+d5-sw ≤ e) (fmin : d1+d2-rw ≤ f)
    (left : 2*k-d0-d5-d3+e+f ≤ 9*n)
    (right : 2*k-d1-d2-d4+e+f ≤ 9*n) :
    14*k ≤ 55*n := by
  have pairBound : 4*n-4*(4*n-k) ≤ d2+d5 := by
    linarith only [rmin,smin,rmax,smax]
  have sumBound : 8*n-10*(4*n-k)+d2+d5-d3-d4 ≤ e+f := by
    linarith only [intSW,intRW,emin,fmin,rmax,smax,wmax]
  linarith only [left,right,sumBound,pairBound,d0max,d1max,d3max,d4max]

/-- Routing parameters for one through four copies. If two common
arms use a split helper, a single capacity suffices per tree. -/
theorem split_use (n a b c e f : ℕ)
    (copies : a+b+c=n-1) (positive : 0<n)
    (first : e ≤ 1+a) (second : f ≤ 1+a) : b+c+e+f ≤ 2*n := by
  omega

end Extensions.Crossing
