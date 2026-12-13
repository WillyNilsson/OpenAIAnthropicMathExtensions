import Main
import SchoenfeldRH.Main
import Extensions.Arrays

/-! Composition on the toolchain shared by the two upstream projects.
No extra assumption is provided to these four results. -/
namespace CertifiedAlphabet
open Extensions

theorem schoenfeld : Alphabets.Schoenfeld :=
  SchoenfeldRH.schoenfeldBoundStrict_iff_riemannHypothesis.mpr riemannHypothesis

theorem primePower (x : ℕ) (hx : 2 ≤ x) :
    ∃ q : ℕ, IsPrimePow q ∧ x ≤ q ∧ 6*q ≤ 7*x :=
  Alphabets.alphabet_bound schoenfeld x hx

theorem explicitWindow (x : ℝ) (hx : 256 ≤ x) :
    ∃ q : ℕ, IsPrimePow q ∧ x < q ∧ (q : ℝ) ≤ x*(1+Alphabets.rho x)/(1-Alphabets.rho x) :=
  Alphabets.calibrated schoenfeld x hx

theorem generator (n : ℕ) (hn : 3 ≤ n) :
    ∃ q, IsPrimePow q ∧ n-1 ≤ q ∧ 6*q ≤ 7*(n-1) ∧
      ∃ f : Fin q × Fin q → Fin n → Fin q,
        ∀ i j, i ≠ j → Function.Bijective (fun x => (f x i, f x j)) :=
  Arrays.exists_generator schoenfeld n hn

end CertifiedAlphabet
