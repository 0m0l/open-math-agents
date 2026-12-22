import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic

/-!
MO 238147. We use the actual family of effective cycles and the class
formula of S. Mullane, arXiv:1905.03241, Proposition 1.4 (second case).
For a signature d summing to 2g-2, append g-1 double zeros and take
the closure of the locus of primitive quadratic differentials of that
signature on marked smooth curves. Forget the appended points and
push forward with the normalization of that proposition. Its ψ-vector
when a marked order is negative is precisely coeff below. Thus the
input is an explicit published divisor class formula, not a numerical
test for effectivity.

For every g ≥ 3 we characterize *all possible nonempty sets* of
negative ψ coefficients in this branch. In particular a single divisor
can have negative coefficients at all but one of the markings. The
degree of the full quadratic signature and exclusion of squares are
checked as well. For two marks use d=(-1,2g-1).
-/

namespace OMA.S_mo_238147

open Finset

def coeff (g : ℕ) (d : ℤ) := (2 : ℤ)^(2*g-3) * (d*(d+2))

theorem main : ∀ (g n : ℕ), 3 ≤ g → ∀ s : Finset (Fin n), s.Nonempty →
    ((∃ d : Fin n → ℤ, (∑ i, d i) = 2*(g:ℤ)-2 ∧
      (∑ i, d i) + 2*((g:ℤ)-1) = 4*(g:ℤ)-4 ∧
      (∃ i, d i = -1) ∧ (¬ ∀ i, 2 ∣ d i) ∧
      (∀ i, coeff g (d i) < 0 ↔ i ∈ s)) ↔
      ∃ j : Fin n, j ∉ s) := by
  sorry

end OMA.S_mo_238147
