import Mathlib

/-!
# A system of homogeneous linear equations

Source: https://mathoverflow.net/questions/303732

Seva asks whether fewer than three times the prime number of plane points
can support a solution to the three families of line-sum equations, with
nonzero support meeting every affine line. The answer is yes for every
prime and primitive root in the question. The two axes and the diagonal
suffice.

The variables are extended by zero off `S`, so the sums can run over
whole horizontal, vertical and diagonal lines. The exponent uses the
least nonnegative representative in `ZMod p`. Any affine line is the
solution set of `a*x+b*y=c` with a nonzero coefficient vector, so the last
condition says precisely that the nonzero support meets every line.
The zero-extension formulation is suggested by Max Alekseyev in the
source comments. The page has no posted solution.
-/

namespace OMA.S_mo_303732

open scoped BigOperators

def weight {p : ℕ} (ω : ℂ) (x : ZMod p) : ℂ := ω ^ x.val

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], 10 < p → ∀ ω : ℂ, IsPrimitiveRoot ω p →
      ∃ S : Finset (ZMod p × ZMod p), ∃ f : ZMod p × ZMod p → ℂ,
        S.card < 3 * p ∧
        (∀ z ∉ S, f z = 0) ∧
        (∀ y, ∑ x : ZMod p, f (x,y) = 0) ∧
        (∀ x, ∑ y : ZMod p, f (x,y) = 0) ∧
        (∀ d, ∑ x : ZMod p, weight ω x * f (x,x-d) = 0) ∧
        (∀ a b c : ZMod p, (a ≠ 0 ∨ b ≠ 0) →
          ∃ z ∈ S, a * z.1 + b * z.2 = c ∧ f z ≠ 0) := by
  sorry

end OMA.S_mo_303732
