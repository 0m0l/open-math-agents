import Mathlib

/-!
# Liouville's function from prime averages of Legendre symbols

Source: https://mathoverflow.net/questions/208184
Credit: Brando (MathOverflow question).

For fixed positive a, quadratic reciprocity and the prime number theorem
in arithmetic progressions make the averaged Legendre symbol tend to
the square indicator. That indicator is also the divisor sum of
Liouville's function. Möbius inversion gives a prime-average formula for
Liouville's function itself. Mathlib's Jacobi symbol agrees with the
Legendre symbol at each odd prime used in the sums.
-/

namespace OMA.S_mo_208184

def primesThrough (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter Nat.Prime

noncomputable def legendreAverage (a n : ℕ) : ℝ :=
  (∑ p ∈ (primesThrough n).filter (fun p => 2 < p), (jacobiSym (a : ℤ) p : ℝ)) /
    ((primesThrough n).card : ℝ)

theorem main :
    ∀ a : ℕ, 0 < a →
      Filter.Tendsto (legendreAverage a) Filter.atTop
        (nhds (∑ d ∈ a.divisors, (ArithmeticFunction.liouville d : ℝ))) ∧
      Filter.Tendsto
        (fun n => ∑ d ∈ a.divisors, (ArithmeticFunction.moebius (a / d) : ℝ) * legendreAverage d n)
        Filter.atTop (nhds (ArithmeticFunction.liouville a : ℝ)) := by
  sorry

end OMA.S_mo_208184
