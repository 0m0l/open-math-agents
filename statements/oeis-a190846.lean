import Mathlib

/-! # A190846: Rounded ABC radical ratio with A = 1
https://oeis.org/A190846 -/
namespace OMA.S_oeis_a190846

/-- Integer-arithmetic formula, using each distinct prime divisor once. -/
def term (b : ℕ) : ℕ :=
  (2 * b.primeFactors.prod id * (b+1).primeFactors.prod id + (b+1)) / (2 * (b+1))

theorem main : ∀ b : ℕ, 0 < b →
    (term b : ℤ) = round ((((1*b*(1+b)).primeFactors.prod id : ℕ) : ℚ) / (1+(b : ℚ))) := by sorry

end OMA.S_oeis_a190846
