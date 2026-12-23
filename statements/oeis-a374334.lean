import Mathlib

/-!
# A374334: a(n) is the numerator of x(n) = (16*x(n-1) + (120*n^2 - 89*n + 16)/(512*n^4 - 1024*n^3 + 712*n^2 - 206*n + 21)) mod 1, with x(0) = 0.

Source: https://oeis.org/A374334
Credit: @moopmopper

Comment in the entry: In the same paper, on p. 513, they [Bailey and Borwein] conjecture that,
for n >= 1, y(n) = floor(16*x(n)) = A062964(n+1).

Conventions:
* x(0) = 0 and x(n) = (16 x(n-1) + r(n)) mod 1 for n >= 1, with
  r(n) = (120n^2 - 89n + 16)/(512n^4 - 1024n^3 + 712n^2 - 206n + 21), computed in the rationals;
  mod 1 is the fractional part `Int.fract`. The denominator of r(n) is positive for n >= 1.
* A062964 is Pi in hexadecimal, offset 1: A062964(1) = 3 is the integer part and A062964(n+1)
  is the n-th hexadecimal digit after the point, i.e. floor(16^n * Pi) mod 16 (this is the
  entry's formula floor(16^n Pi) - 16 floor(16^(n-1) Pi) with the index matched to the data).
* The conjecture: for every n >= 1, floor(16 x(n)) = floor(16^n Pi) mod 16.
-/

namespace OMA.S_oeis_a374334

/-- The rational term `r(n) = (120n² - 89n + 16)/(512n⁴ - 1024n³ + 712n² - 206n + 21)`. -/
def r (n : ℕ) : ℚ :=
  (120 * (n : ℚ) ^ 2 - 89 * n + 16) / (512 * (n : ℚ) ^ 4 - 1024 * n ^ 3 + 712 * n ^ 2 - 206 * n + 21)

/-- The Bailey-Borwein sequence `x(0) = 0`, `x(n) = (16 x(n-1) + r(n)) mod 1`. -/
def x : ℕ → ℚ
  | 0 => 0
  | n + 1 => Int.fract (16 * x n + r (n + 1))

theorem main : ∀ n : ℕ, 1 ≤ n → ⌊16 * x n⌋ = ⌊(16 : ℝ) ^ n * Real.pi⌋ % 16 := by
  sorry

end OMA.S_oeis_a374334
