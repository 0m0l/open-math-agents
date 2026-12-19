import Mathlib

/-!
# OEIS A390596: a constant from Tao's estimate for the Collatz map.

Source: https://oeis.org/A390596
Credit: @sia536918-cell

The entry records the decimal expansion of

  `exp (h (log 2 / log 3))`,   `h x = - x * log x - (1 - x) * log (1 - x)`,

a constant that appears in an estimate of the number of possible counterexamples of a weak
version of the Collatz conjecture. OFFSET 1; the entry's EXAMPLE line reads
`1.93181310646687544721107583560...` and its DATA section lists the digits
`1, 9, 3, 1, 8, 1, 3, 1, 0, 6, 4, 6, 6, 8, 7, ...`.

`main` pins the constant to the interval between two neighbouring 30-digit truncations, which
is the usual way of stating a decimal expansion: the bound `a < v < b` with `b - a = 10 ^ (-30)`
fixes the first 30 digits of `v`. The digits were checked independently against the entry.
-/

namespace OMA.S_oeis_a390596

/-- The binary entropy `h x = - x log x - (1 - x) log (1 - x)`. -/
noncomputable def h (x : ℝ) : ℝ := -x * Real.log x - (1 - x) * Real.log (1 - x)

/-- The constant of the entry: `exp (h (log 2 / log 3))`. -/
noncomputable def v : ℝ := Real.exp (h (Real.log 2 / Real.log 3))

theorem main :
    (1.931813106466875447211075835606 : ℝ) < v ∧ v < (1.931813106466875447211075835607 : ℝ) := by
  sorry

end OMA.S_oeis_a390596
