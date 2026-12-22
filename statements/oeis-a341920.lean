import Mathlib

/-!
# A341920: Number of simple strong triangulations of a fixed pentagon with n interior nodes.

Source: https://oeis.org/A341920
Credit: @vivanpoddar

The sequence (offset 1) begins 1, 5, 20, 85, 385, 1836, 9120, 46805, 246675, 1328925, 7292688, ...
The entry records the following conjectures (Peter Bala, Feb 06 2022):
  (F1) a(n) = 5*(5*n-3)*binomial(3*n,n)/((n+1)*(2*n+1)*(2*n+3)).
  (F2) a(n+1) = 3*(3*n+1)*(3*n+2)*(5*n+2)/(2*(n+2)*(2*n+5)*(5*n-3))*a(n).

Reading: the sequence is taken to be the one given by the conjectured closed form (F1) (as a
rational number), and the theorem states that the conjectured first-order recurrence (F2) holds
for this sequence for all n >= 1 (the offset of the entry).

Numerical check (Python): (F1) reproduces all 25 terms of the DATA section, and (F2) holds for
all 1 <= n < 300.
-/

namespace OMA.S_oeis_a341920

/-- A341920 by the conjectured closed form (F1). -/
def a (n : ℕ) : ℚ :=
  5 * (5 * (n : ℚ) - 3) * (Nat.choose (3 * n) n : ℚ) / (((n : ℚ) + 1) * (2 * n + 1) * (2 * n + 3))

/-- The conjectured recurrence (F2) holds for the closed form (F1). -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    a (n + 1) = 3 * (3 * (n : ℚ) + 1) * (3 * n + 2) * (5 * n + 2) /
      (2 * ((n : ℚ) + 2) * (2 * n + 5) * (5 * n - 3)) * a n := by
  sorry

end OMA.S_oeis_a341920
