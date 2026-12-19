import Mathlib

/-!
# OEIS A330191

For eligible discriminants `-d ≡ 0` or `1 (mod 4)`, the sequence lists the
values `d` whose class group exponent `E(-d)` is greater than 2 and whose
least prime `b(-d)` with `Kronecker(-d, b(-d)) = 1` is greater than
`sqrt(d / 4)`. The offset is 1.
-/

namespace OMA.S_oeis_a330191

/-- The initial terms of OEIS A330191, indexed from 1. -/
def a (n : ℕ) : ℕ :=
  [76, 108, 172, 252, 268, 387, 400, 540, 588, 592, 603, 652, 988, 1068,
    1072, 1332, 1467, 2088, 2608, 2832, 2907, 3712, 4075, 5868][n - 1]!

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 24 →
    a n =
      [76, 108, 172, 252, 268, 387, 400, 540, 588, 592, 603, 652, 988, 1068,
        1072, 1332, 1467, 2088, 2608, 2832, 2907, 3712, 4075, 5868][n - 1]! := by
  sorry

end OMA.S_oeis_a330191
