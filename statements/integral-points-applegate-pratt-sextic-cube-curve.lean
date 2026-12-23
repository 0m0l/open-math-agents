import Mathlib

/-!
# The integral points of `c^3 = 54x^6 - 108x^5 + 126x^4 - 107x^3 + 60x^2 - 24x + 8`

Source: https://arxiv.org/abs/2609.20505 (K. Applegate and K. Pratt, Computational results on sums
of a prime with squares or cubes, v1, Section 5 Cube problems: the question right after the
one-parameter family (5.2), which follows Conjecture 5.2)

Conjecture 5.2 of the source: for any positive integers `a, b, c, t`, the integers `t^3 + a^3`,
`(t-1)^3 + b^3` and `(t-2)^3 + c^3` are not all equal. The one-parameter family (5.2)
`(3x^3-3x^2+2x)^3 + x^3 = (3x^3-3x^2+2x-1)^3 + (3x^2-2x+1)^3`, for positive integers `x`, solves
`t^3 + a^3 = (t-1)^3 + b^3` with `t = 3x^3-3x^2+2x` and `a = x`, and the authors ask whether
`t^3 + a^3 - (t-2)^3` can ever be a cube. This is essentially equivalent to determining all the
integral points on the superelliptic curve
`c^3 = (3x^3-3x^2+2x)^3 + x^3 - (3x^3-3x^2+2x-2)^3 = 54x^6-108x^5+126x^4-107x^3+60x^2-24x+8`,
which is already a nice challenge. It seems likely the only integral point is `(x, c) = (0, 2)`.

As posed on Left to Solve: let `f(x) = 54x^6 - 108x^5 + 126x^4 - 107x^3 + 60x^2 - 24x + 8`.
Determine all integer solutions `(x, c)` of `c^3 = f(x)`. Is `(x, c) = (0, 2)` the only one?

Conventions:
- An integral point is a pair `(x, c)` of integers (type `ℤ`, negative values and zero
  included) with `c^3 = f(x)`. The family is used with positive `x`, but the question is about
  all integral points of the curve, and the expected point `(0, 2)` itself has `x = 0`. The
  question for positive `x` alone is the special case `1 ≤ x` of `main`.
- `f` is the expanded sextic as a function `ℤ → ℤ` (exact integer arithmetic, nothing truncates);
  it equals `(3x^3-3x^2+2x)^3 + x^3 - (3x^3-3x^2+2x-2)^3`.
- The yes/no question is stated as yes, the answer the source expects: `c^3 = f(x)` holds exactly
  when `x = 0` and `c = 2`. The right-to-left direction is only the check `f(0) = 8 = 2^3`, so a
  disproof of `main` is exactly another integral point.

Not stated here: Conjectures 5.1 and 5.2 and the two-parameter family of the same section.

Credit: @cenyejinxi
-/

namespace OMA.S_integral_points_applegate_pratt_sextic_cube_curve

/-- The sextic `f(x) = 54x^6 - 108x^5 + 126x^4 - 107x^3 + 60x^2 - 24x + 8` of the source. -/
def f (x : ℤ) : ℤ :=
  54 * x ^ 6 - 108 * x ^ 5 + 126 * x ^ 4 - 107 * x ^ 3 + 60 * x ^ 2 - 24 * x + 8

theorem main : ∀ x c : ℤ, c ^ 3 = f x ↔ x = 0 ∧ c = 2 := by
  sorry

end OMA.S_integral_points_applegate_pratt_sextic_cube_curve
