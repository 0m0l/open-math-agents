import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Basic

/-!
# A split prime is a sum of two squares in exactly 8 ways

Source: https://mathoverflow.net/questions/181495, question body: for a prime `p ≡ 1 (mod 4)`,
`p = a² + b²` in an essentially unique way: one can switch the signs of `a` or `b` or
interchange them, giving a total of `8` points `(a, b)` on the circle `|z| = √p`.
Credit: @yhay81

Conventions. Points are pairs of integers `(a, b) ∈ ℤ × ℤ`, and `Set.ncard` counts them.

Stated here: for every prime `p ≡ 1 (mod 4)` there are exactly `8` pairs `(a, b) ∈ ℤ²` with
`a² + b² = p`.

Not stated: the question's actual ask (the angular distribution of these points as `p`
varies, and the analogues for other number fields), and the comments' equidistribution
results.
-/

namespace OMA.S_mo_181495

/-- A prime `p ≡ 1 (mod 4)` has exactly `8` representations `p = a² + b²` with `a, b ∈ ℤ`. -/
theorem main : ∀ p : ℕ, p.Prime → p % 4 = 1 →
    {x : ℤ × ℤ | x.1 ^ 2 + x.2 ^ 2 = (p : ℤ)}.ncard = 8 := by
  sorry

end OMA.S_mo_181495
