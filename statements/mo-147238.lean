import Mathlib

/-!
# A vanishing integral of `(a x⁴ + b π x³ + c π² x²) log(sin x)` forces `a = b = c = 0`

Source: https://mathoverflow.net/questions/147238
Credit: @ymontenegro

Question (MathOverflow 147238, 2013): "Is the following (⋆) true for a,b,c ∈ ℤ?
∫_0^{π/2} (a x⁴ + b π x³ + c π² x²) log(sin x) dx = 0 ⇒ a = b = c = 0 (⋆)".
The asker proves that (⋆) implies the irrationality of `ζ(5)/(ζ(2)ζ(3))`. Each of the three
coefficient integrals, divided by `π⁵`, is a `ℚ`-linear combination of `log 2`, `ζ(3)/π²` and
`ζ(5)/π⁴`. The combination matrix is invertible, so (⋆) is equivalent to the linear independence
of these three numbers over `ℚ`. The question has no answers.

Formalization notes:
- `main` states (⋆) for all integers `a, b, c`. This is the affirmative answer to "Is (⋆) true?".
- On `(0, π/2]` we have `sin x > 0`. Each term has a factor `x²`, and `x² log(sin x) → 0` as
  `x → 0⁺`, so the integrand extends continuously to `[0, π/2]`. With `Real.log 0 = 0` its value at
  `0` is that limit, `0`. The interval integral is therefore the proper integral of the continuous
  extension, which equals the source's convergent improper integral.
-/

namespace OMA.S_mo_147238

open Real

theorem main : ∀ a b c : ℤ,
    (∫ x in (0 : ℝ)..(π / 2),
        ((a : ℝ) * x ^ 4 + (b : ℝ) * π * x ^ 3 + (c : ℝ) * π ^ 2 * x ^ 2) * log (sin x)) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  sorry

end OMA.S_mo_147238
