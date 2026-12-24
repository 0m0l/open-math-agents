import Mathlib

/-!
# Parametric normalized Fermat curves (Fermat functions)

Source: https://mathoverflow.net/questions/242558
Credit: @bry789123-star

On the way to its question the post records the formula
`(g/f)^{-1}(x) = ∫_0^x dt / (1 + t^3)` and the value
`mu = (g/f)^{-1}(1) = pi / (3 sqrt 3) + (1/3) ln 2`.
Stated here is the exact evaluation these two lines assert together:
the integral of `1 / (1 + t^3)` over `[0, 1]` equals `pi / (3 sqrt 3) + (1/3) ln 2`.
The post's wider question (periodicity of the Fermat functions `f`, `g` and the
meaning of `ln(-1)` there) is not what is stated.
-/

namespace OMA.S_mo_242558

theorem main : ∫ t in (0 : ℝ)..1, 1 / (1 + t ^ 3) =
    Real.pi / (3 * Real.sqrt 3) + 1 / 3 * Real.log 2 := by
  sorry

end OMA.S_mo_242558
