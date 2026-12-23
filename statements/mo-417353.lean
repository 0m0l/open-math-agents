import Mathlib

/-!
# Majorizing the triangle wave by trigonometric polynomials

Source: https://mathoverflow.net/questions/417353

Let `f α = |{α} - 1/2|` and `e r = exp (2 π i r)`. Among trigonometric polynomials
`F α = ∑_{|n| ≤ N} a_n e (n α)` with complex coefficients and `f ≤ F` on `[0, 1]`
(so `F` is real there), the question asks for the one minimizing `∫_0^1 F`.

For even degree `N = 2m`, write `M = N + 1 = 2m + 1`. The minimal integral is
`1/4 + 1/(4 M^2)`, the minimizer is unique, and it is the trigonometric polynomial of
degree `N` that interpolates `f` at every node `j/M` and also matches the slope of `f`,
namely `-1` below `1/2` and `1` above, at every node `j/M` with `1 ≤ j ≤ N`.
The lower bound comes from the quadrature rule `∫_0^1 F = (1/M) ∑_j F (j/M)`, exact in
degree `N`. Positivity of the interpolant follows by writing `f` as a difference of
periodic Bernoulli functions and counting zeros of second derivatives.

For odd `N` the extremal touching points are not equally spaced and solve
transcendental equations; this statement covers the even degrees.
-/

namespace OMA.S_mo_417353

open MeasureTheory Real

/-- The additive character `e r = exp (2 π i r)`. -/
noncomputable def e (r : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * r)

/-- The function to be majorized: `|{α} - 1/2|`. -/
noncomputable def f (α : ℝ) : ℝ := |Int.fract α - 1 / 2|

/-- The trigonometric polynomial `∑_{|n| ≤ N} a_n e (n α)`. -/
noncomputable def trigPoly (N : ℕ) (a : ℤ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, a n * e (n * α)

/-- `trigPoly N a` is real valued and lies above `f` on `[0, 1]`. -/
def IsMajorant (N : ℕ) (a : ℤ → ℂ) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, (trigPoly N a α).im = 0 ∧ f α ≤ (trigPoly N a α).re

/-- The integral `∫_0^1 F`. -/
noncomputable def integralOver (N : ℕ) (a : ℤ → ℂ) : ℂ :=
  ∫ α in (0 : ℝ)..1, trigPoly N a α

/-- The minimal value `1/4 + 1/(4 M^2)` for degree `N = M - 1`. -/
noncomputable def minValue (M : ℕ) : ℝ := 1 / 4 + 1 / (4 * (M : ℝ) ^ 2)

/--
For even degree `N = 2m` with `M = 2m + 1`: the minimal integral of a majorant is
`1/4 + 1/(4 M^2)`; it is attained; every minimizer interpolates `f` at all nodes `j/M`
and matches the slope of `f` at the nodes `j/M` with `1 ≤ j ≤ N`; and the minimizer
is unique as a function.
-/
theorem main : ∀ m : ℕ,
    (∃ a : ℤ → ℂ, IsMajorant (2 * m) a ∧
        integralOver (2 * m) a = ((minValue (2 * m + 1) : ℝ) : ℂ)) ∧
    (∀ a : ℤ → ℂ, IsMajorant (2 * m) a →
        minValue (2 * m + 1) ≤ (integralOver (2 * m) a).re) ∧
    (∀ a : ℤ → ℂ, IsMajorant (2 * m) a →
        (integralOver (2 * m) a).re = minValue (2 * m + 1) →
        (∀ j : ℕ, j ≤ 2 * m →
          trigPoly (2 * m) a (j / (2 * m + 1)) = ((f (j / (2 * m + 1)) : ℝ) : ℂ)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 * m →
          HasDerivAt (trigPoly (2 * m) a)
            (if 2 * j < 2 * m + 1 then (-1 : ℂ) else 1) (j / (2 * m + 1)))) ∧
    (∀ a b : ℤ → ℂ, IsMajorant (2 * m) a → IsMajorant (2 * m) b →
        (integralOver (2 * m) a).re = minValue (2 * m + 1) →
        (integralOver (2 * m) b).re = minValue (2 * m + 1) →
        ∀ α : ℝ, trigPoly (2 * m) a α = trigPoly (2 * m) b α) := by
  sorry

end OMA.S_mo_417353
