import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Numerical investigation of the constant residual in Tao's series `∑ |sin n|^n / n`

Source: https://mathoverflow.net/questions/509124, question body: the Laplace approximation of
the integral is written as `√(2/π) ∑_{k ≥ 1} (kπ)^{-3/2} = √(2/π^4) ζ(3/2) ≈ 2.028`, from which
the question concludes that the whole sum is about `2.52`.
Credit: @yhay81

Conventions: `ζ(3/2)` is written as its Dirichlet series `∑_{k ≥ 1} 1 / k^{3/2}` (a `tsum` over
`k + 1`, `k : ℕ`, with the real power `rpow`). The printed value `≈ 2.028` is read as agreement to
the three printed decimals: the distance to `2.028` is below `0.001`.

The equality `√(2/π) ∑ (kπ)^{-3/2} = √(2/π^4) ζ(3/2)` in the question is correct; what is stated
here is the numerical value printed for it (the true value is about `0.374`). Not stated: the
Laplace approximation itself, the residual `C ≈ 0.49`, the series `∑ |sin n|^n / n`, and the
question's request for an analytical framework.
-/

namespace OMA.S_mo_509124

open Real

/-- The question's numerical value: `√(2/π^4) ζ(3/2) ≈ 2.028`. -/
theorem main :
    |√(2 / π ^ 4) * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) - 2.028| < 0.001 := by
  sorry

end OMA.S_mo_509124
