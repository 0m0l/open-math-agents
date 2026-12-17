import Mathlib

/-!
# Complex beta function integral evaluation

Source: https://mathoverflow.net/questions/452277
Credit: @Andyi955

MathOverflow question 452277 asks for a proof of the complex beta function identity (a special case
of Aomoto's complex Selberg integral, also attributed to R. S. Strichartz):

`∫_{ℝ²} (x ^ 2 + y ^ 2) ^ (α - 1) * ((1 - x) ^ 2 + y ^ 2) ^ (β - 1) dx dy`
`= (sin (π * α) * sin (π * β) / sin (π * (α + β))) * B(α, β) ^ 2`

for all complex numbers `α, β` with `Re(α) > 0`, `Re(β) > 0`, and `Re(α + β) < 1`, where `B` is
the Euler beta function.

## Encoding

* The integral over `ℝ²` is the Bochner integral over `ℝ × ℝ` with respect to product Lebesgue
  measure `MeasureTheory.volume` (matching `dx dy`).
* Real nonnegative quantities `x ^ 2 + y ^ 2` and `(1 - x) ^ 2 + y ^ 2` are cast to `ℂ` before
  raising to the complex exponents `α - 1` and `β - 1` via `Complex.cpow`.
* `Complex.betaIntegral α β` is Mathlib's Euler beta function
  `∫ x in (0 : ℝ)..1, (x : ℂ) ^ (α - 1) * (1 - (x : ℂ)) ^ (β - 1)`.
-/

namespace OMA.S_mo_452277

/-- **Complex beta function identity (MathOverflow 452277)**:
For all `α, β : ℂ` with `0 < α.re`, `0 < β.re`, and `(α + β).re < 1`, the two-dimensional
Lebesgue integral of `(x ^ 2 + y ^ 2) ^ (α - 1) * ((1 - x) ^ 2 + y ^ 2) ^ (β - 1)` over `ℝ × ℝ`
equals `(sin (π * α) * sin (π * β) / sin (π * (α + β))) * B(α, β) ^ 2`. -/
theorem main :
    ∀ (α β : ℂ), 0 < α.re → 0 < β.re → (α + β).re < 1 →
      (∫ p : ℝ × ℝ,
          ((p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (α - 1) *
            (((1 - p.1) ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (β - 1)) =
        (Complex.sin ((Real.pi : ℂ) * α) * Complex.sin ((Real.pi : ℂ) * β) /
            Complex.sin ((Real.pi : ℂ) * (α + β))) *
          (Complex.betaIntegral α β) ^ 2 := by
  sorry

end OMA.S_mo_452277
