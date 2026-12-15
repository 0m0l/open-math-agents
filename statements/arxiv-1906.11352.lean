import Mathlib

/-!
# The blow-up solution of Jang's equation on a Schwarzschild slice

Source: arXiv:1906.11352 (Bryden–Khuri–Sormani, stability of the spacetime positive mass
theorem in spherical symmetry), the Schwarzschild example: for `m > 0` and `r > 2m` put
`h(r) = 1 - 2m/r` (`= g^{11}`), `x = r/(2m)` and `F(r) = h⁻¹ / (x √((1 + 2m/r)(1 + x²)))`
(the paper's `f'`). Then `v = √h F / √(1 + h F²)` equals `(2m/r)²`, so `v' + (2/r) v = 0`
(the reduced Jang equation); `h F² = 1/((r/2m)⁴ - 1)`; the Jang metric coefficient
`ḡ₁₁ = h⁻¹ + F²` equals `h⁻² (h + 1/(x² (1 + 2m/r)(1 + x²)))`; and `h² ḡ₁₁ → 1/4` as
`r → 2m⁺`, so `ḡ₁₁ ~ (1/4)(1 - 2m/r)⁻²` (an asymptotically cylindrical end).
Credit: @yhay81

The functions `h`, `F`, `v`, `ḡ₁₁` are given by their defining equations; the claims are for
every `r > 2m`, and the limit is taken from the right of `2m`.

Not stated here: Jang's equation in general and the stability theorem.
-/

namespace OMA.S_arxiv_1906_11352

open Filter Topology

/-- The explicit blow-up solution of the reduced Jang equation on a Schwarzschild slice. -/
theorem main : ∀ m : ℝ, 0 < m → ∀ h F v g : ℝ → ℝ,
    (∀ r, h r = 1 - 2 * m / r) →
    (∀ r, F r = (h r)⁻¹ / (r / (2 * m) * Real.sqrt ((1 + 2 * m / r) * (1 + (r / (2 * m)) ^ 2)))) →
    (∀ r, v r = Real.sqrt (h r) * F r / Real.sqrt (1 + h r * F r ^ 2)) →
    (∀ r, g r = (h r)⁻¹ + F r ^ 2) →
    (∀ r, 2 * m < r →
      v r = (2 * m / r) ^ 2 ∧ HasDerivAt v (-(2 / r) * v r) r ∧
      h r * F r ^ 2 = 1 / ((r / (2 * m)) ^ 4 - 1) ∧
      g r = ((h r) ^ 2)⁻¹ *
        (h r + 1 / ((r / (2 * m)) ^ 2 * (1 + 2 * m / r) * (1 + (r / (2 * m)) ^ 2)))) ∧
    Tendsto (fun r => h r ^ 2 * g r) (𝓝[>] (2 * m)) (𝓝 (1 / 4)) := by
  sorry

end OMA.S_arxiv_1906_11352
