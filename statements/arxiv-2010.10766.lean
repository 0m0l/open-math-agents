import Mathlib

/-!
# The modulational index of Stokes waves is positive for `κ > 2`

Source: https://arxiv.org/abs/2010.10766, proof of the theorem whose statement defines
`ind₁` in equation (def:ind1) (Vera Mikyoung Hur and Zhao Yang, "Unstable Stokes waves").

The paper defines the index
`ind₁(κ) = 8 cosh(2κ) + 24κ sinh(2κ) + 2κ sinh(4κ) + 19 cosh(2κ)² - 8 cosh(2κ)³
  - 10 cosh(2κ)⁴ - 8κ² cosh(2κ)² - 28κ² + 8κ cosh(2κ)³ sinh(2κ) - 9`
and, in the proof, treats the range `κ ∈ (2, ∞)` by rewriting `ind₁` with exponentials and
showing that every grouped term is positive, concluding `ind₁(κ) > 0` for `κ ∈ (2, ∞)`.
That inequality is stated here for real `κ > 2`, with `cosh` and `sinh` from Mathlib.

Credit: @yhay81

Not stated here: the rest of the theorem (the sign of `ind₁` on `(0, 2]` and its unique zero
near `1.3627827`, which the paper obtains with validated numerics), and the instability
results of the paper that use it.
-/

namespace OMA.S_arxiv_2010_10766

open Real

/-- The modulational index `ind₁(κ)` of equation (def:ind1). -/
noncomputable def ind1 (κ : ℝ) : ℝ :=
  8 * cosh (2 * κ) + 24 * κ * sinh (2 * κ) + 2 * κ * sinh (4 * κ) + 19 * cosh (2 * κ) ^ 2 -
    8 * cosh (2 * κ) ^ 3 - 10 * cosh (2 * κ) ^ 4 - 8 * κ ^ 2 * cosh (2 * κ) ^ 2 - 28 * κ ^ 2 +
    8 * κ * cosh (2 * κ) ^ 3 * sinh (2 * κ) - 9

/-- `ind₁(κ) > 0` for every `κ > 2`. -/
theorem main : ∀ κ : ℝ, 2 < κ → 0 < ind1 κ := by
  sorry

end OMA.S_arxiv_2010_10766
