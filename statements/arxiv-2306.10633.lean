import Mathlib

/-!
# The function `(1 + s arctan s) / √(1 + s²)` lies between `1` and `π/2`

Source: https://arxiv.org/abs/2306.10633, Remark `rm-II.1` (Tristan Rivière, "Area Variations
under Legendrian Constraint").

The remark observes that
`d/ds [(1 + s arctan s) / √(1 + s²)] = arctan s / (1 + s²)^(3/2)`,
hence that the function is decreasing on `ℝ₋` and increasing on `ℝ₊`, and deduces that
`1 ≤ (1 + s arctan s) / √(1 + s²) ≤ π/2` for every real `s`. These four claims are stated
here, with `Real.arctan`, `Real.sqrt` and the real power `(1 + s²) ^ (3/2 : ℝ)` of Mathlib;
"decreasing" and "increasing" are stated strictly, on `(-∞, 0]` and `[0, ∞)`.

Credit: @yhay81

Not stated here: the results of the paper on Legendrian surfaces that use this remark.
-/

namespace OMA.S_arxiv_2306_10633

open Real

/-- The function `s ↦ (1 + s arctan s) / √(1 + s²)` of Remark `rm-II.1`. -/
noncomputable def F (s : ℝ) : ℝ := (1 + s * arctan s) / √(1 + s ^ 2)

theorem main :
    (∀ s : ℝ, HasDerivAt F (arctan s / (1 + s ^ 2) ^ ((3 : ℝ) / 2)) s) ∧
    StrictAntiOn F (Set.Iic 0) ∧ StrictMonoOn F (Set.Ici 0) ∧
    ∀ s : ℝ, 1 ≤ F s ∧ F s ≤ π / 2 := by
  sorry

end OMA.S_arxiv_2306_10633
