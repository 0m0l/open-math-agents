import Mathlib

/-!
# Mutual Information - Correlation, Continuous Random Variables

Source: https://mathoverflow.net/questions/236505
Credit: @marcusbuffett

Use the following family of absolutely continuous distributions. A table
entry is the joint density on the unit square with that pair of indices
as its lower-left corner. Equivalently, first draw the pair of indices,
then add independent uniform noise on $[0,1)$ to each coordinate.
The row and column totals make both marginals uniform on $[0,4)$.
-/

namespace OMA.S_mo_236505

open scoped BigOperators

/-- Joint laws on sixteen unit squares, with uniform marginals. -/
structure JointHistogram where
  density : Fin 4 → Fin 4 → ℝ
  nonnegative : ∀ i j, 0 ≤ density i j
  x_uniform : ∀ i, ∑ j, density i j = 1 / 4
  y_uniform : ∀ j, ∑ i, density i j = 1 / 4

/-- Each cell contributes its mass times the log of its likelihood ratio. -/
noncomputable def mutualInformation (p : JointHistogram) : ℝ :=
  ∑ i, ∑ j, p.density i j * Real.log (16 * p.density i j)

/-- The conditional centered means are the cell centers minus 2.
Each marginal has variance `4 / 3`. -/
noncomputable def correlation (p : JointHistogram) : ℝ :=
  (3 / 4) * ∑ i, ∑ j, p.density i j * ((i.val : ℝ) - 3 / 2) * ((j.val : ℝ) - 3 / 2)

theorem main :
    ∃ p q : JointHistogram,
      0 ≤ correlation p ∧ correlation p < correlation q ∧
        mutualInformation q < mutualInformation p := by
  sorry

end OMA.S_mo_236505
