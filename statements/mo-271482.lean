import Mathlib

/-!
# A Hölder graph with non-sigma-finite Hausdorff measure
Source: https://mathoverflow.net/questions/271482

The asker wants a real function Hölder at every exponent strictly between
zero and one whose graph is not sigma-finite for one-dimensional Hausdorff
measure. The answer is yes. A mixed-radix coding inserts one freely chosen
bit per block, with block sizes increasing, and the vertical coordinate
discards these bits. Each fixed bit sequence supplies a disjoint compact
subset with a full interval in its vertical projection.
The graph measure is expressed as the restriction of one-dimensional
Hausdorff measure on the real plane to the range of the graph map.
The page proposes the Takagi function, and the comment explains why that
candidate does not have the required graph measure.
-/

namespace OMA.S_mo_271482

open MeasureTheory
open scoped NNReal ENNReal

theorem main : ∃ f : ℝ → ℝ,
    (∀ r : ℝ≥0, 0 < r → r < 1 → ∃ C : ℝ≥0, HolderWith C r f) ∧
    ¬ SigmaFinite ((μH[1] : Measure (ℝ × ℝ)).restrict
      (Set.range (fun x : ℝ ↦ (x, f x)))) := by
  sorry

end OMA.S_mo_271482
