import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_2609_17321

/-- The weighted exponential inequality in the proof that the product of
superconvergent series of orders 1/α and 1/β has order 1/(α+β). -/
theorem main : ∀ (q α β i j : ℝ), 0 < q → 0 < α → 0 < β →
    (α + β) * q ^ ((i + j) / (α + β)) ≤ α * q ^ (i / α) + β * q ^ (j / β) := by
  sorry

end OMA.S_arxiv_2609_17321
