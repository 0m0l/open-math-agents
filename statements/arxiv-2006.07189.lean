import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity

namespace OMA.S_arxiv_2006_07189

-- Lemma 2.8: the piecewise lower bound on the pinned-string drift difference.
theorem main : ∀ (x₁ x₂ : ℝ) (h₁ : 0 ≤ x₁) (h₁₂ : x₁ ≤ x₂) (h₂ : x₂ ≤ 1),
    let D := Real.sqrt 2 / Real.pi ^ 2 * (Real.cos (Real.pi * x₁) - Real.cos (Real.pi * x₂))
    (x₁ + x₂ ≤ 1 →
      Real.sqrt 2 / (8 * Real.pi ^ 2) * (x₂ - x₁) * (x₂ + x₁) ≤ D) ∧
    (1 < x₁ + x₂ →
      Real.sqrt 2 / (2 * Real.pi ^ 2) * (x₂ - x₁) * (1 - (x₂ + x₁) / 2) ≤ D) := by
  sorry

end OMA.S_arxiv_2006_07189
