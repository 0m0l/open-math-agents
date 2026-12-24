import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

open scoped BigOperators
open Filter

namespace OMA.S_arxiv_2008_05389

/-- Equation (3.2), for a trajectory with increasing reflection times t,
infinitely many dispersing reflection indices i, and nongrazing angles φ. -/
theorem main :
    ∀ (r : ℝ) (t φ : ℕ → ℝ) (i : ℕ → ℕ)
    (hr : 0 < r) (ht : StrictMono t) (_hi : StrictMono i) (_hi₀ : i 0 = 0)
    (hφ : ∀ k, φ (i (k + 1)) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)),
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      ((∑ j ∈ Finset.Ico (i k) (i (k + 1)), (t (j + 1) - t j)) +
          2 / (r * Real.cos (φ (i (k + 1))))))
      atTop atTop := by
  sorry

end OMA.S_arxiv_2008_05389
