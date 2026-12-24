import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# In-degree bound for alpha-majority digraphs

Source: https://arxiv.org/abs/2612.20914
Problem: https://lefttosolve.com/cs/p/g-thomasse-charbit
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_g_thomasse_charbit

/-- A smaller rank means a higher preference. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (k : ℕ), 0 < k → ∀ (r : Fin k → (V ≃ Fin (Fintype.card V)))
    (α : ℝ), 3/4 ≤ α → α < 1 → ∃ v : V,
    ((Finset.univ.filter fun u =>
      α * k < ((Finset.univ.filter fun i => r i u < r i v).card : ℝ)).card : ℝ)
      < (Fintype.card V : ℝ) / (⌊1/(1-α)⌋ : ℤ) := by
  sorry

end OMA.S_g_thomasse_charbit
