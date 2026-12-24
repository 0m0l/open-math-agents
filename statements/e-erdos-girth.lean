import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erdős girth conjecture (lower bound for spanners)

Source: https://doi.org/10.4230/LIPIcs.DISC.2022.37
Problem: https://lefttosolve.com/cs/p/e-erdos-girth
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_e_erdos_girth

/-- Erdős girth conjecture: for every k ≥ 1 there are n-vertex graphs of girth ≥ 2k+2 with Ω(n^{1+1/k}) edges. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∃ c > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
    (((2*k+2 : ℕ)) : ℕ∞) ≤ G.egirth ∧ c * (n:ℝ)^(1 + 1/(k:ℝ)) ≤ (G.edgeSet.ncard : ℝ) := by
  sorry

end OMA.S_e_erdos_girth
