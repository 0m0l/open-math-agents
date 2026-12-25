import Mathlib

/-!
Source: https://mathoverflow.net/questions/391662
Credit: @Kay0k1

Exact cost crossover for the two stated terms: overhead is at most c times the square-root term iff m is at most c squared times T. No algorithmic speedup claimed.
-/

namespace OMA.S_mo_391662

theorem main :
  ∀ m T c : ℝ, 0 < m → 0 ≤ T → 0 ≤ c →
    (m ≤ c * Real.sqrt (m*T) ↔ m ≤ c^2*T) := by
  sorry

end OMA.S_mo_391662
