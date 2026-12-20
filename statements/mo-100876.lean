import Mathlib

/-!
# Every function on the naturals is dominated by a monotone one

Source: https://mathoverflow.net/questions/100876
Credit: @vince-gonzalez

The post asks about a step in Odifreddi's tree-method proof of the existence of hyperimmune-free
degrees, where a sequence of trees and subtrees is constructed.

Formalized here is the majorization fact that the hyperimmune-free condition is normalized by:
every function from the naturals to the naturals is dominated by a monotone function, namely its
running maximum. Hyperimmune-freeness says that every function computable from a degree is
dominated by a computable function, and the move to a monotone majorant is available
unconditionally, with no appeal to the construction.

NOT captured: trees, subtrees, branches and initial segments, computability, Turing degrees,
hyperimmunity, and the construction that produces a hyperimmune-free degree.
-/

namespace OMA.S_mo_100876

theorem main : ∀ f : ℕ → ℕ, ∃ g : ℕ → ℕ, Monotone g ∧ ∀ n, f n ≤ g n := by
  sorry

end OMA.S_mo_100876
