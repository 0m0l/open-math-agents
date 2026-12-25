import Mathlib

/-!
Source: https://mathoverflow.net/questions/273211
Credit: @Kay0k1

Surface blow-up numerical constraint only: for base square V and exceptional sizes e, the normalized scalar slope from the intersection formula is strictly negative and decreases under increasing a single size with the other sizes fixed. No existence or stability assertion.
-/

namespace OMA.S_mo_273211

theorem main :
  ∀ V S Q a b : ℝ, 0 ≤ S → 0 < a → a < b → Q + b^2 < V →
    -(S+b)/(V-Q-b^2) < -(S+a)/(V-Q-a^2) ∧ -(S+a)/(V-Q-a^2) < 0 := by
  sorry

end OMA.S_mo_273211
