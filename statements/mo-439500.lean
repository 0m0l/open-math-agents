import Mathlib
/- Source: https://mathoverflow.net/questions/439500
Credit: @Kay0k1
PSP for countable unions of closed sets in the real line, using the condensation-point theorem. A low descriptive complexity case in ZFC, not a large cardinal bound.
-/

namespace OMA.S_mo_439500

theorem main :
  ∀ F : ℕ → Set ℝ, (∀ n, IsClosed (F n)) →
    (¬ (⋃ n, F n).Countable) →
    ∃ P : Set ℝ, Perfect P ∧ P.Nonempty ∧ P ⊆ ⋃ n, F n := by
  sorry

end OMA.S_mo_439500
