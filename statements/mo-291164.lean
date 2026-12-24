import Mathlib

/-!
Source: https://mathoverflow.net/questions/291164
Credit: @Kay0k1

Exact threshold test on any prime-count plateau: for positive numerator and increasing li, crossing 8 is equivalent to an integer count in an explicit open interval. A lower bound on li growth excludes any later first crossing on the plateau. No numerical first index or asymptotic.
-/

namespace OMA.S_mo_291164

theorem main :
  ∀ (a b u v : ℝ) (k : ℕ), 0 < u → 0 < v → a ≤ b → v-u ≤ 8*(b-a) →
    (8 < v/(b-k) ↔ b-v/8 < k ∧ (k : ℝ) < b) ∧
    ((k : ℝ) < a → 8 < v/(b-k) → 8 < u/(a-k)) := by
  sorry

end OMA.S_mo_291164
