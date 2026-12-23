import Mathlib

namespace OMA.S_mo_203472

theorem main :
    ∀ (lam a : ℝ), lam < a →
      (∀ b : ℝ, a ≤ b →
        ∫ x in a..b, Real.sqrt (1 / (2 * (x - lam))) =
          Real.sqrt (2 * (b - lam)) - Real.sqrt (2 * (a - lam))) ∧
      (∀ M : ℝ, ∃ b : ℝ, a ≤ b ∧
        M < ∫ x in a..b, Real.sqrt (1 / (2 * (x - lam)))) := by
  sorry

end OMA.S_mo_203472
