import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3
import Mathlib

open scoped ArithmeticFunction.sigma

/-! Split at the least admissible a (the filters are on m, not on a). -/

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3_H2_R1

def H1 : Prop := ∀ a m : ℕ, 1 ≤ a → a = 1 → Odd m → 1 < m → IsSquare m →
        ¬ (∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ m = p ^ e) →
        ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m))
def H2 : Prop := ∀ a m : ℕ, 1 ≤ a → a ≠ 1 → Odd m → 1 < m → IsSquare m →
        ¬ (∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ m = p ^ e) →
        ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m))
theorem main : H1 → H2 → OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3.H2 := by
  intro hA hB a m ha
  by_cases h : a = 1
  · exact hA a m ha h
  · exact hB a m ha h
end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3_H2_R1
