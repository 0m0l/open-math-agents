import OMAReductions.R_oeis_a137675_R1
import Mathlib

/-! Split at the least prime above 10000. -/

namespace OMA.R_oeis_a137675_R1_H2_R1

open OMA.S_oeis_a137675

def H1 : Prop := ∀ p : ℕ, 10000 < p → p.Prime → p = 10007 →
        ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ 24 * d < p ∧
          SymPrime p (6 * a) ∧ SymPrime p (6 * b) ∧ SymPrime p (6 * c) ∧ SymPrime p (6 * d)
def H2 : Prop := ∀ p : ℕ, 10000 < p → p.Prime → p ≠ 10007 →
        ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ 24 * d < p ∧
          SymPrime p (6 * a) ∧ SymPrime p (6 * b) ∧ SymPrime p (6 * c) ∧ SymPrime p (6 * d)
theorem main : H1 → H2 → OMA.R_oeis_a137675_R1.H2 := by
  intro hA hB p hn hp
  by_cases h : p = 10007
  · exact hA p hn hp h
  · exact hB p hn hp h
end OMA.R_oeis_a137675_R1_H2_R1
