import OMAReductions.R_ABC_abc_R1_H2_R1_H2_R1
import Mathlib

/-! Split at the least positive m. -/

namespace OMA.R_ABC_abc_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m = 1 → ∃ B : ℕ, ∀ a b : ℕ,
        0 < a → 0 < b → a.Coprime b → B < ABC.radical (a * b * (a + b)) →
        (2 * (a ^ 2 + a * b + b ^ 2)) ^ m ≤ (ABC.radical (a * b * (a + b))) ^ (2 * m + 2)
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → m ≠ 1 → ∃ B : ℕ, ∀ a b : ℕ,
        0 < a → 0 < b → a.Coprime b → B < ABC.radical (a * b * (a + b)) →
        (2 * (a ^ 2 + a * b + b ^ 2)) ^ m ≤ (ABC.radical (a * b * (a + b))) ^ (2 * m + 2)
theorem main : H1 → H2 → OMA.R_ABC_abc_R1_H2_R1_H2_R1.H2 := by
  intro hA hB m hm
  by_cases h : m = 1
  · exact hA m hm h
  · exact hB m hm h
end OMA.R_ABC_abc_R1_H2_R1_H2_R1_H2_R1
