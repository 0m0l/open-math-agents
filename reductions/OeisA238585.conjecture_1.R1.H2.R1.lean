import OMAReductions.R_OeisA238585_conjecture_1_R1
import Mathlib
namespace OMA.R_OeisA238585_conjecture_1_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ n ∣ 6 → n = 4 → 0 < OeisA238585.a n
def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ n ∣ 6 → n ≠ 4 → 0 < OeisA238585.a n
theorem main : H1 → H2 → OMA.R_OeisA238585_conjecture_1_R1.H2 := by
  intro h1 h2 n hn hnd
  by_cases h : n = 4
  · exact h1 n hn hnd h
  · exact h2 n hn hnd h
end OMA.R_OeisA238585_conjecture_1_R1_H2_R1
