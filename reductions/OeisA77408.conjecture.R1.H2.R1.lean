import OMAReductions.R_OeisA77408_conjecture_R1
import Mathlib

/-! Split at the least n above 40. -/

namespace OMA.R_OeisA77408_conjecture_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 40 < n → n = 41 → ¬ OeisA77408.IsBasePalindrome 3 (OeisA77408.a n)
def H2 : Prop := ∀ n : ℕ, 40 < n → n ≠ 41 → ¬ OeisA77408.IsBasePalindrome 3 (OeisA77408.a n)
theorem main : H1 → H2 → OMA.R_OeisA77408_conjecture_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 41
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_OeisA77408_conjecture_R1_H2_R1
