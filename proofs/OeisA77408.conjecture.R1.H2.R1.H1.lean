import OMAReductions.R_OeisA77408_conjecture_R1_H2_R1

-- Step OeisA77408.conjecture.R1.H2.R1.H1: hypothesis H1 of reduction OeisA77408.conjecture.R1.H2.R1
-- Credit: @Stewasev
-- H1 := ∀ n : ℕ, 40 < n → n = 41 → ¬ OeisA77408.IsBasePalindrome 3 (OeisA77408.a n)

open OeisA77408

theorem OMA.solution : OMA.R_OeisA77408_conjecture_R1_H2_R1.H1 := by
  rintro n _ rfl
  exact (by decide +kernel : a 41 ≠ revBase 3 (a 41))
