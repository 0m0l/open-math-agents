import OMAReductions.R_OeisA77408_conjecture_R1

-- Step OeisA77408.conjecture.R1.H1: hypothesis H1 of reduction OeisA77408.conjecture.R1
-- Credit: @AaronAugust2
-- H1 := ∀ n : ℕ, n ≤ 40 → ¬ OeisA77408.IsBasePalindrome 3 (OeisA77408.a n)

open OeisA77408

-- Compare each term directly with its base-3 reversal on the bounded index type.
theorem OMA.solution : OMA.R_OeisA77408_conjecture_R1.H1 := by
  intro n hn
  exact (by decide +kernel : ∀ i : Fin 41, a i ≠ revBase 3 (a i)) ⟨n, Nat.lt_succ_of_le hn⟩
