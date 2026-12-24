import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H2_R1

-- Step OeisA234809.conjecture.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction OeisA234809.conjecture.R1.H2.R2.H2.R1
-- Credit: @chrisneeley
-- Reduction by @josephabickel; the merged reduction file already proves this hypothesis as H1_holds.
-- H1 := ∀ m : ℕ, 4 ≤ m → m ≤ 200 → (4 * m - 1).Prime → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2)

theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R2_H2_R1.H1 :=
  OMA.R_OeisA234809_conjecture_R1_H2_R2_H2_R1.H1_holds
