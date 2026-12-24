import OMAReductions.R_OeisA234809_conjecture_R1_H2_R1_H1_R2_H1_R1

-- Step OeisA234809.conjecture.R1.H2.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction OeisA234809.conjecture.R1.H2.R1.H1.R2.H1.R1
-- Credit: @<handle>
-- H1 := ∀ n : ℕ, 4000 < n → n ≤ 4600 → n % 6 = 0 → ¬ (n - 1).Prime → ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p

theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R2_H1_R1.H1 := by
  exact OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R2_H1_R1.H1_holds
