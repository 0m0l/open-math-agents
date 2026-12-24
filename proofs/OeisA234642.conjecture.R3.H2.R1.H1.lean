import OMAReductions.R_OeisA234642_conjecture_R3_H2_R1

-- Step OeisA234642.conjecture.R3.H2.R1.H1: hypothesis H1 of reduction OeisA234642.conjecture.R3.H2.R1
-- H1 := ∀ m : ℕ, m % 4 = 3 → 15 ≤ m → m ≤ 415 → ∃ p q a b : ℕ, 5 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ^ a * q ^ b * (p + q - 1) = m

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R3_H2_R1.H1 :=
  OMA.R_OeisA234642_conjecture_R3_H2_R1.H1_holds
