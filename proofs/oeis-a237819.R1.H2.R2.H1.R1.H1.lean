import OMAReductions.R_oeis_a237819_R1_H2_R2_H1_R1

-- Step oeis-a237819.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a237819.R1.H2.R2.H1.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 1005 < n → n ≤ 1155 → ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧ (2 * Nat.sqrt (n - p) + 1).Prime

theorem OMA.solution : OMA.R_oeis_a237819_R1_H2_R2_H1_R1.H1 :=
  OMA.R_oeis_a237819_R1_H2_R2_H1_R1.H1_holds
