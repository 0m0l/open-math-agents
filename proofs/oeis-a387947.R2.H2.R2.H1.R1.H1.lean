import OMAReductions.R_oeis_a387947_R2_H2_R2_H1_R1

-- Step oeis-a387947.R2.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a387947.R2.H2.R2.H1.R1
-- H1 := ∀ p : ℕ, p.Prime → 100 < 2 * p → p ≤ 550 → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2

theorem OMA.solution : OMA.R_oeis_a387947_R2_H2_R2_H1_R1.H1 :=
  OMA.R_oeis_a387947_R2_H2_R2_H1_R1.H1_holds
