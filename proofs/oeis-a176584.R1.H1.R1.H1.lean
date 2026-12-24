import OMAReductions.R_oeis_a176584_R1_H1_R1

-- Step oeis-a176584.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a176584.R1.H1.R1
-- H1 := ∀ B : ℕ, B ≤ 29 → ∃ x : ℕ, B < x ∧ IsPrimePow (128 * x ^ 6 + 96 * x ^ 4 + 21 * x ^ 2 + 1)

theorem OMA.solution : OMA.R_oeis_a176584_R1_H1_R1.H1 :=
  OMA.R_oeis_a176584_R1_H1_R1.H1_holds
