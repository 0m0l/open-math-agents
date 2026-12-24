import OMAReductions.R_oeis_a087717_R4_H2_R1

-- Step oeis-a087717.R4.H2.R1.H1: hypothesis H1 of reduction oeis-a087717.R4.H2.R1
-- Credit: @<handle>
-- H1 := ∀ p : ℕ, p ≤ 10000 → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → (8 * p - 7).Prime → p % 4 = 3 → ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19

theorem OMA.solution : OMA.R_oeis_a087717_R4_H2_R1.H1 :=
  OMA.R_oeis_a087717_R4_H2_R1.H1_holds
