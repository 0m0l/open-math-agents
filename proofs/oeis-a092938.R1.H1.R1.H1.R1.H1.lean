import OMAReductions.R_oeis_a092938_R1_H1_R1_H1_R1

-- Step oeis-a092938.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a092938.R1.H1.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ q : ℕ, q.Prime → q % 6 = 1 → 9781 < q → q ≤ 10580 → ∃ p ≤ 9781, p.Prime ∧ (2 * q - p).Prime

theorem OMA.solution : OMA.R_oeis_a092938_R1_H1_R1_H1_R1.H1 := by
  exact OMA.R_oeis_a092938_R1_H1_R1_H1_R1.H1_holds

