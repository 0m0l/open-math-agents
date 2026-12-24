import OMAReductions.R_oeis_a092938_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a092938.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a092938.R1.H2.R1.H2.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ q : ℕ, q.Prime → 23999 < q → q ≤ 24800 → q % 6 = 5 → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q

theorem OMA.solution : OMA.R_oeis_a092938_R1_H2_R1_H2_R1_H1_R1.H1 := by
  exact OMA.R_oeis_a092938_R1_H2_R1_H2_R1_H1_R1.H1_holds

