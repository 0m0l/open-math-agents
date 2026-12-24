import OMAReductions.R_oeis_a340001_R2_H2_R1

-- Step oeis-a340001.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a340001.R2.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, Odd n → 41 ≤ n → n ≤ 400 → ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q

theorem OMA.solution : OMA.R_oeis_a340001_R2_H2_R1.H1 := by
  exact OMA.R_oeis_a340001_R2_H2_R1.H1_holds

