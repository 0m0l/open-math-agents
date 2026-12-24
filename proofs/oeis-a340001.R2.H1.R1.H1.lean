import OMAReductions.R_oeis_a340001_R2_H1_R1

-- Step oeis-a340001.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a340001.R2.H1.R1
-- Credit: @survexman
-- H1 := ∀ r : ℕ, Even r → 8 ≤ r → r ≤ 350 → ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x + y = r

theorem OMA.solution : OMA.R_oeis_a340001_R2_H1_R1.H1 := by
  exact OMA.R_oeis_a340001_R2_H1_R1.H1_holds

