import OMAReductions.R_oeis_a121111_R1

-- Step oeis-a121111.R1.H1: hypothesis H1 of reduction oeis-a121111.R1
-- Credit: @shingokmg
-- H1 := ∀ n ≤ 300, (digit conditions) → dp^[11] n < 10
-- The digit conditions are not needed: eleven digit products bring every n ≤ 300 below 10,
-- which the kernel checks case by case.

theorem OMA.solution : OMA.R_oeis_a121111_R1.H1 := by
  intro n hn _ _
  interval_cases n <;> decide +kernel
