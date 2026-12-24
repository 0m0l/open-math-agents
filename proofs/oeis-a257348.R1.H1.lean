import OMAReductions.R_oeis_a257348_R1

-- Step oeis-a257348.R1.H1: hypothesis H1 of reduction oeis-a257348.R1
-- Credit: @eraZnus
-- H1 := ∀ i j : ℕ, i ≤ 7 → j ≤ 7 → (sigma^[i]) 2 ≠ (sigma^[j]) 5

/-!
The iterates are `2, 3, 4, 7, 8, 15, 24, 60` for `2` and `5, 6, 12, 28, 56, 120, 360, 1170`
for `5`; the kernel compares all 64 pairs.
-/

theorem OMA.solution : OMA.R_oeis_a257348_R1.H1 := by
  intro i j hi hj
  interval_cases i <;> interval_cases j <;> decide +kernel

