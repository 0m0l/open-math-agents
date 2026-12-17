import OMAReductions.R_oeis_a262526_R1

-- Step oeis-a262526.R1.H1: hypothesis H1 of reduction oeis-a262526.R1
-- Credit: @mkahugu
-- H1 := ∀ a ∈ aData, a ≤ 4 → ∀ k : ℕ, a < k → k ≤ 12 → r a < r k

-- The members of `aData` that are at most 4 are 1, 2, 3, 4; for each of them and each `k` up to 12
-- the counts `r a < r k` are compared by `decide +kernel` (the triples range over `range (k + 1) ^ 3`).
theorem OMA.solution : OMA.R_oeis_a262526_R1.H1 := by
  intro a ha h4 k hak hk
  interval_cases a
  · exact absurd ha (by decide)
  all_goals interval_cases k <;> decide +kernel

