import OMAReductions.R_oeis_a246646_R1

-- Step oeis-a246646.R1.H2: hypothesis H2 of reduction oeis-a246646.R1
-- Credit: @EN1AK
-- H2 := ∀ seed length : ℕ → ℕ, IsSievedTable seed length →     ∀ r : ℕ, 1 < r → ∃ first second : ℕ × ℕ, first ≠ second ∧ ∀ cell : ℕ × ℕ,       HasValue seed length (orbit (seed r) (length r - 1)) cell ↔ cell = first ∨ cell = second

theorem OMA.solution : OMA.R_oeis_a246646_R1.H2 := by
  intro seed length ht r hr
  exact OMA.R_oeis_a246646_R1.terminal_count_of_table ht r hr

