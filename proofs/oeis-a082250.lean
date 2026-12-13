import OMAStatements.S_oeis_a082250

open OMA.S_oeis_a082250

-- The consecutive blocks [1, 2] and [3, 4] concatenate to 12 and 34.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a082250.main) := by
  intro h
  simpa [concat, List.range'] using (h 3 2 1 1 (by decide) (by decide) (by decide)
    (by decide) (by decide)).1
