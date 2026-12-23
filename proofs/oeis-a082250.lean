import OMAStatements.S_oeis_a082250

-- Taking one-digit blocks of length one, 2 divides the first entry 2 but not the next entry 3.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a082250.main) := by
  intro h
  have blocks := h 2 1 1 2
  revert blocks
  decide
