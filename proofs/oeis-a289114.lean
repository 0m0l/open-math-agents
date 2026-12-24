import OMAStatements.S_oeis_a289114

-- Shorter proof: the statement is closed by one automation call.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289114.main) := by aesop
