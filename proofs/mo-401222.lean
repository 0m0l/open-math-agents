import OMAStatements.S_mo_401222

-- Use the least witness from @ivillar’s original proof, n = 97.
theorem OMA.solution : type_of% @OMA.S_mo_401222.main :=
  ⟨97, by decide +kernel⟩
