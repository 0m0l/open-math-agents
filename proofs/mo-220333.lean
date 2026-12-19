import OMAStatements.S_mo_220333

-- Rotation x to x+1 on Fin 4 with A = {0,1}, B = {0,2}; every clause is checked by kernel decide.
theorem OMA.solution : type_of% @OMA.S_mo_220333.main := ⟨4, (·+1), {0,1}, {0,2}, by decide +kernel⟩
