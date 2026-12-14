import OMAStatements.S_oeis_a253687

-- Credit: @uchiha-asha

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a253687.main) := fun h => (by decide +kernel : ¬_) (h 9 (by norm_num))
