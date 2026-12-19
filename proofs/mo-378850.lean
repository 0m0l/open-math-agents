import OMAStatements.S_mo_378850

-- Problem: MO 378850 (Baire category theorem for complete metric spaces)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_378850.main :=
  fun _ _ _ _ ho hd => dense_iInter_of_isOpen_nat ho hd
