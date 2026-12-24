import OMAStatements.S_mo_479648

-- grind proves the first part outright; the countermodel is W = Prop with V = id at the world False.
theorem OMA.solution : type_of% @OMA.S_mo_479648.main :=
  ⟨by grind, Prop, _, id, fun _ _ => id, False, (·.elim id (· True nofun ⟨⟩))⟩
