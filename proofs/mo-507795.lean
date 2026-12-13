import OMAStatements.S_mo_507795

-- Push the left antipode identity for the group-like x = single (ofAdd 1) 1 through the algebra map
-- A to ℂ sending x to 0 (lift of powersHom ℂ 0): it becomes 0 * _ = 1.
theorem OMA.solution : type_of% @OMA.S_mo_507795.main := fun ⟨S, h, _⟩ => by
  simpa [BialgHom.toCoalgHom_apply] using congrArg (MonoidAlgebra.lift _ _ _ (powersHom ℂ 0)) (h (.of _ _ (.ofAdd 1)))
