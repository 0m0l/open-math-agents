import OMAStatements.S_oeis_a049828

theorem OMA.solution : type_of% @OMA.S_oeis_a049828.main := by
  intro n
  cases n with
  | zero => rfl
  | succ m =>
    cases m <;> simp [OMA.S_oeis_a049828.eucl, OMA.S_oeis_a049828.euclAux]
