import OMAStatements.S_oeis_a056142

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a056142.main) := by
  intro h
  apply Nat.zero_ne_one
  apply h 101 <;> decide
