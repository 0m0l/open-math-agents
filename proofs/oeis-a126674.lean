import OMAStatements.S_oeis_a126674

theorem OMA.solution : type_of% @OMA.S_oeis_a126674.main := by
  rintro (_ | _ | n) h <;> try omega
  simp [OMA.S_oeis_a126674.a, Finset.sum_range_succ, Nat.factorial_succ, pow_succ]
  field_simp
  ring
